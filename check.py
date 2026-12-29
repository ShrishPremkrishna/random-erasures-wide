"""Check the paper: references, the claim index and the names in it, the constants (constants.py), the tables, and the inequalities on small cubes.
Python 3.10 or later, no other packages. This is not a proof."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import asin, cos, exp, pi, prod, sin, sqrt
from pathlib import Path
import os, random, re, subprocess, sys

root = Path(__file__).resolve().parent
lean = Path(os.environ.get("LEAN_DIR", root/"lean"))
assert __debug__, "Run with assertions enabled"


def structure():
    order = re.findall(r"\\input\{(\w+)\}", (root/"paper/main.tex").read_text())
    src = "\n".join((root/f"paper/{x}.tex").read_text() for x in order)
    for ref, target in (("(?:eq)?ref", "label"), ("cite", "bibitem")):
        refs = {x.strip() for y in re.findall(r"\\"+ref+r"(?:\[[^\]]*\])?\{([^{}]*)\}", src) for x in y.split(",")}
        tags = re.findall(r"\\"+target+r"\{([^{}]*)\}", src)
        assert refs <= set(tags), refs-set(tags)
        assert len(tags) == len(set(tags))
        if ref == "cite":
            assert refs == set(tags), set(tags)-refs
    print("All references and citations have a target, and every source is cited.")


def names():
    """Look up the names of the claim index in the Lean files that its rows give. Rows marked 'open' have no name yet."""
    count, bad, open_ = 0, [], 0
    for line in (root/"claims.md").read_text().splitlines():
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) != 6 or cells[2].strip() in ("", "Lean") or set(cells[2].strip()) <= set("-"):
            continue
        if cells[2].strip() == "open":
            open_ += 1
            continue
        files = [lean/(x.strip()+".lean") for x in cells[3].split(",")]
        if missing := [f for f in files if not f.exists()]:
            bad.append((cells[1], "no file", [f.name for f in missing]))
            continue
        text = "\n".join(f.read_text() for f in files)
        for name in re.findall(r"`([\w.₀-₉]+)[^`]*`", cells[2]):
            if not re.search(r"(?:theorem|lemma|def|structure)\s+(?:[\w.]+\.)?"+re.escape(name.split(".")[-1])+r"(?![\w.₀-₉])", text):
                bad.append((name, [f.name for f in files]))
            count += 1
    print(count, "names of the claim index found in their files.", open_, "rows still open.")
    if bad:
        print("NOT FOUND:", *bad, sep="\n  ")
    return not bad and not open_


def constants():
    out = subprocess.run([sys.executable, "-B", str(root/"constants.py")], capture_output=True, text=True)
    assert out.returncode == 0, out.stdout
    print(out.stdout.count("\nok "), "numerical comparisons of constants.py hold.")


def tables():
    """The tables of the paper against the constants of the Lean file Wide/Interfaces."""
    text = (lean/"Wide/Interfaces.lean").read_text()
    num = lambda x: float(Q(x.replace(" ", "")))
    field = lambda block: {k: num(v) for k, v in re.findall(r"(\w+) := ([\d./ ]+)", block)}
    tex = (root/"paper/assembly.tex").read_text()
    rows = {m[1]: [float(x.replace("$", "")) for x in re.findall(r"\$[\d.]+\$", m[0].split("]")[1])] for m in re.finditer(r"\$([OB]_\d)\$ & \$[\[(].*", tex)}
    for name, vals in rows.items():
        f = field(re.search(r"def "+name.replace("_", "")+r"'? : Stage := \{(.*?)\}", text)[1])
        want = [f[k] for k in ("y1", "J2", "J3", "td", "tb", "lb", "z2", "e2")][:len(vals)]
        assert vals == want, (name, vals, want)
    assert len(rows) == 8
    for case, col in (("O", 0), ("B", 1)):
        f = field(re.search(r"def row"+case+r" : Consts where(.*?)\n\n", text+"\n\n", re.S)[1])
        for key, names in (("largest $p$", ["p0"]), ("v_i^2\\le mp", ["mb"]), ("lower bound for", ["a4", "a6"]), ("delta\\ge cb", ["cs"]), ("error of the smoothed", ["c4"]), ("largest $k$", ["cm"]),
                           ("coefficient of $D$ in", ["lD"]), ("pointwise cost", ["ε"]), ("cutoff error", ["c12"]), ("the bound", ["r1", "r2"])):
            line = next(l for l in tex.splitlines() if key in l and l.count("&") == 4)
            assert [num(x) for x in line.split("&")[2+col].replace("$", "").replace("\\ ", "").split(",")] == [f[n] for n in names], line
    print("Tables 1 and 2 agree with the Lean file.")


def value(f, n, p):
    """V_p(f) for f given by its values on product((1, -1), repeat=n)."""
    pts, total = list(product((1, -1), repeat=n)), 0
    for k in range(n+1):
        for I in combinations(range(n), k):
            sums = {}
            for x, y in zip(pts, f):
                key = tuple(x[i] for i in I)
                sums[key] = sums.get(key, 0)+y
            total += p**k*(1-p)**(n-k)*sum(map(abs, sums.values()))/2**n
    return total


def cubes():
    G = lambda t: 2/pi*asin(t)
    for n in (1, 2, 3):  # every sign function of mean zero; for p <= 1/50 the theorem, for the others the conjecture
        for minus in combinations(range(2**n), 2**(n-1)):
            f = [-1 if i in minus else 1 for i in range(2**n)]
            for p in (Q(1, 100), Q(1, 50), Q(1, 20), Q(49, 100)):
                assert value(f, n, p) < G(sqrt(p))
    maj = lambda w, x: 1 if sum(a*b for a, b in zip(w, x)) > 0 else -1
    five = list(product((1, -1), repeat=5))
    assert value([maj((2, 2, 1, 1, 1), x) for x in five], 5, Q(2, 5)) == Q(2689, 6250) > value([maj((1,)*5, x) for x in five], 5, Q(2, 5))  # Ivanisvili and Xie
    print("The theorem holds for all sign functions of mean zero on at most three bits.")


def inequalities():
    """Proposition 2.1, Lemma 4.1, (4.2), (5.1), (6.5), Lemma 6.1 and Lemma 7.4 for random directions."""
    rnd, k, K = random.Random(1), sqrt(2/pi), 2/pi
    unit = lambda n: (lambda w: [t/sqrt(sum(s*s for s in w)) for t in w])([rnd.uniform(.3, 1) for _ in range(n)])
    for _ in range(12):  # Proposition 2.1
        v = unit(rnd.randint(10, 13)); s = max(t*t for t in v)
        if s <= 1/8:
            B = sum(t**4 for t in v)
            mean = sum(abs(sum(a*b for a, b in zip(v, x))) for x in product((1, -1), repeat=len(v)))/2**len(v)
            assert mean <= k+(.79789*(5/12+.274*s)+.0003)*B
    for p0, m, a4, a6 in ((.05, 1.8, .0354, .00126), (.02, 2, .0391, .002)):  # Lemma 4.1 and Lemma 7.4
        for _ in range(60):
            p = p0*rnd.random()+1e-3; v = unit(int(4/(m*p))+1); b = sum(t**4 for t in v)/p
            if max(v)**2 > m*p: continue
            for t in (.5, 1, 2, 3, 5, 8):
                u = [1-cos(t*a/sqrt(p)) for a in v]; phi, N = prod(1-p*a for a in u), exp(-t*t/2)
                assert -1e-14 <= phi-N <= b*t**4/24+1e-14 and phi-N >= N*b*(a4*t**4-a6*t**6)-1e-14
                if t*sqrt(b) <= 2*pi: assert b*p*sum(u) >= 1-cos(t*sqrt(b))-1e-12
    for _ in range(300):  # (6.5) and Lemma 6.1
        t, z, g = rnd.uniform(0, 5), rnd.uniform(-2, 2), rnd.uniform(0, .5)
        assert abs((sin(t*abs(z+g))+sin(t*abs(z-g)))/2-cos(t*g)*sin(t*abs(z))-sin(t*max(g-abs(z), 0))) < 1e-12
    for _ in range(60):
        n, p = rnd.randint(1, 5), rnd.uniform(.001, .05); v = unit(n); t = rnd.uniform(0, 1.5/max(v)); q, d = 1-p, sqrt(p)
        C = [cos(t*a) for a in v]; P = [q+p*c for c in C]; R = [p+q*c for c in C]; left = main = 0; chi = [0]*n
        for x in product((-1, 0, 1), repeat=n):
            w = prod(p/2 if a else q for a in x); V = sum(a*b for a, b in zip(v, x))
            left += w*sin(t*abs(V))*prod(c for c, a in zip(C, x) if not a); main += w*sin(t*abs(V))
            for i in range(n): chi[i] += w*max(v[i]-abs(V-v[i]*x[i]), 0)/d
        right = prod(c/a for c, a in zip(C, P))*main+p*q*d*t*sum((1-C[i])/P[i]*prod(R[j] for j in range(n) if j != i)*chi[i] for i in range(n))
        assert main >= -1e-14 and left <= right+1e-14
    print("Proposition 2.1, Lemmas 4.1, 6.1 and 7.4 and (6.5) agree with random examples.")


structure()
constants()
tables()
cubes()
inequalities()
if not names():
    sys.exit("The claim index is not complete: do not release.")

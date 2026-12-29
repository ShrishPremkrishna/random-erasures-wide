#!/usr/bin/env python3
"""Recomputes the constants of the paper in ordinary floating point, in the order of the text. Each line prints the section, what is computed, its value
and the constant of the paper. This is a calculator for the reader and no part of the proof, which is in lean/. Python 3.10 or later, no other packages."""
from math import pi, sqrt, exp, sin, cos, log, asin, factorial, erf
import sys
K, kap = 2 / pi, sqrt(2 / pi)
bad = 0
def le(sec, what, value, bound):
    global bad
    ok = value <= bound; bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {sec:5} {what:66} {value:12.6g} <= {bound:g}")
def ge(sec, what, value, bound):
    global bad
    ok = value >= bound; bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {sec:5} {what:66} {value:12.6g} >= {bound:g}")
def grid(a, b, n=4000): return [a + (b - a) * i / n for i in range(n + 1)]
def integral(f, a, b, n=4000):  # Simpson
    h = (b - a) / n
    return h / 3 * sum((1 if i in (0, n) else 4 if i % 2 else 2) * f(a + h * i) for i in range(n + 1))
def G(n, a):  # full moments of exp(-a t^2)
    return sqrt(pi / a) / 2 if n == 0 else 1 / (2 * a) if n == 1 else (n - 1) * G(n - 2, a) / (2 * a)
def T(n, a, L):  # tails from L
    return integral(lambda t: t ** n * exp(-a * t * t), L, L + 12 / sqrt(a))

class Case: pass
O, M = Case(), Case()
O.__dict__.update(name="odd", p0=.05, m=1.8, a4=.0354, a6=.00126, c=.025, cs=.00032, k0=.82, l=.37, eps=.11, cR=.0002, r1=2.24, r2=33, yn=.021, cB=.175, cd=.053,
    S=1.5787, q0=.4, rounds=[(.125, .427, .7274), (.0946, .3744, .74539)], t=5,
    rho=.145, w=(.923, .0201, .0569), al=.493, poly=(40, 1080, .0354, .0007))
M.__dict__.update(name="mean zero", p0=.02, m=2, a4=.0391, a6=.002, c=.0264, cs=.0001, k0=.807, l=.54, eps=.069, cR=.00005, r1=2.27, r2=34, yn=.075, cB=.172, cd=.02,
    S=1.5221, q0=.393, rounds=[(.051, .345, .7066), (.0401, .345, .7103)], t=7.5,
    rho=.274, w=(.916, .0275, .0565), al=.493, poly=(100, 7200, .0391, .001))
n1, n2, n3, cH = .68, 3.6, .034, .085
# name, b0, b1, y1, J2, J3, tD, tb, lb, z2, e2, saving, M, gamma, beta, high
O.ranges = [("O3", 0, .18, .777, 2.1, 2.1, .368, .00001, .0164, 0, 0, .1454, 2, 0, .000457, .00011, .02), ("O2", .18, .4, .773, 2.2, 2.2, .368, .00001, .0164, 0, 0, .1454, 2, 0, .000457, .00011, .02),
    ("O1", .4, 1.8, .745, 2.8, 2.8, .368, .0017, .012, 0, 0, .1248, 2.1909, 0, .000457, .001, .09)]
q = (.1314, 2.2361, .00036, .000075, .00005, .04)
M.ranges = [("B4", 0, .18, .7229, 1.47, 1.88, .23, .00009, .0191, 10.7, .034, *q), ("B3", .18, .5, .7207, 1.49, 1.91, .23, .00009, .0191, 10.7, .0353, *q),
    ("B2", .5, 1, .7173, 1.53, 1.97, .23, .00009, .0191, 10.9, .0372, *q), ("B1", 1, 1.5, .7138, 1.68, 2.19, .23, .00125, .018, 9, .0391, *q),
    ("B0", 1.5, 2, .7103, 1.68, 2.19, .23, .00125, .018, 8.6, .0411, *q)]
def section(t): print("\n" + t)

section("The first bounds")
for c in (O, M):
    e = c.p0 if c is O else sqrt(c.p0); g = K * (1 + c.p0 / 6); s = f"({c.name})"
    ge("2", f"lower bound for x + y {s}", 2 * sqrt((g - e) / (1 - e)), c.S)
    ge("2", f"lower bound for y^2 {s}", (g * g - e * e) / (1 - e * e), c.q0)
    y2 = c.q0
    for mx, C, y in c.rounds:
        le("2", f"largest v_i^2 {s}", c.p0 / y2, mx)
        le("2", f"constant of the absolute mean at this size {s}", kap * (5 / 12 + (.105 + 5 / (3 * pi ** 2)) * mx) + .0003, C)
        ge("2", f"next lower bound for y {s}", c.S - .79789 - C * mx, y); y2 = y * y
    le("2", f"largest v_i^2 / p {s}", 1 / y2, c.m)
    le("3", f"largest k {s}", .79789 / sqrt(1 - c.p0), c.k0)
    for r in c.ranges: ge("2", f"y on the range {r[0]} {s}", c.S - .79789 - c.rounds[1][1] * c.p0 * r[2], r[3])

section("The end of the proof: both conditions on each range, left side against right side")
for c in (O, M):
    p0 = c.p0
    for i, r in enumerate(c.ranges):
        nm, b0, b1, y1, J2, J3, tD, tb, lb, z2, e2 = r[:11]
        if i == 0:
            le("3", f"{nm}, coefficient of D", p0 * (J2 + c.eps) * z2 + p0 ** 2 * (J3 + c.eps) * c.r2, c.l * y1)
            le("3", f"{nm}, coefficient of b", p0 * (J2 + c.eps) * z2 * e2 + p0 ** 2 * (J3 + c.eps) * c.r1, (lb - c.cR) * y1)
        else:
            le("3", f"{nm}, coefficient of D", p0 * J2 * z2, c.l * y1)
            le("3", f"{nm}, constant against b", p0 ** 2 * J3 * (1 - y1 ** 2), (lb * y1 - p0 * J2 * z2 * e2) * b0)


section("Characteristic functions")
for c in (O, M):
    s = f"({c.name})"; A, B, a, d = c.poly
    le("4", f"polynomial inequality for the logarithm, largest value {s}", max((1 - cos(z)) + (1 - cos(z)) ** 2 / A + (1 - cos(z)) ** 3 / B + a * z ** 4 - d * z ** 6 - z * z / 2 for z in grid(0.001, 12, 12000)), 0)
    le("4", f"without the last two terms {s}", max((1 - cos(z)) + (1 - cos(z)) ** 2 / A + (1 - cos(z)) ** 3 / B - z * z / 2 for z in grid(0.001, 12, 12000)), 0)
    le("4", f"coefficient of the sixth power {s}", d * c.m, c.a6 + 1e-12)
    ge("4", f"surplus of the sparse absolute moment {s}", .7978 * (c.a4 - 3 * c.a6), c.c)
    le("4", f"error of the smoothed sign {s}", .79789 * .63662 * 3 / 64 * c.p0 ** 1.5 / (1 - c.p0) ** 2, c.cs)
ge("4", "the multiplier M at 1.5, from the sine series", 1.5 * (1.5 - 1.5 ** 3 / 3 + 1.5 ** 5 / 15 - 1.5 ** 7 / 105), 1)
le("4", "1 - cos x e^(x^2/2) - x^4/12 - .035 x^6 on [0, pi/2]", max(1 - cos(x) * exp(x * x / 2) - x ** 4 / 12 - .035 * x ** 6 for x in grid(0.01, pi / 2)), 0)
le("4", "tail beyond 4.4", K / 3 * T(2, .5, 4.4), .0003)

section("The perturbation lemma")
le("5", "|cos x| - 1 + x^2/2 - .09 x^4", max(abs(cos(x)) - 1 + x * x / 2 - .09 * x ** 4 for x in grid(.01, 8, 8000)), 0)
rows = [("O1", 3, .09, .27, 5.5, 5.5, 2.8), ("O2", 3, .02, .245, 5.5, 8.5, 2.2), ("O3", 3, .009, .18, 6, 10, 2.1),
    ("B0, B1", 2, .04, .08, 7, 7, 1.68), ("B0, B1", 3, .04, .12, 7, 7, 2.19), ("B2", 2, .02, .08, 8, 10, 1.53), ("B2", 3, .02, .12, 8, 10, 1.97),
    ("B3", 2, .01, .08, 8, 10, 1.49), ("B3", 3, .01, .12, 8, 10, 1.91), ("B4", 2, .0036, .08, 8, 10, 1.47), ("B4", 3, .0036, .12, 8, 10, 1.88)]
def D(n, a, H): return 0 if n == 0 else (H ** (n - 1) * exp(-a * H * H) + (n - 1) * D(n - 2, a, H)) / (2 * a)
for nm, j, B0, r, H, T0, J in rows:
    a, h, cc = (1 - r) / 10, .018 * max(0, B0 - r * r / j), .1 - .018 * B0 * T0 ** 2
    le("5", f"condition .036 r H^2 / j, {nm}, j = {j}", .036 * r * H * H / j, .1); le("5", f"condition h H^4, {nm}, j = {j}", h * H ** 4, 1.6)
    U = lambda c, L: exp(-c * L * L) / (2 * c * L)
    le("5", f"J_{j} on {nm}", (1.25 ** j / pi) * (sum(h ** k * (G(4 * k, a) - D(4 * k, a, H)) for k in range(3)) + exp(5 * j / 36) * ((U(cc, H) if H < T0 else 0) + U(.04798, T0))), J)
for c in (O, M):
    for r in c.ranges:
        b1 = r[2]; z = 3.4 / sqrt(b1); tD, tb = r[6], r[7]
        le("5", f"boundary and tail on {r[0]}, coefficient of b", (K * c.k0 * sqrt(c.p0 * b1) / 1.7 * exp(-.6097 / (c.p0 * b1)) + tD * K * exp(-5.78 / b1) * (z ** -3 + c.a4 * b1 * (z + 1 / z))) / b1, tb)
    le("5", f"2 d k ({c.name})", 2 * sqrt(c.p0) * c.k0, c.ranges[0][6])

section("The signed term")
ge("6", "K .9 times the mass 1.1 of the weight", K * .9 * 1.1, .6)
ge("6", "mass of the weight up to 2.5", integral(lambda t: exp(-t * t / 2) * (1 - .16 * .09 * t ** 4), 0, 2.5), 1.1)
ge("6", "cos x e^(x^2/2) - 1 + .16 x^4 on [0, .75]", min(cos(x) * exp(x * x / 2) - 1 + .16 * x ** 4 for x in grid(0, .75)), 0)
ge("6", "(1 - p) cos 1.5 at p = 1/20", .95 * cos(1.5), .05)
le("6", "(1 - cos u)/(1 - p(1 - cos u)) - u^2/2 + u^4/36 - u^6/720", max((1 - cos(u)) / (1 - .05 * (1 - cos(u))) - u * u / 2 + u ** 4 / 36 - u ** 6 / 720 for u in grid(.05, 12, 6000)), 0)
for c in (O, M):
    s = f"({c.name})"
    f = lambda w, p: K * (1 - p) * (1 - w / p / 18 + (w / p) ** 2 / 120) / (4 * ((1 - p) * (1 - w)) ** 1.5)
    g = lambda w, p: kap * 10 / 9 * p * (1 - p) / ((1 - p) * (1 - w)) ** 1.5
    ps = [c.p0 * i / 60 for i in range(1, 61)]
    le("6", f"tents, coefficient of B {s}", max(f(c.m * p * i / 60, p) for p in ps for i in range(61)), c.cB)
    le("6", f"tents, coefficient of delta {s}", max(g(c.m * p * i / 60, p) for p in ps for i in range(61)), c.cd)
def U3(a, L): return exp(-a * L * L) * (a * L * L + 1) / (2 * a * a)
le("6", "high frequencies, B >= .045", K * .22361 / .045 / 25 * exp(-25 * .2279) / (2 * .2279), .001)
for nm, d, s0, B0, H, bd in (("B <= .045", .22361, 5, .045, 6, .001), ("B <= .02", .22361, 5, .02, 7, .00011), ("mean zero", .141422, 7.5, .04, 7.5, .00005)):
    a = .95 * (.5 - .09 * B0 * H * H)
    le("6", f"high frequencies, {nm}", K * d / 1.5 ** 4 * ((U3(a, s0) if H > s0 else 0) + U3(.2279, H)), bd)
le("6", "extension of the integral beyond t_0", K * .05 / 1.5 ** 4 * 5 ** 4 * exp(-.475 * 25) / (.95 * 5), .00004)
for c in (O, M):
    for r in c.ranges:
        Y = min(r[3], .773 if c is O and r[0] != "O1" else 9, .71 if c is M else 9); sv, Mm, ga, be, hb, Bm = r[11:]
        ge("6", f"M^2 on {r[0]}", Mm ** 2, 3 + r[2])
        le("6", f"gamma on {r[0]}", c.p0 * (Mm / 6 - Y / 2), ga); le("6", f"beta on {r[0]}", c.p0 ** 2 * Mm / 12, be)
        ge("6", f"saving on {r[0]}", (.7978 * (3 * Y - 15 * ga - 105 * (be + Y * Bm / 24)) - .01662 * Y) / 12, sv)
        ge("6", f"coefficient of -b on {r[0]}", (.7978 - c.cd) * c.c - c.cs - .00004 - hb - r[7] - (c.cB - sv) * c.p0, r[8])
    ge("6", f"coefficient of -D ({c.name})", min(.6, .7978 - c.cd - c.ranges[0][6]), c.l)
le("6", "K times the fourth moment beyond 4", K * T(4, .5, 4), .01662)

section("The sparse test")
def k2(x): return 0 if x >= pi else 1 if x <= 0 else x * x * (sin(x) + (pi - x) * cos(x)) / (pi * sin(x) ** 2)
xs = grid(.01, pi - .01)
le("7", "largest value of psi", max(map(k2, xs)), 1); ge("7", "smallest value of psi", min(map(k2, xs)), 0)
le("7", "1 - psi(2x) - x^2/6", max(1 - k2(x) - x * x / 6 for x in xs), 0)
def I(b): return 2 / sqrt(b) * integral(lambda x: k2(x) * exp(-(1 - cos(2 * x)) / (5 * b)) if 1e-4 < x < pi - 1e-4 else (1. if x < 1 else 0.), 0, pi, 4000)
le("7", "I(b) for b <= 1", max(I(b) for b in (.002, .005, .01, .02, .05, .08, 1 / 11, .1, .15, .2, .25, .3, .4, .5, .7, 1)), 4.79)
le("7", "I(b) for 1 <= b <= 2", max(I(b) for b in (1, 1.2, 1.5, 2)), 3.75)
le("7", "the bound of I(b) at b = 1/11", 2 * (sqrt(pi / .325) / 2 + 1.05 * sqrt(1 / 11) / .65 + sqrt(11) * 1.602 * (.25 * exp(-.184 * 11) + (pi / 2 - 1) * exp(-.28 * 11))), 4.79)
h = pi / 2
le("7", "I_0 from the bounds (7.2)", 2 * (h - h ** 3 / 36 + 1.05 * h ** 2 / 2 - h ** 3 / 6 + h ** 4 / 40), 4.53)
le("7", "psi(2x) + psi(2(pi - x)) from (7.2)", max(1 - x * x / 12 + 1.05 * x - x * x / 2 + x ** 3 / 10 for x in grid(0, h)), 1.602)
A, B_ = {1: 2.}, {1: pi ** 2 - 4}
for n in range(3, 20, 2): A[n] = (n - 1) / n * A[n - 2]; B_[n] = (n - 1) / n * B_[n - 2] - 2 / n ** 2 * A[n]
mom = [4.53] + [2 / (n * pi) * ((n + 3) * B_[n] - pi ** 2 * A[n]) for n in range(1, 20, 2)]
qq = lambda a: sum((-2 * a) ** j / factorial(j) * mom[j] for j in range(11))
for r, a0, a1, bd in ((1.885, .2, 1.9, 4.79), (3.083, 1.9, 2.2, 4.79), (.867, .1, .2, 3.75)): le("7", f"q(a)(5a + r^2) / (2r) on [{a0}, {a1}], r = {r}", max(qq(a) * (5 * a + r * r) / (2 * r) for a in grid(a0, a1)), bd)
le("7", "(5 / 3.92)^3", (5 / 3.92) ** 3, 2.0752); le("7", "J from degree three", 2.0752 / pi * 4.79, 3.17); le("7", "J + 1/4", 3.42, n2)
le("7", "4 (5 / 3.968)^2 / pi", 4 * (5 / 3.968) ** 2 / pi, 2.0218)
for r in M.ranges: le("7", f"degree two on {r[0]}", 2.0218 * (3.75 if r[1] >= 1 else 4.79) + 1, r[9]); le("7", f"its coefficient of b on {r[0]}", .79789 / 24 * (1 + 3 * r[2] * M.a4), r[10])
le("7", "coefficient of b from degree three", .79789 / 24 * (1 + 3 * .18 * .0391), n3)
x = [.007218 * G(4, .46), G(3, .46) / 4, .00722 * (G(6, .428) - T(6, .428, 3.5)), .03452 * T(4, .322, 3.5), .04634 * log(2) + .10207 * log(9 / 8), .0294 / .2202]
print("     the six parts of the derivative error before the factor K: " + ", ".join(f"{v:.4f}" for v in x))
le("7", "derivative against H, divided by sqrt b", K * sum(x), .678); le("7", "the same, constant used", .678, n1)
def s_(u): return sin(u) / u
le("7", "(1 - prod a)^2 / sum x^2 for one factor", max((1 - s_(u) / (1 - p * (1 - cos(u)))) ** 2 / u ** 2 for p in (.001, .02, .05) for u in grid(.01, 30, 9000)), 1 / 8)
g_ = lambda s: (2 * s) ** 1.5 * exp(-.92 * s)
le("7", "g(1.4 / b) / sqrt b at b = .18", g_(1.4 / .18) / sqrt(.18), .1135); le("7", "g(1.2 / b) / sqrt b at b = .18", g_(1.2 / .18) / sqrt(.18), .25)
le("7", "g(s) / ((1 + .6 s) e^(-.6 s))", max(g_(s) / ((1 + .6 * s) * exp(-.6 * s)) for s in grid(0, 40, 9000)), 2.03)
le("7", "psi(2(pi - w)) / (w (pi - w))", max(k2(pi - w) / (w * (pi - w)) for w in grid(.01, .892)), 1 / 2.99)
ge("7", "(1 - cos x) / x^2 up to 1.784", (1 - cos(1.784)) / 1.784 ** 2, .367); ge("7", "(1 - cos u) / u^2 up to 2", (1 - cos(2)) / 4, .35)

section("The smoothed sign")
h1 = lambda x: sqrt(pi / 2) * erf(x / sqrt(2))
le("8", "2 (x - int_0^x e^(-r^2/2)) / x^2", max(2 * (x - h1(x)) / x ** 2 for x in grid(.01, 20, 9000)), .4765)
for c in (O, M):
    s = f"({c.name})"; sg2 = c.p0 / (1 - c.p0)
    le("8", f"pointwise cost {s}", .4765 * sqrt(sg2), c.eps)
    le("8", f"cutoff error {s}", c.k0 * .6367 * (sg2 / 8.67 + .000556) * c.p0, c.cR)
    le("8", f"comparison with the polynomial {s}", 5 / 12 * .79789 * sqrt(c.p0) / (1 - 25 / 16 * c.p0) ** 1.5, cH)
    le("8", f"25 p / 16 {s}", 25 * c.p0 / 16, .08); ge("8", f"rho^2 {s}", c.rho ** 2, c.yn); ge("8", f"kappa - y on the last range {s}", c.yn, .79789 - c.ranges[0][3])
    w1, w2, w3 = c.w; a = c.al; hh = .16 * pi / 2 * (c.rho + .236) ** 2
    le("8", f"w1 + w2 + w3 {s}", w1 + w2 + w3, 1 + 1e-12)
    le("8", f"residual, coefficient of b {s}", (n1 ** 2 / a + 4 * n2 * n3 / (1 - a)) / w1 + hh * c.c / w2 + cH ** 2 / w3, c.r1)
    le("8", f"residual, coefficient of D {s}", 4 * n2 / (1 - a) / w1 + hh / w2, c.r2)
gam, tot = K, 0
for j in range(3, 60, 2): gam *= (j - 2) ** 2; tot += .08 ** (j - 3) * gam / factorial(j)
le("8", "square of the norm of H", tot, .16)
le("8", "2.5 e^(-.047 L^2) / B at B = .009", 2.5 * exp(-.047 * 2.89 / .009) / .009, .000556)
le("8", "sqrt(3.54) / 8", sqrt(3.54) / 8, .236)
print(f"\n{'all constants hold' if not bad else str(bad) + ' FAILED'}"); sys.exit(bool(bad))

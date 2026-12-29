# No odd function is easier to predict from one bit in twenty than the limit of majorities: the Lean proof

[Challenge.lean](Challenge.lean) states the results from mathlib alone. All names are relative to `RandomErasures`.

| Statement | In the [paper](../paper/erasures-wide.pdf) |
|---|---|
| `main` | Theorem 1.1, both parts |
| `mainPredictions` | Theorem 1.1(i) for every prediction from the revealed bits |
| `conjecture` | Conjecture 2 of Kamath, Kumar and Manurangsi, arXiv:2604.06590, in the words of that paper, with p ≤ 1/50 added |
| `corollary` | Corollary 1.2 for the noise stability, with every threshold and both values at ties |
| `corollaryFlips` | Corollary 1.2 for independent flips |
| `withoutBalance` | an altered statement, without the mean zero. It is false |

[Solution.lean](Solution.lean) proves the first five and refutes the last. The proof itself is for the statements of [Erasure/Statement.lean](Erasure/Statement.lean), which also uses mathlib alone and has the same definitions of the mean, the conditional mean and V_p. [Wide/Join.lean](Wide/Join.lean) proves them.

| Folder | Content |
|---|---|
| `Wide/` | the proof of this paper. [Wide/Interfaces.lean](Wide/Interfaces.lean) states all propositions of Section 3 with their constants, and [claims.md](../claims.md) maps the paper to the declarations |
| `Common/` | tools used by `Wide/`: the law of the revealed bits, perturbations, Gaussian integrals. Some files also contain bounds with other constants for smaller p, which the theorems do not use |
| `Erasure/`, `Half/`, `Noise/` | 59 files of the formal proof of the first paper, [prediction-from-erasures](https://github.com/ShrishPremkrishna/prediction-from-erasures/tree/f4f002c/lean), copied unchanged. `shasum -a 256 -c unchanged.sha256` compares them. Their comments refer to the papers they come from |

## Check the proof

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and the manifest pin Lean and mathlib to v4.37.0-rc2. In this folder run

```bash
lake exe cache get
JOBS=1 python3 build.py
```

This first scans all sources, without their comments, for `sorry`, `axiom`, `native_decide` and other words that could weaken the check, and stops at a hit (`python3 build.py --scan` does only this). Then it compiles `Audit.lean` and all files it imports, which are all files here. It stops at an error, at `sorry` and at an axiom report with an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and compares the report with [audit.txt](audit.txt).

On December 28, 2026 all 150 files (59 copied unchanged from the first paper, 91 others) were compiled in one run into a folder that was empty at the start, one at a time, on an Apple M4 Pro under other load. The run took 1456 seconds. No compilation had a peak memory footprint above 1.0 GB or a peak resident size above 3.7 GB. [ledger.txt](ledger.txt) has the SHA-256 of each source with its time and memory, and [audit.txt](audit.txt) the twelve statements and their axiom reports, with no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

[second-kernel.sh](second-kernel.sh) exports the proofs of the five statements in `Solution.lean` and of `stepsO` and `stepsB`, which contain Propositions 2.1 and 3.2 to 3.5 and Lemma 3.1 with all constants. Two proof checkers written independently of Lean's kernel read them, and one of them compares the five statements with those of `Challenge.lean`.

On December 28, 2026 both accepted the seven theorems with everything they use, mathlib included. The export has 632,779,767 bytes (SHA-256 `7048ba82fb36e9711529803d4c8a95eaad010878100c1780977ec90658c220d9`). `con-leche` accepted all 64,122 declarations in verified mode and matched the five statements with those of `Challenge.lean`. It refused the same proof when the second statement is replaced by `withoutBalance`, because the theorem has another type there. `nanoda` checked 66,381 declarations without a type error, with only the three standard axioms permitted. It also reported that it could not print the list of axioms, which is an error of its printer. The checkers read an export of an earlier build, from which the sources in `ledger.txt` differ only in comments. The export of the build above has the same SHA-256.

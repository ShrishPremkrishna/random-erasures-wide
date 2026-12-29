# No odd function is easier to predict from one bit in twenty than the limit of majorities

Shrish Premkrishna · December 29, 2026

[Paper (PDF)](paper/erasures-wide.pdf) · [LaTeX source](paper/main.tex) · [Each statement and its Lean theorem](claims.md) · [All constants recomputed](constants.py)

Every statement of ours in the paper is proved in Lean, those cited from our earlier papers in the Lean proofs of those papers. Results of others that we only cite are not.

Each bit of a uniform point X of {−1, 1}ⁿ is revealed with probability p and erased otherwise. For f with values in [−1, 1] let V_p(f) be the mean absolute value of the conditional expectation of f(X) given the revealed bits. For majorities on n bits, n odd, V_p tends to (2/π) arcsin √p as n → ∞.

**Theorem 1.1.** For every n and every f : {−1, 1}ⁿ → [−1, 1]
- V_p(f) < (2/π) arcsin √p for 0 < p ≤ 1/50, if f has mean zero,
- V_p(f) < (2/π) arcsin √p for 0 < p ≤ 1/20, if f is odd.

There is no condition on influences, and the ranges of p do not depend on n. The first part proves Conjecture 2 of [Kamath, Kumar and Manurangsi](https://arxiv.org/abs/2604.06590) ("Refined NICD-E", stated for all 0 < p < 1/2) for p ≤ 1/50.

**Corollary 1.2.** Every halfspace, with any threshold and either value at ties, has noise stability S_r(f) > (2/π) arcsin r for 9/10 ≤ r < 1. Equivalently, for 0 < ε ≤ 1/20 independent flips of the bits with probability ε change its value with probability less than (2/π) arcsin √ε. The first statement proves [Gopi's conjecture](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) on this interval. Other correlations are treated in our papers [for small weights](https://github.com/ShrishPremkrishna/halfspace-noise-stability), [at r = 1/2](https://github.com/ShrishPremkrishna/halfspace-noise-half) and [near 0, near 1/2 and for one large weight](https://github.com/ShrishPremkrishna/halfspace-noise-and-weight).

**Relation to the first paper.** [The first paper](https://github.com/ShrishPremkrishna/prediction-from-erasures) proves the same statements for p ≤ 1/40000 and p ≤ 1/5000. The ranges here are 800 and 250 times as long, and most of the proof is different. The function f does not occur in it any more: the mean absolute value of a dual function of the prediction is bounded by a perturbation argument in which each bit is withheld once more at random before Jensen's inequality.

**What it does not give.** This paper does not treat general functions of mean zero for 1/50 < p < 1/2 or odd functions for 1/20 < p < 1/2. The theorem does not say that majority is the best function on n bits. For fixed odd n ≥ 5 it is not, except for small p, by examples of [Ivanisvili and Xie](https://arxiv.org/abs/2510.20013) and of Kamath, Kumar and Manurangsi. The mean zero is needed: the constant function 1 has V_p = 1.

**What was known.** [Wen](https://github.com/LUOLINGc325/EDGE-Public/tree/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/bec-greedy-prefix-instability) proved V_p(f) ≤ (2/π)√(p/(1−2p)) + 4p for all f of mean zero, and [Eriksson](https://airr.science/papers/ARR-2026-0ACVGCPEJW9V2RPB/) that the supremum over sign functions of mean zero is (2/π)√p + p^(3/2)/(3π) + O(p^(31/20)) as p → 0. Both papers say that they do not prove the exact inequality. For functions of mean zero with small influences [Mossel](https://arxiv.org/abs/math/0703683) proved it for every p up to an error. For n odd and odd functions that are invariant under permutations of the bits, it holds for all p ≤ 1/2, by a theorem of [Sakai](https://github.com/toyotakasakai/majority-most-predictable-lean/tree/bf9327d9659fe94c574217e715e2a0c8d04dc609) that majority is the best of these and a remark of Kamath, Kumar and Manurangsi that it does not exceed its limit. Section 1.1 of the paper has more.

**What is formal.** [lean/Challenge.lean](lean/Challenge.lean) states the results with mathlib alone, among them the conjecture in the words of its authors with p ≤ 1/50 added. [lean/Solution.lean](lean/Solution.lean) has the proofs, with the axioms `propext`, `Classical.choice` and `Quot.sound` and no others. [claims.md](claims.md) compares the statements of the paper with their Lean declarations, and [lean/README.md](lean/README.md) says how to check the proof.

AI systems (Anthropic Claude and OpenAI Codex) found the proof, formalized it, searched the literature and wrote the paper. No person has checked it. The search was not exhaustive.

`make pdf` builds the paper with latexmk and pdfLaTeX. `make constants` recomputes the constants of the paper in floating point, with the bound beside it. `make check` checks the references, looks up the names of the claim index in the Lean files, compares Tables 1 and 2 with the Lean file and tests some inequalities on small cubes. Both need Python 3.10 or later without other packages, and neither repeats the proof.

The text is under [CC BY 4.0](LICENSE-PAPER.txt), the files in `lean/` under the [MIT License](lean/LICENSE).

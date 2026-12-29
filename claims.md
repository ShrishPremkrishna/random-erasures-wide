# From the paper to the Lean statements

This index goes through the paper in order. It names for each statement of ours the Lean declaration that proves it and compares hypotheses and constants. Every statement of ours is proved in Lean, those cited from our earlier papers in the Lean proofs of those papers, and results of others that we only cite are not. The text follows the formal proof with the same constants, except where a row says otherwise.

Names are relative to `Halfspace.Erasure.Wide`, except those of `Challenge` and `Solution`, which are relative to `RandomErasures`, those that begin with `ErasureStatement`, and those of the folders `Half`, `Erasure` and `Common`. The column File gives the file in the folder [lean](lean/README.md). `make check` looks up the names there. In Lean a statement that is used in both cases, such as `Signed`, is a definition with the constants as parameters. The theorems beside it prove it for the constants of the tables.

| Comparison | Meaning |
|---|---|
| equal | same statement |
| more general | the Lean statement has weaker hypotheses or a stronger conclusion |
| definition | the notion itself, not a claim |
| inside | a step within the proof of the declarations named |
| cited | a result of others or of an earlier paper |

Notation: κ is `k0`, G is `G`, B is `B4 v`, b is `B4 v / p`, U is `lin v x`, T is `zq p v I x`, φ is `phi p v`, Π is `cosP v`, W is `Wm p g`, Q_S is `qc p g S`, H_S is `Hc v S`, δ is `del p v`, A is `capQ p g v`, D is `Dw`, η is `hn p`, ρ is `rn p`, β_k is `bdry p v k`, ψ(2x) of Section 7 is `kk x` (`km` in the variable u/2π). The constants of Table 1 are the fields of `rowO` and `rowB`, those of Table 2 the fields of `O1`, `O2`, `O3`, `B0`, `B1`, `B2`, `B3`, `B4'`.

## Section 1

| Paper | Lean | File | Comparison |
|---|---|---|---|
| V_p(f) | `value`, `condMean`, `prob`, `mean` | Challenge | definition |
| V_p(f) is the maximum over all predictions |  |  | cited, Section 1 of the first paper, where it is proved in Lean. The Lean theorems here are for V_p(f) itself, and part (i) also for every prediction |
| Theorem 1.1 | `main`, `verifiedMain` | Challenge, Solution | equal, both parts |
| The same in the statement file of the proof | `ErasureStatement.balancedMean_fiftieth`, `ErasureStatement.oddMean_twentieth` | Wide/Join | equal |
| Theorem 1.1(i) for every prediction | `mainPredictions`, `verifiedPredictions`, `ErasureStatement.balancedFamily_fiftieth` | Challenge, Solution, Wide/Join | equal |
| Conjecture 2 of Kamath, Kumar and Manurangsi for p ≤ 1/50 | `conjecture`, `verifiedConjecture`, `ErasureStatement.refinedNICD_fiftieth` | Challenge, Solution, Wide/Join | equal, in the words of the paper cited with p ≤ 1/50 added |
| Corollary 1.2, stability | `corollary`, `verifiedCorollary`, `ErasureStatement.halfspaces_ninetenths` | Challenge, Solution, Wide/Join | equal, every threshold and both values at ties |
| Corollary 1.2, flips | `corollaryFlips`, `verifiedFlips`, `change_eq` | Challenge, Solution | equal |
| No function of mean zero exceeds the limit of majorities if p ≤ 1/50, no odd one if p ≤ 1/20 | `verifiedMain` | Solution | the theorem in words. That the bound is the limit for majorities is cited |
| The ranges are 800 and 250 times those of the first paper |  |  | 40000/50 and 5000/20 |
| Section 1.2, the idea |  |  | a description of Sections 2 to 8. The numbers in it are those of the statements below, or of the first paper (25, 6, 70, 10, .019) |

## Section 2

| Paper | Lean | File | Comparison |
|---|---|---|---|
| W, U, T, Q_S | `Wm`, `cosP` | Wide/Interfaces | definition |
| The Y_S are orthonormal | `YS_orth` | Common/Law | equal |
| T has variance one, and so has U | `zq_sq`, `Ex_abs_le` | Wide/Signed/Moment, Wide/CutRows | equal for T, inside for U |
| E f g_I ≤ d E\|W\| for E f = 0 | `corr_le` | Wide/Dual | equal |
| For odd f only odd predictions are needed | `oddFamily_of_core` | Wide/Dual | inside |
| Theorem 1.1 follows from (2.1) | `Core`, `balancedFamily_of_core`, `oddFamily_of_core` | Wide/Dual | equal |
| (2.1) | `core_of`, `ErasureStatement.oddFamily_wide`, `ErasureStatement.balancedFamily_wide` | Wide/Main, Wide/Theorems | equal, from the steps, which `stepsO` and `stepsB` prove |
| (2.2) | `coeff_Wm`, `sum_qc_sq`, `qc_single_le` | Wide/Dual, Erasure/Setup | equal |
| Q_S = 0 for even degrees in the odd case | `qc_odd` | Wide/Dual | equal |
| We may assume Q_i ≥ 0 | `reflect` | Wide/Dual | equal |
| (2.3) and the bound with x | `level_one` | Wide/Dual | equal |
| y² ≥ .4 and .393, (2.4) | `numO`, `numB` | Wide/Rows | equal, the fields `first` and `sum` of `Numbers` |
| Proposition 2.1 | `Mean`, `mean_of` | Wide/Interfaces, Wide/Mean | more general: .27389 in place of .274 |
| (2.5) | `meanOA`, `meanOB`, `meanBA`, `meanBB` | Wide/Mean | equal |
| The two rounds, (2.6) and (2.7) | `core_of`, `Rounds`, `rO`, `rB` | Wide/Main, Wide/Core, Wide/Rows | inside |

## Section 3

| Paper | Lean | File | Comparison |
|---|---|---|---|
| b > 0 | `Exc.b_pos` | Wide/Main | equal |
| δ, A, D, the norms, s_L, Π, β_k, η, ρ | `del`, `Dw`, `sq2`, `sqp`, `sL`, `cosP`, `bdry`, `hn`, `rn` | Wide/Interfaces | definition |
| E P² ≤ ‖P₂‖² + ‖P‖₊² | `perturb_of` | Wide/PertMain | inside |
| A ≥ 0 | `capQ_nonneg` | Wide/Signed/Final | equal |
| y ≤ κ - δ | `Exc.y_le` | Wide/Main | equal |
| 0 ≤ η(u) ≤ u for u ≥ 0 | `hn_nonneg`, `hn_le` | Wide/Cost | equal |
| Lemma 3.1 | `Perturb`, `perturbO1`, `perturbO2`, `perturbO3`, `perturbB0`, `perturbB1`, `perturbB2`, `perturbB3`, `perturbB4'` | Wide/Interfaces, Wide/PertRows | equal |
| Proposition 3.2 | `Signed`, `signed_O1`, `signed_O2`, `signed_O3`, `signed_B0`, `signed_B1`, `signed_B2`, `signed_B3`, `signed_B4` | Wide/Interfaces, Wide/Signed/Rows | more general: of y only y₁ ≤ E\|T\| is assumed. E W s_L(U) is written as E g s_L(U)/d, equal by `Ex_W_sL` |
| Proposition 3.3 | `LevelTwo`, `twoB0`, `twoB1`, `twoB2`, `twoB3`, `twoB4` | Wide/Interfaces, Wide/StarFinal | equal |
| Proposition 3.4 | `Residual`, `residualO`, `residualB` | Wide/Interfaces, Wide/Resid | more general: κ - y ≤ .021 or .075 in place of the bound for y |
| Proposition 3.5 | `Cost`, `Cut`, `costO`, `costB`, `cutO`, `cutB` | Wide/Interfaces, Wide/Cost, Wide/CutRows | equal |
| Table 1, Table 2 | `rowO`, `rowB`, `O1`, `O2`, `O3`, `B0`, `B1`, `B2`, `B3`, `B4'` | Wide/Interfaces | definition |
| The inequality from Lemma 3.1 and Proposition 3.2 | `combine` | Wide/Main | equal |
| The first ranges | `stage_empty`, `sq2_sub`, `sqp_sub_lin` | Wide/Main, Wide/Core | equal |
| The last range | `last_empty` | Wide/Main | equal |
| (3.7), (3.8), (3.9), Table 3 | `Numbers`, `numO`, `numB` | Wide/Core, Wide/Rows | equal, with the bound .79789 for κ. Lean proves the inequalities. The decimals of Table 3 are computed by constants.py from Tables 1 and 2 |

## Section 4

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (4.1), the absolute value | `abs_eq_int` | Half/Fourier1d | equal |
| (4.1), the Gaussian moments | `gauss_moments` | Wide/StarMean | equal, for j ≤ 2. Higher moments are values of `TI` |
| \|cos x\| ≤ exp(-dist(x, πℤ)²/2) | `abs_cos_le` | Half/Fourier1d | equal |
| (4.2) | `del_int` | Wide/Delta | equal |
| (4.3) | `cos_low'` | Wide/Mean | equal, the upper bound |
| Low frequencies | `prod_near'` | Wide/Mean | equal |
| High frequencies, all together | `prod_error'` | Wide/Mean | equal |
| The cells | `bump_far'` | Wide/Cells | equal |
| Lemma 4.1 | `Char`, `charO`, `charB` | Wide/Interfaces, Wide/Signed/CharSp | equal |
| (4.4) | `logO`, `logB`, `logO0`, `polyO`, `polyO2`, `polyB` | Wide/Signed/Taylor, Wide/Signed/CharSp, Wide/Signed/Poly | equal |
| Lemma 4.2 | `Sparse`, `sparseO`, `sparseB` | Wide/Interfaces, Wide/Signed/CharSp | equal |
| The integral formula for η(\|u\|), and M ≥ 1 from 3/2 on | `Q1_mult`, `Wt_nonpos` | Wide/Signed/Mult | equal, with M(t) = 1 - `Wt t` |
| Lemma 4.3 | `Smooth`, `smoothO`, `smoothB`, `smooth_of` | Wide/Interfaces, Wide/Signed/SmoothH | equal |

## Section 5

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (5.1) | `abs_cos_le'`, `abs_cos_up` | Wide/PertCoef, Wide/Signed/Taylor | equal |
| The mean over the withheld sets gives P back | `PR_mean` | Wide/PertFreq | equal |
| (5.3) | `CR_low` | Wide/PertFreq | equal |
| (5.4) | `CR_high`, `prod_le_phi` | Wide/PertFreq | equal |
| The assembly with (5.5) | `perturb_of`, `perturb_rows` | Wide/PertMain, Wide/PertRow | equal |
| (5.6) | `coef_term`, `exp_coef_le` | Wide/PertCoef, Wide/PertGauss | equal |
| (5.7), Table 4 | `row_of`, `row_O1`, `row_O2`, `row_O3`, `row_B1a`, `row_B1b`, `row_B2a`, `row_B2b`, `row_B3a`, `row_B3b`, `row_B4a`, `row_B4b` | Wide/PertRow, Wide/PertRows | equal, with the tail replaced as in the caption of Table 4. The rows B1a, B1b serve the ranges B₀ and B₁ |
| Lemma 5.1 | `Tail`, `tailO1`, `tailO2`, `tailO3`, `tailB0`, `tailB1`, `tailB2`, `tailB3`, `tailB4` | Wide/Interfaces, Wide/TailRows | equal |
| (5.2) | `abs_cos_up`, `cosP_le` | Wide/Signed/Taylor, Wide/Delta | inside: a sum of (5.1). For \|Π\| Lean uses .1 in place of .09, which gives .6097/B in the proof of Lemma 5.1 as well |
| The proof of Lemma 5.1 | `tail_le`, `tail_of` | Wide/Tail | equal |

## Section 6

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (6.1) | `Ex_W_sL`, `sL_mean` | Wide/Core, Wide/Signed/Hidden | equal |
| t₀ | `cutoff` | Wide/Signed/Final | equal |
| (6.2) | `highO1`, `highO2`, `highB`, `high_big`, `high_small` | Wide/Signed/LowHigh | equal |
| Si(x) ≥ .9 min(x, 5/4) | `si_low` | Wide/Signed/Replace | equal |
| (6.3) | `weight_sine`, `wI_mass` | Wide/Signed/Replace, Wide/Signed/Hidden | equal |
| (6.4) | `low_part` | Wide/Signed/LowHigh | equal |
| (6.5) | `sin_shift` | Wide/Signed/Eight | equal |
| Lemma 6.1 | `eight`, `S0_nonneg` | Wide/Signed/Eight, Wide/Signed/Saving | equal |
| The mean of the tent decreases with the shift probabilities | `tent_mono`, `tent_eq` | Wide/Signed/Eight | equal |
| (6.7) | `tent_mult`, `fac_pos` | Wide/Signed/Taylor, Wide/Signed/Tent | equal |
| The bound for χ_i and for the product of the R_j | `Hh_le`, `R_prod` | Wide/Signed/Tent | equal |
| (6.8) | `tentsO`, `tentsB`, `tents`, `tent_one` | Wide/Signed/Tent | equal |
| (6.9) and the extension to infinity | `Rr_le`, `S0_smooth`, `ext_tail` | Wide/Signed/Saving, Wide/Signed/Final | equal |
| log cos x ≤ -x²/2 - x⁴/12 | `cos_le_quartic` | Half/Fourier1d | equal |
| E T⁴ ≤ 3 + b and the third moment | `zq_four`, `zq_three` | Wide/Signed/Moment | equal |
| (6.10) | `S0_low`, `save_point`, `saving` | Wide/Signed/Saving | equal |
| (6.11) | `signed_of` | Wide/Signed/Final | equal |

## Section 7

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The norm with τ = .08 | `sqt` | Wide/Interfaces | definition |
| γ_j, H_S | `gam`, `Hc` | Erasure/Defs | definition |
| Proposition 7.1 | `Star`, `starO`, `starB` | Wide/Interfaces, Wide/StarFinal | equal |
| ψ and Lemma 7.2 | `kk`, `kk_nonneg`, `kk_le_one`, `kk_quad` | Wide/StarK | equal |
| The majorant in Lemma 7.2 | `km_formula`, `N1_ge`, `km_major`, `kmult` | Wide/StarMult, Wide/StarMajor | equal |
| (7.2) | `kk_up`, `kk_lo`, `kk_up'`, `kk_lo'` | Wide/StarK | equal |
| Lemma 7.3 | `lemma1A`, `lemma2A` | Wide/StarLemma | more general: any multiplier with the properties `Mult` and any deletion probability |
| (7.3) | `lemma2A` | Wide/StarLemma | inside |
| Lemma 7.4 | `damp_ge` | Wide/StarDamp | equal |
| (7.4) | `JA_le`, `J_int` | Wide/StarJ | equal |
| Lemma 7.5 | `II_le`, `II_big`, `II_small`, `II_mid`, `II_poly`, `moments` | Wide/StarSmall, Wide/StarInt, Wide/StarMom | equal |
| The mean and (7.5) | `MA_le`, `deficit` | Wide/StarMean, Wide/StarFinal | equal |
| Proof of Proposition 3.3 | `levelTwo_of` | Wide/StarFinal | equal |
| (7.6) | `ratio_le`, `sel_le`, `factor_sq` | Wide/StarSel, Wide/StarErr | equal |
| The three norms | `err_one` | Wide/StarErr | equal |
| (7.7) and the five parts | `third_le`, `gS_le`, `gS_mid` | Wide/StarFour, Wide/StarThird | equal |
| Λ(a) - Σ a_S H_S ≤ .678 √b | `LA_bound` | Wide/StarSum | equal |

## Section 8

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (8.1) | `rn_quad` | Wide/Cost | equal |
| The pointwise cost | `cost_of` | Wide/Cost | equal |
| u s_L(u) - \|u\| and the tail of the cosine integral | `sL_sub`, `cos_tail` | Wide/Cut | equal |
| ζ | `qn`, `rn_eq`, `qn_bound` | Wide/Cut | equal |
| Π near and far from L | `cosP_shift`, `gauss_cos_small`, `qn_cos_small` | Wide/Cut, Wide/CutRows | equal |
| The cutoff error | `cut_le`, `cut_of` | Wide/CutRows | equal |
| Lemma 8.1 | `Compare`, `compareO`, `compareB`, `compare_of` | Wide/Interfaces, Wide/Compare | equal |
| Lemma 8.2 | `normal`, `loss` | Wide/Resid | equal. Lean uses E T⁴ ≤ 3 + 3b, which is also below 3.54 |
| The residual | `residual_of`, `sqt_H` | Wide/Resid | equal |

## Section 9

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Proof of Corollary 1.2 | `halfspaceBound_of` | Erasure/Halfspace | equal |
| S_r(F) ≤ S_r(f) | `stab_lift_le` | Erasure/Halfspace | equal |
| The identity after Peres | `peres` | Erasure/Halfspace | equal |
| 1 - 2G(√p) = G(1 - 2p) | `G_double` | Erasure/Halfspace | equal |
| f changes with probability (1 - S_{1-2ε}(f))/2 | `change_eq` | Solution | equal |
| Without the mean zero the statement is false | `withoutBalance`, `not_withoutBalance`, `ErasureStatement.control_fiftieth` | Challenge, Solution, Wide/Join | weaker: Lean refutes the statement for p ≤ 1/50. The sentence for all p < 1 is cited, Section 11 of the first paper |
| At p = 1/2 a single coordinate gives equality |  |  | cited, Proposition 11.1 of the first paper |

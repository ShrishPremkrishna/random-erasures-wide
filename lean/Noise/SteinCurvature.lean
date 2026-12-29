import Noise.SteinBarrier

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

namespace SteinTest
variable {q : ℝ → ℝ} {L M : ℝ} (h : SteinTest q L M)
include h

lemma sol_diff : Differentiable ℝ (stein q) := fun x => (h.lip.stein_deriv h.hL x).differentiableAt

lemma second (x : ℝ) : HasDerivAt (deriv (stein q))
    (stein q x + x * deriv (stein q) x + deriv q x) x := by
  have he := ((hasDerivAt_id x).mul (h.sol_diff x).hasDerivAt).add
    ((h.diff x).hasDerivAt.sub_const (Eg q))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp
  · exact Eventually.of_forall fun z => (h.lip.stein_deriv h.hL z).deriv

lemma sol_diff' : Differentiable ℝ (deriv (stein q)) := fun x => (h.second x).differentiableAt

lemma third_eq (x : ℝ) : HasDerivAt (d2 (stein q))
    (x * d2 (stein q) x + (d2 q x + 2 * deriv (stein q) x)) x := by
  have he := (((h.sol_diff x).hasDerivAt).add
    ((hasDerivAt_id x).mul (h.sol_diff' x).hasDerivAt)).add (h.diff' x).hasDerivAt
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, d2]; ring
  · exact Eventually.of_forall fun z => (h.second z).deriv

lemma sol_diff'' : Differentiable ℝ (d2 (stein q)) := fun x => (h.third_eq x).differentiableAt

lemma fourth_eq (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (d3 (stein q)) (x * d3 (stein q) x + 3 * d2 (stein q) x + d3 q x) x := by
  have he := ((hasDerivAt_id x).mul (h.sol_diff'' x).hasDerivAt).add
    ((h.third x hx).1.hasDerivAt.add ((h.sol_diff' x).hasDerivAt.const_mul 2))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, d3, d2]; ring
  · exact Eventually.of_forall fun z => (h.third_eq z).deriv

lemma second_zero : d2 (stein q) 0 = 0 := by
  have he : (fun y => q (-y)) = q := funext h.even
  have hp := h.lip.stein_reflect h.hL 0
  rw [neg_zero, he] at hp
  have hq := deriv_comp_neg q 0
  rw [he, neg_zero] at hq
  unfold d2
  rw [(h.second 0).deriv]
  linarith

lemma second_crude (x : ℝ) : |d2 (stein q) x| ≤ 11 * L := by
  rw [← norm_eq_abs]
  exact norm_deriv_le_of_lipschitz ((h.lip.stein_lip h.hL).withBound
    (mul_nonneg (by norm_num) h.hL))

lemma curvature (x : ℝ) : |d2 (stein q) x| ≤ M / 3 := by
  rw [abs_le]
  constructor
  · apply neg_le.mp
    refine barrier_le (R := fun y => -d2 (stein q) y) h.hM (by rw [h.second_zero, neg_zero])
      (B := 11 * L) (fun y => (neg_le_abs _).trans (h.second_crude y))
      h.sol_diff''.neg (fun y hy => ?_) x
    refine ⟨-d3 q y, neg_le_neg (le_trans (le_abs_self _) (h.third y hy).2), ?_⟩
    rw [show deriv (fun z => -d2 (stein q) z) = fun z => -d3 (stein q) z by
      funext z; exact (h.sol_diff'' z).hasDerivAt.neg.deriv]
    refine (h.fourth_eq y hy).neg.congr_deriv ?_
    ring
  · exact barrier_le h.hM h.second_zero (B := 11 * L)
      (fun y => (le_abs_self _).trans (h.second_crude y)) h.sol_diff''
      (fun y hy => ⟨_, (abs_le.mp (h.third y hy).2).1, h.fourth_eq y hy⟩) x

end SteinTest

theorem stein_curvature : SteinCurvature :=
  fun _ _ _ h => ⟨h.sol_diff'', h.fourth_eq, h.curvature⟩

end
end Halfspace.Noise

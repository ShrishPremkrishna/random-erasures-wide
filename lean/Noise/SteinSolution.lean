import Noise.SteinTail

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

variable {q : ℝ → ℝ} {L : ℝ}

lemma Lip.stein_bound_pos (hq : Lip q L) (hL : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    |stein q x| ≤ 5 * L := by
  have hc := hq.center hL x
  rw [abs_of_nonneg hx] at hc
  apply le_of_mul_le_mul_right _ (phi_pos x)
  calc
    _ = |(stein q x * phi x + (q x - Eg q) * tailMass x) - (q x - Eg q) * tailMass x| := by
      rw [add_sub_cancel_right, abs_mul, abs_of_pos (phi_pos x)]
    _ ≤ _ := abs_sub _ _
    _ ≤ L * tailGap x + L * (x + 1) * tailMass x := by
      apply add_le_add (hq.stein_separate hL x)
      rw [abs_mul, abs_of_nonneg (tailMass_nn x)]
      exact mul_le_mul_of_nonneg_right hc (tailMass_nn x)
    _ = L * (phi x + tailMass x) := by unfold tailGap; ring
    _ ≤ 5 * L * phi x := by nlinarith [tailMass_bound hx]

lemma Lip.stein_bound (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) : |stein q x| ≤ 5 * L := by
  rcases le_total 0 x with h | h
  · exact hq.stein_bound_pos hL h
  simpa only [neg_neg] using
    (show |stein q (- -x)| ≤ 5 * L by
      rw [hq.stein_reflect hL, abs_neg]
      exact hq.reflect.stein_bound_pos hL (neg_nonneg.2 h))

theorem stein_solution : SteinSolution := by
  intro q L hL hq x
  exact ⟨hq.stein_deriv hL x, hq.stein_upper hL x, hq.stein_reflect hL x, hq.stein_bound hL x⟩

lemma Lip.stein_x_deriv_pos (hq : Lip q L) (hL : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    |x * deriv (stein q) x| ≤ 3 * L := by
  have hc := hq.center hL x
  rw [abs_of_nonneg hx] at hc
  have hg := tailGap_nn x
  obtain ⟨_, h2, h1⟩ := tailGap_bounds hx
  apply le_of_mul_le_mul_right _ (phi_pos x)
  calc
    _ = |x ^ 2 * (stein q x * phi x + (q x - Eg q) * tailMass x) +
        (q x - Eg q) * (x * tailGap x)| := by
      rw [← abs_of_pos (phi_pos x), ← abs_mul, (hq.stein_deriv hL x).deriv,
        abs_of_pos (phi_pos x)]
      congr 1
      unfold tailGap
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ x ^ 2 * (L * tailGap x) + L * (x + 1) * (x * tailGap x) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_mul (q x - Eg q),
        abs_of_nonneg (mul_nonneg hx hg)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hq.stein_separate hL x) (sq_nonneg x))
        (mul_le_mul_of_nonneg_right hc (mul_nonneg hx hg))
    _ ≤ 3 * L * phi x := by
      linarith [mul_le_mul_of_nonneg_left h2 hL, mul_le_mul_of_nonneg_left h1 hL]

lemma Lip.stein_x_deriv (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) :
    |x * deriv (stein q) x| ≤ 3 * L := by
  rcases le_total 0 x with h | h
  · exact hq.stein_x_deriv_pos hL h
  have hh := hq.reflect.stein_x_deriv_pos hL (neg_nonneg.2 h)
  rw [(hq.reflect.stein_deriv hL (-x)).deriv, Eg_neg_arg, neg_neg,
    hq.reflect.stein_reflect hL, show (fun y => q (- -y)) = q by simp,
    neg_mul_neg, neg_mul, abs_neg] at hh
  rw [(hq.stein_deriv hL x).deriv]
  exact hh

lemma Lip.stein_lip (hq : Lip q L) (hL : 0 ≤ L) : Lip (deriv (stein q)) (11 * L) := by
  have hd (x : ℝ) : HasDerivAt (fun y => y * stein q y)
      (stein q x + x * deriv (stein q) x) x := by
    have h := (hasDerivAt_id x).mul (hq.stein_deriv hL x).differentiableAt.hasDerivAt
    rw [one_mul] at h
    exact h
  have hh : Lip (fun y => y * stein q y) (8 * L) := by
    refine Lip.of_deriv (fun x => (hd x).differentiableAt) (fun x => ?_)
    rw [(hd x).deriv]
    exact (abs_add_le _ _).trans (by linarith [hq.stein_bound hL x, hq.stein_x_deriv hL x])
  intro x y
  rw [(hq.stein_deriv hL x).deriv, (hq.stein_deriv hL y).deriv, add_sub_add_comm,
    sub_sub_sub_cancel_right]
  exact (abs_add_le _ _).trans (by linarith [hh x y, hq x y, mul_nonneg hL (abs_nonneg (x - y))])

theorem stein_regularity : SteinRegularity :=
  fun _ _ hL hq => ⟨hq.stein_x_deriv hL, hq.stein_lip hL⟩

end
end Halfspace.Noise

import Noise.SteinBase

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

def tailMass (x : ℝ) := ∫ y in Ioi x, phi y
def tailGap (x : ℝ) := phi x - x * tailMass x

lemma tailMass_nn (x : ℝ) : 0 ≤ tailMass x :=
  integral_nonneg (fun y => (phi_pos y).le)

lemma tailGap_eq (x : ℝ) :
    (∫ y in Ioi x, (y - x) * phi y) = tailGap x := by
  simp only [sub_mul]
  rw [integral_sub phi_first_int.integrableOn (phi_int.const_mul x).integrableOn,
    integral_const_mul, phi_first_tail]
  rfl

lemma tailGap_nn (x : ℝ) : 0 ≤ tailGap x := by
  rw [← tailGap_eq]
  exact setIntegral_nonneg measurableSet_Ioi
    (fun y (hy : x < y) => mul_nonneg (sub_nonneg.2 hy.le) (phi_pos y).le)

lemma tailGap_mul_le (x : ℝ) : x * tailGap x ≤ tailMass x := by
  have h : Integrable (fun y => (y - x) * phi y) := by
    simp only [sub_mul]
    exact phi_first_int.sub (phi_int.const_mul _)
  rw [← tailGap_eq, ← integral_const_mul]
  refine (setIntegral_mono_on (h.const_mul x).integrableOn
    (((phi_pow_int 2).sub (phi_first_int.const_mul x)).integrableOn) measurableSet_Ioi
    (fun y (hy : x < y) => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    nlinarith [mul_nonneg (sq_nonneg (y - x)) (phi_pos y).le]
  · simp only [Pi.sub_apply]
    rw [integral_sub (phi_pow_int 2).integrableOn (phi_first_int.const_mul x).integrableOn,
      integral_const_mul, phi_first_tail, phi_second_tail, add_sub_cancel_right]
    exact le_rfl

lemma tailGap_bounds {x : ℝ} (hx : 0 ≤ x) :
    tailGap x ≤ phi x ∧ x ^ 2 * tailGap x ≤ phi x ∧ x * tailGap x ≤ phi x := by
  have h := tailGap_nn x
  have he : tailGap x = phi x - x * tailMass x := rfl
  have ha : tailGap x ≤ phi x := by linarith [mul_nonneg hx (tailMass_nn x)]
  have hb : x ^ 2 * tailGap x ≤ phi x := by
    nlinarith [mul_le_mul_of_nonneg_left (tailGap_mul_le x) hx]
  exact ⟨ha, hb, by nlinarith [mul_nonneg (sq_nonneg (x - 1)) h]⟩

lemma tailMass_bound {x : ℝ} (hx : 0 ≤ x) : tailMass x ≤ 4 * phi x := by
  rcases le_total 1 x with h | h
  · have hh := tailGap_nn x
    unfold tailGap at hh
    nlinarith [tailMass_nn x, phi_pos x]
  have hk : 1 / 2 ≤ k0 := by
    have : 1 / 4 ≤ 2 / π := (le_div_iff₀ pi_pos).2 (by linarith [pi_lt_four])
    nlinarith [k0_sq, k0_pos]
  have he : 1 / 2 ≤ exp (-x ^ 2 / 2) := by nlinarith [add_one_le_exp (-x ^ 2 / 2)]
  have hm : tailMass x ≤ 1 / 2 := by
    rw [← phi_half]
    exact setIntegral_mono_set phi_int.integrableOn (Eventually.of_forall fun y => (phi_pos y).le)
      (Eventually.of_forall (Ioi_subset_Ioi hx))
  unfold phi
  nlinarith [mul_le_mul hk he (by norm_num) k0_pos.le]

lemma hasDerivAt_Iic {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, f y) (f x) x := by
  have he : (fun z => ∫ y in Iic z, f y) =
      fun z => (∫ y in (0 : ℝ)..z, f y) + ∫ y in Iic (0 : ℝ), f y := by
    funext z
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

variable {q : ℝ → ℝ} {L : ℝ}

lemma Lip.center_int (hq : Lip q L) (hL : 0 ≤ L) :
    Integrable (fun x => (q x - Eg q) * phi x) := by
  simp only [sub_mul]
  exact Integrable.sub (hq.gint hL) (phi_int.const_mul _)

lemma Lip.stein_deriv (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) :
    HasDerivAt (stein q) (x * stein q x + (q x - Eg q)) x := by
  have hc := (hq.withBound hL).continuous
  have h := hasDerivAt_Iic (hq.center_int hL) ((hc.sub continuous_const).mul phi_cont) x
  refine (h.div (phi_deriv x) (phi_pos x).ne').congr_deriv ?_
  unfold stein
  have hp := (phi_pos x).ne'
  field_simp
  ring

lemma Lip.stein_upper (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) :
    stein q x * phi x = -(∫ y in Ioi x, (q y - Eg q) * phi y) := by
  have hi := hq.center_int hL
  rw [stein, div_mul_cancel₀ _ (phi_pos x).ne', eq_neg_iff_add_eq_zero,
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  simp only [sub_mul]
  rw [integral_sub (hq.gint hL) (phi_int.const_mul _), integral_const_mul, phi_total, mul_one]
  exact sub_self _

lemma Lip.stein_reflect (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) :
    stein q (-x) = -stein (fun y => q (-y)) x := by
  apply mul_right_cancel₀ (phi_pos x).ne'
  rw [neg_mul, hq.reflect.stein_upper hL, neg_neg, Eg_neg_arg,
    stein, phi_neg, div_mul_cancel₀ _ (phi_pos x).ne', ← integral_comp_neg_Ioi]
  simp only [phi_neg]

lemma Lip.stein_separate (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) :
    |stein q x * phi x + (q x - Eg q) * tailMass x| ≤ L * tailGap x := by
  rw [hq.stein_upper hL, tailMass, ← integral_const_mul, neg_add_eq_sub,
    ← integral_sub (phi_int.const_mul _).integrableOn (hq.center_int hL).integrableOn,
    ← tailGap_eq, ← integral_const_mul]
  have hi : Integrable (fun y => (y - x) * phi y) := by
    simp only [sub_mul]
    exact phi_first_int.sub (phi_int.const_mul _)
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
    (((phi_int.const_mul _).sub (hq.center_int hL)).abs.integrableOn)
    (hi.const_mul L).integrableOn measurableSet_Ioi (fun y (hy : x < y) => ?_))
  simp only [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (phi_pos _)]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (phi_pos y).le
  simpa only [abs_sub_comm x y, abs_of_pos (sub_pos.2 hy)] using hq x y

end
end Halfspace.Noise

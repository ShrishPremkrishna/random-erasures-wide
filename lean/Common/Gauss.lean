import Mathlib

/-! # Gaussian integrals over half-lines, and exponentials at rational points -/
namespace Halfspace.Erasure.OP
open Real MeasureTheory Set Filter Topology
noncomputable section

/-- `∫_L^∞ t ^ k exp (-c t²) dt`. -/
def TI (k : ℕ) (c L : ℝ) : ℝ := ∫ t in Ioi L, t ^ k * exp (-(c * t ^ 2))

theorem TI_integrable (k : ℕ) {c L : ℝ} (hc : 0 < c) : IntegrableOn (fun t => t ^ k * exp (-(c * t ^ 2))) (Ioi L) := by
  have := (integrable_rpow_mul_exp_neg_mul_sq hc (s := k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).integrableOn (s := Ioi L)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast, neg_mul]

theorem pow_exp_tendsto (k : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => t ^ k * exp (-(c * t ^ 2))) atTop (𝓝 0) := by
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun t : ℝ => t ^ k * exp (-t)) atTop (𝓝 0) := h1
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with t ht; positivity
  · filter_upwards [eventually_ge_atTop (1 / c), eventually_ge_atTop 0] with t ht h0
    have : 1 ≤ c * t := by rw [div_le_iff₀ hc] at ht; linarith
    gcongr; nlinarith

theorem TI_one {c : ℝ} (hc : 0 < c) (L : ℝ) : TI 1 c L = exp (-(c * L ^ 2)) / (2 * c) := by
  have hd : ∀ t ∈ Ioi L, HasDerivAt (fun t : ℝ => -(exp (-(c * t ^ 2)) / (2 * c))) (t ^ 1 * exp (-(c * t ^ 2))) t := fun t _ => by
    refine ((((hasDerivAt_pow 2 t).const_mul c).neg.exp).div_const (2 * c)).neg.congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp; push_cast; ring
  have hl : Tendsto (fun t : ℝ => -(exp (-(c * t ^ 2)) / (2 * c))) atTop (𝓝 0) := by
    have := ((pow_exp_tendsto 0 hc).div_const (2 * c)).neg
    simpa using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) hd (TI_integrable 1 hc) hl
  rw [TI, h]; ring

theorem TI_step (k : ℕ) {c : ℝ} (hc : 0 < c) (L : ℝ) : TI (k + 2) c L = L ^ (k + 1) * exp (-(c * L ^ 2)) / (2 * c) + (k + 1) / (2 * c) * TI k c L := by
  have hd : ∀ t ∈ Ioi L, HasDerivAt (fun t : ℝ => t ^ (k + 1) * exp (-(c * t ^ 2))) ((k + 1) * (t ^ k * exp (-(c * t ^ 2))) - 2 * c * (t ^ (k + 2) * exp (-(c * t ^ 2)))) t := fun t _ => by
    refine ((hasDerivAt_pow (k + 1) t).mul (((hasDerivAt_pow 2 t).const_mul c).neg.exp)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.neg_apply]; push_cast; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) hd
    (((TI_integrable k hc).const_mul _).sub ((TI_integrable (k + 2) hc).const_mul _)) (pow_exp_tendsto (k + 1) hc)
  rw [integral_sub ((TI_integrable k hc).const_mul _) ((TI_integrable (k + 2) hc).const_mul _), integral_const_mul, integral_const_mul] at h
  change (k + 1 : ℝ) * TI k c L - 2 * c * TI (k + 2) c L = _ at h
  field_simp; linarith

theorem TI_zero {c : ℝ} : TI 0 c 0 = √(π / c) / 2 := by
  have := integral_gaussian_Ioi c
  rw [TI, ← this]; simp

theorem TI_nonneg (k : ℕ) {c L : ℝ} (hL : 0 ≤ L) : 0 ≤ TI k c L :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by have : 0 < t := lt_of_le_of_lt hL ht
                                                      positivity

/-- One more power costs a factor `1 / L`. -/
theorem TI_succ (k : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) : TI k c L ≤ TI (k + 1) c L / L := by
  rw [le_div_iff₀ hL, mul_comm, TI, ← integral_const_mul]
  refine setIntegral_mono_on ((TI_integrable k hc).const_mul _) (TI_integrable (k + 1) hc) measurableSet_Ioi fun t ht => ?_
  have ht' : L < t := ht
  have : 0 < t := hL.trans ht'
  have h1 : L * (t ^ k * exp (-(c * t ^ 2))) ≤ t * (t ^ k * exp (-(c * t ^ 2))) := mul_le_mul_of_nonneg_right ht'.le (by positivity)
  exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

/-- A bound for the exponential by a power. -/
theorem exp_neg_le (m : ℕ) {x y r : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxy : x ≤ y) (h : 1 ≤ r * (1 + x / m) ^ m) : exp (-y) ≤ r := by
  have h1 : (1 + x / m) ^ m ≤ exp x := by
    have h2 := add_one_le_exp (x / m)
    have h3 : (0 : ℝ) < m := by exact_mod_cast hm
    calc _ ≤ exp (x / m) ^ m := by gcongr; linarith
      _ = _ := by rw [← exp_natCast_mul]; congr 1; field_simp
  have h4 : 0 < (1 + x / m) ^ m := by positivity
  have h5 : 0 ≤ r := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc h4; linarith
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by by_contra hc; push Not at hc; have : r = 0 := le_antisymm hc h5; rw [this] at h; linarith)]
  have h6 : r⁻¹ ≤ (1 + x / m) ^ m := by
    rcases h5.eq_or_lt with h0 | h0
    · rw [← h0] at h; linarith
    · rw [inv_le_iff_one_le_mul₀ h0, mul_comm]; linarith
  exact h6.trans (h1.trans (exp_le_exp.2 hxy))

end
end Halfspace.Erasure.OP

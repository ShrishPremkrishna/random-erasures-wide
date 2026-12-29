import Common.Kernel
import Half.Moment

/-! # The absolute value under the band-limited majorant -/
namespace Halfspace.Erasure.OP
open Real MeasureTheory Set
noncomputable section

theorem psi_div_integrable {T : ℝ} (hT : 0 < T) (c : ℝ → ℝ) (hc : Continuous c) (hc1 : ∀ t, |c t| ≤ 1) :
    IntegrableOn (fun t => (1 - psi (t / T)) * c t / t ^ 2) (Ioi 0) := by
  have h0 : Integrable (fun t : ℝ => (π ^ 2 / (2 * T ^ 2) + 1) * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  have := continuous_psi
  refine h0.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht : (0 : ℝ) < t := ht
  have h1 := one_sub_psi (t / T)
  have h2 := psi_nonneg (t / T)
  have h3 : 0 ≤ 1 - psi (t / T) := by linarith [psi_le_one (t / T)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg h3, abs_of_pos (by positivity : 0 < t ^ 2), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (1 - psi (t / T)) * |c t| ≤ 1 - psi (t / T) := mul_le_of_le_one_right h3 (hc1 t)
  have h5 : π ^ 2 * (t / T) ^ 2 / 2 = π ^ 2 / (2 * T ^ 2) * t ^ 2 := by field_simp
  rw [h5] at h1
  have h6 : (1 - psi (t / T)) * |c t| * t ^ 2 ≤ 1 * t ^ 2 := by gcongr; linarith
  linarith

theorem major_integrable {T : ℝ} (hT : 0 < T) (y : ℝ) : IntegrableOn (fun t => (1 - psi (t / T) * cos (t * y)) / t ^ 2) (Ioi 0) := by
  refine ((one_sub_cos_integrable y).add (psi_div_integrable hT (fun t => cos (t * y)) (by fun_prop) fun t => abs_cos_le_one _)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

/-- Two symmetric shifts. -/
theorem abs_le_shift (y u : ℝ) : |y| ≤ 2 / π * ∫ t in Ioi (0 : ℝ), (1 - cos (t * y) * cos (t * u)) / t ^ 2 := by
  have h1 : |y| ≤ (|y + u| + |y - u|) / 2 := by
    have := abs_add_le (y + u) (y - u)
    rw [show y + u + (y - u) = 2 * y by ring, abs_mul, abs_two] at this; linarith
  refine h1.trans (le_of_eq ?_)
  rw [abs_eq_int (y + u), abs_eq_int (y - u), ← mul_add, mul_div_assoc, ← integral_add (one_sub_cos_integrable _) (one_sub_cos_integrable _), ← integral_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [mul_add, mul_sub, cos_add, cos_sub]; ring

theorem shift_integrable (y u : ℝ) : IntegrableOn (fun t => (1 - cos (t * y) * cos (t * u)) / t ^ 2) (Ioi 0) := by
  have h : IntegrableOn (fun t => ((1 - cos (t * (y + u))) / t ^ 2 + (1 - cos (t * (y - u))) / t ^ 2) / 2) (Ioi 0) :=
    ((one_sub_cos_integrable (y + u)).add (one_sub_cos_integrable (y - u))).div_const 2
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [mul_add, mul_sub, cos_add, cos_sub]; ring

/-- The absolute value is at most its mean under the shifts by the density. -/
theorem major {T : ℝ} (hT : 0 < T) (y : ℝ) : |y| ≤ 2 / π * ∫ t in Ioi (0 : ℝ), (1 - psi (t / T) * cos (t * y)) / t ^ 2 := by
  set F : ℝ → ℝ → ℝ := fun ξ t => rho ξ * ((1 - cos (t * y) * cos (t * (2 * π * ξ / T))) / t ^ 2) with hF
  have e1 : ∀ t ξ : ℝ, cos (t * (2 * π * ξ / T)) = cos (2 * π * ξ * (t / T)) := fun t ξ => by congr 1; ring
  have i1 : ∀ s, Integrable fun ξ => rho ξ * cos (2 * π * ξ * s) := fun s =>
    rho_integrable.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have i2 : ∀ t, Integrable fun ξ => F ξ t := fun t => by
    refine ((rho_integrable.sub ((i1 (t / T)).const_mul (cos (t * y)))).div_const (t ^ 2)).congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hF, e1, Pi.sub_apply]; ring
  have e2 : ∀ t, ∫ ξ, F ξ t = (1 - psi (t / T) * cos (t * y)) / t ^ 2 := fun t => by
    have : ∀ ξ, F ξ t = (rho ξ - cos (t * y) * (rho ξ * cos (2 * π * ξ * (t / T)))) / t ^ 2 := fun ξ => by simp only [hF, e1]; ring
    simp only [this]
    rw [integral_div, integral_sub rho_integrable ((i1 _).const_mul _), integral_const_mul, int_rho_cos, int_rho, mul_comm (cos _)]
  have pos : ∀ y u t : ℝ, 0 ≤ (1 - cos (t * y) * cos (t * u)) / t ^ 2 := fun y u t => by
    have h := (abs_le.1 (abs_cos_le_one (t * y))); have h' := (abs_le.1 (abs_cos_le_one (t * u)))
    exact div_nonneg (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - cos (t * y)) (by linarith : 0 ≤ 1 + cos (t * u)), mul_nonneg (by linarith : 0 ≤ 1 + cos (t * y)) (by linarith : 0 ≤ 1 - cos (t * u))]) (sq_nonneg _)
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (Function.uncurry F) := by
      have := continuous_rho.measurable
      simp only [hF, Function.uncurry_def]; fun_prop
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun t => i2 t, ?_⟩
    refine (major_integrable hT y).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← e2 t]
    refine integral_congr_ae ?_
    filter_upwards [rho_nonneg] with ξ h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h (pos _ _ _))]
  have sw := integral_integral_swap (f := F) hint
  simp only [e2] at sw
  rw [← sw, ← integral_const_mul]
  calc |y| = ∫ ξ, rho ξ * |y| := by rw [integral_mul_const, int_rho, one_mul]
    _ ≤ _ := by
      refine integral_mono_ae (rho_integrable.mul_const _) (hint.integral_prod_left.const_mul _) ?_
      filter_upwards [rho_nonneg] with ξ h
      simp only [hF]
      rw [integral_const_mul]
      calc _ ≤ rho ξ * (2 / π * ∫ t in Ioi (0 : ℝ), (1 - cos (t * y) * cos (t * (2 * π * ξ / T))) / t ^ 2) := by gcongr; exact abs_le_shift _ _
        _ = _ := by ring

end
end Halfspace.Erasure.OP

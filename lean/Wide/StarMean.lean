import Wide.StarErr
import Half.Fourier1d
import Half.Moment

/-! # The mean of the majorant (Section 7) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem gauss_moments : (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 0 * exp (-t ^ 2 / 2)) = k0 ∧ (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2)) = k0 ∧
    (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-t ^ 2 / 2)) = 3 * k0 := by
  have e : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), t ^ k * exp (-t ^ 2 / 2) = TI k (1 / 2) 0 := fun k => by
    rw [TI]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 2; ring
  have h0 : 2 / π * TI 0 (1 / 2) 0 = k0 := by
    have hp := pi_pos
    have h1 : √(π / (1 / 2)) = √(2 / π) * π := by
      rw [show π / (1 / 2) = 2 / π * π ^ 2 by field_simp, sqrt_mul (by positivity), sqrt_sq hp.le]
    rw [TI_zero, h1, k0]; field_simp
  have h2 := TI_step 0 (c := 1 / 2) (by norm_num) 0
  have h4 := TI_step 2 (c := 1 / 2) (by norm_num) 0
  norm_num at h2 h4 h0
  rw [e, e, e]; norm_num
  rw [h4, h2]
  exact ⟨h0, h0, by linarith⟩

theorem MA_le (hb : 0 < B4 v / p) {a4 a6 : ℝ} (ha : 0 ≤ a4) (ha6 : 0 ≤ a6)
    (hφ : ∀ t, 0 < t → 0 ≤ phi p v t - exp (-t ^ 2 / 2) ∧ exp (-t ^ 2 / 2) * (B4 v / p * (a4 * t ^ 4 - a6 * t ^ 6)) ≤ phi p v t - exp (-t ^ 2 / 2)) :
    MA km p v (TS (B4 v / p)) ≤ k0 + k0 * (B4 v / p) * (1 / 24 - a4 + 3 * a6 + B4 v / p * a4 / 8) := by
  set b := B4 v / p
  have hT := TS_pos hb
  have g := fun k : ℕ => pow_gauss_integrable k
  have hI : IntegrableOn (fun t : ℝ => (1 - exp (-t ^ 2 / 2)) / t ^ 2 + b / 24 * (t ^ 0 * exp (-t ^ 2 / 2)) + -(b * a4) * (t ^ 2 * exp (-t ^ 2 / 2)) + (b * a6 + b ^ 2 * a4 / 24) * (t ^ 4 * exp (-t ^ 2 / 2))) (Set.Ioi 0) :=
    ((one_sub_gauss_integrable.add ((g 0).const_mul _)).add ((g 2).const_mul _)).add ((g 4).const_mul _)
  have key := setIntegral_mono_on (mean_integrableA (p := p) kmult hT v) hI measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    obtain ⟨h1, h2⟩ := hφ t ht
    set N := exp (-t ^ 2 / 2)
    have N0 : 0 < N := exp_pos _
    set k := km (t / TS b)
    have k0' : 0 ≤ k := km_nn _
    have k1 : k ≤ 1 := km_le _
    have k2 : 1 - k ≤ b * t ^ 2 / 24 := by
      refine (km_quad (div_pos ht hT)).trans (le_of_eq ?_)
      rw [TS, div_div_eq_mul_div, div_pow, mul_pow t, sq_sqrt hb.le]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h2 k0'
    have h4 : (1 - k) * (N * (b * (a4 * t ^ 4 - a6 * t ^ 6))) ≤ b * t ^ 2 / 24 * (N * (b * (a4 * t ^ 4))) := by
      have : N * (b * (a4 * t ^ 4 - a6 * t ^ 6)) ≤ N * (b * (a4 * t ^ 4)) := by
        have : 0 ≤ a6 * t ^ 6 := by positivity
        gcongr; linarith
      calc _ ≤ (1 - k) * (N * (b * (a4 * t ^ 4))) := mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ _ := by gcongr
    have h5 : (1 - k) * N ≤ b * t ^ 2 / 24 * N := by gcongr
    have h6 : 1 - k * phi p v t ≤ 1 - N + b * t ^ 2 / 24 * N + (-(N * (b * (a4 * t ^ 4 - a6 * t ^ 6))) + b * t ^ 2 / 24 * (N * (b * (a4 * t ^ 4)))) := by linarith
    rw [div_le_iff₀ t2]
    refine h6.trans (le_of_eq ?_)
    field_simp; ring
  have e1 := integral_add ((one_sub_gauss_integrable.add ((g 0).const_mul (b / 24))).add ((g 2).const_mul (-(b * a4)))) ((g 4).const_mul (b * a6 + b ^ 2 * a4 / 24))
  have e2 := integral_add (one_sub_gauss_integrable.add ((g 0).const_mul (b / 24))) ((g 2).const_mul (-(b * a4)))
  have e3 := integral_add one_sub_gauss_integrable ((g 0).const_mul (b / 24))
  simp only [Pi.add_apply] at key e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  obtain ⟨m0, m2, m4⟩ := gauss_moments
  have hk := k0_eq_int
  rw [MA]
  refine h8.trans (le_of_eq ?_)
  calc _ = 2 / π * (∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2) + b / 24 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 0 * exp (-t ^ 2 / 2))
        + -(b * a4) * (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2)) + (b * a6 + b ^ 2 * a4 / 24) * (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-t ^ 2 / 2)) := by ring
    _ = _ := by rw [m0, m2, m4, ← hk]; ring

theorem k0_bounds : 0.7978 ≤ k0 ∧ k0 ≤ 0.79789 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  constructor
  · rw [k0]; refine le_sqrt_of_sq_le ?_; rw [le_div_iff₀ pi_pos]; norm_num at p2 ⊢; linarith
  · rw [k0, sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]; norm_num at p1 ⊢; linarith

end
end Halfspace.Erasure.Wide

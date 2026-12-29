import Mathlib

/-! # A probability density whose characteristic function is supported on `[-1, 1]` -/
namespace Halfspace.Erasure.OP
open Real MeasureTheory Set FourierTransform
noncomputable section

/-- `Θ m = sin (π m) / π - m cos (π m)`. -/
def Th (m : ℝ) : ℝ := sin (π * m) / π - m * cos (π * m)

/-- `ψ s = (1 - |s|) cos (π s) + sin (π |s|) / π` on `[-1, 1]`, zero outside. -/
def psi (s : ℝ) : ℝ := Th (max (1 - |s|) 0)

theorem hasDerivAt_Th (m : ℝ) : HasDerivAt Th (π * m * sin (π * m)) m := by
  have h := (hasDerivAt_id m).const_mul π
  refine ((h.sin.div_const π).sub ((hasDerivAt_id m).mul h.cos)).congr_deriv ?_
  simp only [id]; field_simp; ring

theorem Th_zero : Th 0 = 0 := by simp [Th]
theorem Th_one : Th 1 = 1 := by simp [Th]

theorem Th_mono : MonotoneOn Th (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun x _ => (hasDerivAt_Th x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_Th x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Th x).deriv]
  have := sin_nonneg_of_nonneg_of_le_pi (x := π * x) (by have := pi_pos; have := hx.1; positivity) (by nlinarith [pi_pos, hx.2])
  have := hx.1; positivity

theorem continuous_psi : Continuous psi := by unfold psi Th; fun_prop

theorem psi_zero : psi 0 = 1 := by simp [psi, Th_one]
theorem psi_abs (s : ℝ) : psi |s| = psi s := by simp [psi]
theorem psi_out {s : ℝ} (h : 1 ≤ |s|) : psi s = 0 := by rw [psi, max_eq_right (by linarith), Th_zero]

theorem mem_max (s : ℝ) : max (1 - |s|) 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [abs_nonneg s]) zero_le_one⟩

theorem psi_nonneg (s : ℝ) : 0 ≤ psi s := by
  rw [← Th_zero]; exact Th_mono ⟨le_rfl, zero_le_one⟩ (mem_max s) (mem_max s).1

theorem psi_le_one (s : ℝ) : psi s ≤ 1 := by
  rw [← Th_one]; exact Th_mono (mem_max s) ⟨zero_le_one, le_rfl⟩ (mem_max s).2

/-- The variance: `1 - ψ s ≤ π² s² / 2`. -/
theorem one_sub_psi (s : ℝ) : 1 - psi s ≤ π ^ 2 * s ^ 2 / 2 := by
  -- `Θ 1 - Θ m ≤ π² (1 - m)² / 2`
  have key : ∀ m ∈ Icc (0 : ℝ) 1, 1 - Th m ≤ π ^ 2 * (1 - m) ^ 2 / 2 := fun m hm => by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => π ^ 2 * (1 - x) ^ 2 / 2 + Th x) (-(π ^ 2 * (1 - x)) + π * x * sin (π * x)) x := fun x => by
      refine (((((hasDerivAt_id x).const_sub 1).pow 2).const_mul (π ^ 2)).div_const 2 |>.add (hasDerivAt_Th x)).congr_deriv ?_
      simp only [id]; ring
    have h1 : AntitoneOn (fun x => π ^ 2 * (1 - x) ^ 2 / 2 + Th x) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h2 : sin (π * x) ≤ π * (1 - x) := by
        have := sin_le (x := π - π * x) (by nlinarith [pi_pos, hx.2])
        rw [sin_pi_sub] at this; linarith
      have h3 : π * x * sin (π * x) ≤ π * 1 * (π * (1 - x)) := by
        have h4 : 0 ≤ π * (1 - x) := mul_nonneg pi_pos.le (by linarith [hx.2])
        have := pi_pos; have := hx.1
        calc _ ≤ π * x * (π * (1 - x)) := by gcongr
          _ ≤ _ := by gcongr; exact hx.2.le
      linarith
    have := h1 hm ⟨zero_le_one, le_rfl⟩ hm.2
    simp only [Th_one] at this; linarith
  have h := key _ (mem_max s)
  refine h.trans ?_
  have h1 : (1 - max (1 - |s|) 0) ^ 2 ≤ |s| ^ 2 := by
    have := mem_max s
    exact pow_le_pow_left₀ (by linarith [this.2]) (by linarith [le_max_left (1 - |s|) 0]) 2
  rw [sq_abs] at h1; gcongr

/-! ## The transform -/

/-- The density. -/
def rho (ξ : ℝ) : ℝ := 2 * ∫ s in (0 : ℝ)..1, psi s * cos (2 * π * ξ * s)

theorem psi_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : psi s = (1 - s) * cos (π * s) + sin (π * s) / π := by
  rw [psi, abs_of_nonneg h0, max_eq_left (by linarith), Th, show π * (1 - s) = π - π * s by ring, sin_pi_sub, cos_pi_sub]; ring

theorem rho_eq {ξ : ℝ} (ha : 2 * π * ξ + π ≠ 0) (hb : 2 * π * ξ - π ≠ 0) :
    rho ξ = (1 + cos (2 * π * ξ)) * (1 / (2 * π * ξ + π) - 1 / (2 * π * ξ - π)) ^ 2 := by
  have hp := pi_ne_zero
  set x := 2 * π * ξ
  set A := x + π with hA
  set B := x - π with hB
  have hd : ∀ (A : ℝ), A ≠ 0 → ∀ s, HasDerivAt (fun s => (1 - s) * sin (A * s) / A - cos (A * s) / A ^ 2) ((1 - s) * cos (A * s)) s := fun A hA s => by
    have h := (hasDerivAt_id s).const_mul A
    refine ((((hasDerivAt_id s).const_sub 1).mul h.sin).div_const A |>.sub (h.cos.div_const (A ^ 2))).congr_deriv ?_
    simp only [id]; field_simp; ring
  have hc : ∀ (A : ℝ), A ≠ 0 → ∀ s, HasDerivAt (fun s => -cos (A * s) / A) (sin (A * s)) s := fun A hA s => by
    refine ((((hasDerivAt_id s).const_mul A).cos.neg).div_const A).congr_deriv ?_
    field_simp; simp only [id]
  have h1 : ∫ s in (0 : ℝ)..1, psi s * cos (x * s) = ∫ s in (0 : ℝ)..1,
      ((1 - s) * cos (A * s) + (1 - s) * cos (B * s)) / 2 + (sin (A * s) - sin (B * s)) / (2 * π) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [psi_eq hs.1 hs.2, show A * s = x * s + π * s by rw [hA]; ring, show B * s = x * s - π * s by rw [hB]; ring, cos_add, cos_sub, sin_add, sin_sub]
    field_simp; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => ((hd A ha s).add (hd B hb s)).div_const 2 |>.add (((hc A ha s).sub (hc B hb s)).div_const (2 * π)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have cA : cos A = -cos x := cos_add_pi x
  have cB : cos B = -cos x := cos_sub_pi x
  have e : 1 / A - 1 / B = -(2 * π) / (A * B) := by field_simp; rw [hA, hB]; ring
  rw [rho, h1, h2]
  simp only [Pi.add_apply, Pi.sub_apply, mul_one, mul_zero, cos_zero, sin_zero, cA, cB, sub_self, zero_mul]
  have e2 : A - B = 2 * π := by rw [hA, hB]; ring
  field_simp
  linear_combination (-(1 + cos x) * A * B) * e2

theorem rho_le (ξ : ℝ) : |rho ξ| ≤ 4 * (1 + ξ ^ 2)⁻¹ := by
  have hp := pi_pos
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (ξ ^ 2) 1 with h | h
  · have h1 : |∫ s in (0 : ℝ)..1, psi s * cos (2 * π * ξ * s)| ≤ 1 * |1 - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psi_nonneg s)]
      exact (mul_le_of_le_one_right (psi_nonneg s) (abs_cos_le_one _)).trans (psi_le_one s)
    rw [rho, abs_mul, abs_two]; norm_num at h1; nlinarith [abs_nonneg (∫ s in (0 : ℝ)..1, psi s * cos (2 * π * ξ * s))]
  · have hne : 0 < 4 * ξ ^ 2 - 1 := by linarith
    have hab : (2 * π * ξ + π) * (2 * π * ξ - π) = π ^ 2 * (4 * ξ ^ 2 - 1) := by ring
    have h0 : (2 * π * ξ + π) * (2 * π * ξ - π) ≠ 0 := by rw [hab]; positivity
    rw [rho_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    have e : 1 / (2 * π * ξ + π) - 1 / (2 * π * ξ - π) = -2 / (π * (4 * ξ ^ 2 - 1)) := by
      have h1 := left_ne_zero_of_mul h0; have h2 := right_ne_zero_of_mul h0
      rw [div_sub_div _ _ h1 h2, hab]; field_simp; ring
    rw [e, abs_of_nonneg (mul_nonneg (by linarith [neg_one_le_cos (2 * π * ξ)]) (sq_nonneg _)), div_pow, mul_pow]
    have h3 : 3 * ξ ^ 2 ≤ 4 * ξ ^ 2 - 1 := by linarith
    have h4 : 9 * ξ ^ 2 ≤ π ^ 2 * (4 * ξ ^ 2 - 1) ^ 2 := by
      have a1 : (3 * ξ ^ 2) ^ 2 ≤ (4 * ξ ^ 2 - 1) ^ 2 := by gcongr
      have a2 : 1 ≤ π ^ 2 := one_le_pow₀ (by linarith [pi_gt_three])
      have a3 : ξ ^ 2 * 1 ≤ ξ ^ 2 * ξ ^ 2 := by gcongr
      have a4 : 1 * (4 * ξ ^ 2 - 1) ^ 2 ≤ π ^ 2 * (4 * ξ ^ 2 - 1) ^ 2 := by gcongr
      linarith
    have h5 : (-2 : ℝ) ^ 2 / (π ^ 2 * (4 * ξ ^ 2 - 1) ^ 2) ≤ 4 / (9 * ξ ^ 2) := by
      norm_num; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) h4
    calc _ ≤ 2 * (4 / (9 * ξ ^ 2)) * (1 + ξ ^ 2) := by gcongr; linarith [cos_le_one (2 * π * ξ)]
      _ ≤ 2 * (4 / (9 * ξ ^ 2)) * (2 * ξ ^ 2) := by gcongr; linarith
      _ = 16 / 9 * (ξ ^ 2 / ξ ^ 2) := by ring
      _ ≤ 4 := by rw [div_self (by linarith)]; norm_num

theorem continuous_rho : Continuous rho := by
  unfold rho
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
  have := continuous_psi
  simp only [Function.uncurry_def]; fun_prop

theorem rho_integrable : Integrable rho := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' continuous_rho.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]; exact rho_le ξ

theorem rho_nonneg : ∀ᵐ ξ : ℝ, 0 ≤ rho ξ := by
  filter_upwards [(Set.toFinite ({1 / 2, -1 / 2} : Set ℝ)).countable.ae_notMem volume] with ξ h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  have hp := pi_ne_zero
  rw [rho_eq (fun h' => h.2 ?_) fun h' => h.1 ?_]
  · exact mul_nonneg (by linarith [neg_one_le_cos (2 * π * ξ)]) (sq_nonneg _)
  · have : π * (2 * ξ + 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hp; linarith
  · have : π * (2 * ξ - 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hp; linarith

theorem psi_support : HasCompactSupport psi := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => psi_out ?_
  by_contra h; push Not at h
  exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

theorem psi_integrable : Integrable psi := continuous_psi.integrable_of_hasCompactSupport psi_support

theorem psi_mul_integrable {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun s => psi s * g s := by
  have := continuous_psi
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_)
  rw [psi_out, zero_mul]
  by_contra h; push Not at h
  exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

theorem int_psi_cos (x : ℝ) : ∫ s, psi s * cos (x * s) = 2 * ∫ s in (0 : ℝ)..1, psi s * cos (x * s) := by
  have h1 : ∀ s, psi s * cos (x * s) = (fun s => psi s * cos (x * s)) |s| := fun s => by
    have h2 : cos (x * |s|) = cos (x * s) := by
      rcases abs_choice s with h | h
      · rw [h]
      · rw [h, mul_neg, cos_neg]
    simp only [psi_abs, h2]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_comp_abs (f := fun s => psi s * cos (x * s)), intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun s hs => hs.1) fun s hs => ?_)
  have h0 : (0 : ℝ) < s := hs.1
  have h2 : 1 ≤ |s| := by
    rw [abs_of_pos h0]; by_contra h; push Not at h; exact hs.2 ⟨h0, h.le⟩
  rw [psi_out h2, zero_mul]

theorem int_psi_sin (x : ℝ) : ∫ s, psi s * sin (x * s) = 0 := by
  have h := integral_neg_eq_self (fun s => psi s * sin (x * s)) volume
  have h2 : ∀ s, psi (-s) * sin (x * -s) = -(psi s * sin (x * s)) := fun s => by
    rw [← psi_abs, abs_neg, psi_abs, mul_neg, sin_neg]; ring
  simp only [h2] at h
  rw [integral_neg] at h; linarith

theorem fourier_psi (ξ : ℝ) : 𝓕 (fun s => (psi s : ℂ)) ξ = (rho ξ : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  have h1 : ∀ s : ℝ, Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • (psi s : ℂ) =
      ((psi s * cos (2 * π * ξ * s) : ℝ) : ℂ) - ((psi s * sin (2 * π * ξ * s) : ℝ) : ℂ) * Complex.I := fun s => by
    rw [show -2 * π * s * ξ = -(2 * π * ξ * s) by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg, smul_eq_mul]
    push_cast; ring
  have i1 : Integrable fun s => psi s * cos (2 * π * ξ * s) := psi_mul_integrable (by fun_prop)
  have i2 : Integrable fun s => psi s * sin (2 * π * ξ * s) := psi_mul_integrable (by fun_prop)
  have j1 : Integrable (fun s => ((psi s * cos (2 * π * ξ * s) : ℝ) : ℂ)) := i1.ofReal
  have j2 : Integrable (fun s => ((psi s * sin (2 * π * ξ * s) : ℝ) : ℂ)) := i2.ofReal
  have j3 : Integrable (fun s => ((psi s * sin (2 * π * ξ * s) : ℝ) : ℂ) * Complex.I) := j2.mul_const _
  have k1 : ∫ s, ((psi s * cos (2 * π * ξ * s) : ℝ) : ℂ) = (rho ξ : ℂ) := by rw [integral_complex_ofReal, int_psi_cos, rho]
  have k2 : ∫ s, ((psi s * sin (2 * π * ξ * s) : ℝ) : ℂ) = 0 := by rw [integral_complex_ofReal, int_psi_sin, Complex.ofReal_zero]
  calc _ = ∫ s, (((psi s * cos (2 * π * ξ * s) : ℝ) : ℂ) - ((psi s * sin (2 * π * ξ * s) : ℝ) : ℂ) * Complex.I) := integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = _ := by rw [integral_sub j1 j3, k1, integral_mul_const, k2, zero_mul, sub_zero]

/-- The characteristic function of the density. -/
theorem int_rho_cos (s : ℝ) : ∫ ξ, rho ξ * cos (2 * π * ξ * s) = psi s := by
  have h1 : 𝓕 (fun s => (psi s : ℂ)) = fun ξ => (rho ξ : ℂ) := funext fourier_psi
  have h := congrFun (Continuous.fourierInv_fourier_eq (f := fun s => (psi s : ℂ)) (Complex.continuous_ofReal.comp continuous_psi) psi_integrable.ofReal
    (by rw [h1]; exact rho_integrable.ofReal)) s
  rw [h1, Real.fourierInv_eq'] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Complex.reCLM_apply, smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    rw [mul_comm]; congr 2; simp [inner]; ring
  · refine rho_integrable.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

theorem int_rho : ∫ ξ, rho ξ = 1 := by have := int_rho_cos 0; simpa [psi_zero] using this

end
end Halfspace.Erasure.OP

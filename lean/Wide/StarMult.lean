import Wide.StarMajor

/-! # The multiplier `k` (`ψ` in the paper): the integral formula, and `Mult km` -/
namespace Halfspace.Erasure.Wide
open Real Finset OP MeasureTheory Filter Topology
noncomputable section

theorem km_in {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : km s = kk (π * s) := ite_eq_left ⟨h0, h1⟩
theorem km_out {s : ℝ} (h : 1 ≤ s) : km s = 0 := ite_eq_right fun h' => absurd h'.2 (not_lt.2 h)

theorem km_range {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < π * s ∧ π * s < π := ⟨mul_pos pi_pos h0, by have := mul_lt_mul_of_pos_left h1 pi_pos; linarith⟩

theorem km_nn (s : ℝ) : 0 ≤ km s := by
  unfold km; split_ifs with h
  · have := km_range h.1 h.2; exact kk_nonneg this.1 this.2
  · exact le_rfl

theorem km_le (s : ℝ) : km s ≤ 1 := by
  unfold km; split_ifs with h
  · have := km_range h.1 h.2; exact kk_le_one this.1 this.2
  · exact zero_le_one

/-- `1 - k (u) ≤ u² / 24` with `u = 2 π s`. -/
theorem km_quad {s : ℝ} (hs : 0 < s) : 1 - km s ≤ π ^ 2 / 6 * s ^ 2 := by
  rcases lt_or_ge s 1 with h | h
  · have h2 := km_range hs h
    rw [km_in hs h]; have := kk_quad h2.1 h2.2; linarith [show (π * s) ^ 2 / 6 = π ^ 2 / 6 * s ^ 2 by ring]
  · rw [km_out h]
    have : 1 ≤ s ^ 2 := by nlinarith
    have h3 : 1 ≤ π ^ 2 / 6 := by nlinarith [pi_gt_three]
    nlinarith

theorem km_meas : Measurable km := by
  unfold km kk
  exact Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) (by fun_prop) measurable_const

/-- One integration by parts. -/
theorem km_formula (x : ℝ) : ∫ s in Set.Ioi (0 : ℝ), (1 - km s * cos (2 * π * s * x)) / s ^ 2 = π ^ 2 * (x * N1 x) + (1 + cos (2 * π * x)) := by
  have hint : IntegrableOn (fun s => (1 - km s * cos (2 * π * s * x)) / s ^ 2) (Set.Ioi 0) := by
    have := mult_integrable km_meas km_nn km_le (by positivity) (fun s hs => km_quad hs) one_pos (2 * π * x)
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    change (1 - km (s / 1) * cos (s * (2 * π * x))) / s ^ 2 = _
    rw [div_one, show s * (2 * π * x) = 2 * π * s * x by ring]
  have h1 : ∫ s in Set.Ioi (1 : ℝ), (1 - km s * cos (2 * π * s * x)) / s ^ 2 = 1 := by
    have h2 : ∫ s in Set.Ioi (1 : ℝ), (1 - km s * cos (2 * π * s * x)) / s ^ 2 = ∫ s in Set.Ioi (1 : ℝ), s ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs : (1 : ℝ) < s := hs
      rw [km_out hs.le, zero_mul, sub_zero, rpow_neg (by linarith), ← one_div]; norm_num
    rw [h2, integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have h0 : ∫ s in Set.Ioo (0 : ℝ) 1, ((1 - km s * cos (2 * π * s * x)) / s ^ 2 - π ^ 2 * x * (2 * (1 - s) * sin (2 * π * s * x) / sin (π * s))) = cos (2 * π * x) := by
    have hi := (hint.mono_set (fun _ h => h.1 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0)).sub ((N1_int x).const_mul (π ^ 2 * x))
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => π * (1 - s) * cos (2 * π * s * x) / sin (π * s) - s⁻¹)
        ((1 - km s * cos (2 * π * s * x)) / s ^ 2 - π ^ 2 * x * (2 * (1 - s) * sin (2 * π * s * x) / sin (π * s))) s := fun s hs => by
      have hS := (sin_pos' hs).ne'
      have hs0 := hs.1.ne'
      have a1 : HasDerivAt (fun s : ℝ => 2 * π * s * x) (2 * π * x) s := (((hasDerivAt_id s).const_mul (2 * π)).mul_const x).congr_deriv (by ring)
      have a2 : HasDerivAt (fun s : ℝ => π * s) π s := ((hasDerivAt_id s).const_mul π).congr_deriv (by ring)
      refine (((((hasDerivAt_id s).const_sub 1).const_mul π).mul a1.cos).div a2.sin hS |>.sub (hasDerivAt_inv hs0)).congr_deriv ?_
      rw [km_in hs.1 hs.2, kk]
      simp only [id, Pi.mul_apply]
      field_simp; ring
    have l0 : Tendsto (fun s => π * (1 - s) * cos (2 * π * s * x) / sin (π * s) - s⁻¹) (𝓝[>] 0) (𝓝 (-1)) := by
      have c1 : Tendsto (fun s : ℝ => sinc (π * s)) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun s : ℝ => sinc (π * s) := by fun_prop
        have := this.tendsto 0; simp only [mul_zero, sinc_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun s : ℝ => cos (2 * π * s * x)) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun s : ℝ => cos (2 * π * s * x) := by fun_prop
        have := this.tendsto 0; simp only [mul_zero, zero_mul, cos_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      have c3 : Tendsto (fun s : ℝ => (cos (2 * π * s * x) - sinc (π * s)) / s) (𝓝[>] 0) (𝓝 0) := by
        set C := (2 * π * x) ^ 2 / 2 + π ^ 2 / 6 with hC
        have c4 : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun s : ℝ => C * s := by fun_prop
          have := this.tendsto 0; simp only [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ c4
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs : (0 : ℝ) < s := hs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
        have b1 := one_sub_sq_div_two_le_cos (x := 2 * π * s * x)
        have b2 := cos_le_one (2 * π * s * x)
        have b3 := one_sub_sinc (π * s)
        have b4 := (abs_le.1 (abs_sinc_le_one (π * s))).2
        have b5 : 0 ≤ π ^ 2 / 6 * s ^ 2 := by positivity
        have b6 : 0 ≤ (2 * π * x) ^ 2 / 2 * s ^ 2 := by positivity
        rw [hC]
        constructor <;> nlinarith
      have h3 := (c3.div c1 one_ne_zero).sub (c2.div c1 one_ne_zero)
      norm_num at h3
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      have hS := (sin_pos' hs).ne'
      have hs0 := hs.1.ne'
      have hp : π * s ≠ 0 := mul_ne_zero pi_pos.ne' hs0
      rw [sinc_of_ne_zero hp]
      field_simp; ring
    have l1 : Tendsto (fun s => π * (1 - s) * cos (2 * π * s * x) / sin (π * s) - s⁻¹) (𝓝[<] 1) (𝓝 (cos (2 * π * x) - 1)) := by
      have c1 : Tendsto (fun s : ℝ => cos (2 * π * s * x) / sinc (π * (1 - s)) - s⁻¹) (𝓝 1) (𝓝 (cos (2 * π * x) / 1 - 1⁻¹)) := by
        have h5 : Continuous fun s : ℝ => sinc (π * (1 - s)) := by fun_prop
        have h6 : Continuous fun s : ℝ => cos (2 * π * s * x) := by fun_prop
        have h7 := h5.tendsto 1
        have h8 := h6.tendsto 1
        simp only [sub_self, mul_zero, sinc_zero, mul_one] at h7 h8
        exact (h8.div h7 one_ne_zero).sub (tendsto_inv₀ one_ne_zero)
      rw [div_one, inv_one] at c1
      refine (c1.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      have hS := (sin_pos' hs).ne'
      have h9 : 1 - s ≠ 0 := by have := hs.2; intro h; linarith
      have hp : π * (1 - s) ≠ 0 := mul_ne_zero pi_pos.ne' h9
      rw [sinc_of_ne_zero hp, show π * (1 - s) = π - π * s by ring, sin_pi_sub, show π - π * s = π * (1 - s) by ring]
      field_simp
    rw [ioo_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi) l0 l1]
    ring
  rw [integral_sub (hint.mono_set (fun _ h => h.1 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0)) ((N1_int x).const_mul _), integral_const_mul, ← N1] at h0
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)), h1, integral_Ioc_eq_integral_Ioo]
  linarith

theorem km_major {T : ℝ} (hT : 0 < T) (y : ℝ) : |y| ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - km (t / T) * cos (t * y)) / t ^ 2 := by
  rcases (abs_nonneg y).eq_or_lt with h | h
  · rw [← h]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg ?_ (sq_nonneg t))
    have h1 := km_nn (t / T)
    have h2 := km_le (t / T)
    have h3 := cos_le_one (t * y)
    nlinarith
  set x := T * |y| / (2 * π) with hx
  have hx0 : 0 < x := by positivity
  have h1 := integral_comp_mul_left_Ioi (fun s => (1 - km s * cos (2 * π * s * x)) / s ^ 2) 0 (inv_pos.2 hT)
  rw [mul_zero, km_formula, inv_inv, smul_eq_mul] at h1
  have h2 : ∫ t in Set.Ioi (0 : ℝ), (1 - km (t / T) * cos (t * y)) / t ^ 2 = (T ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (1 - km (T⁻¹ * t) * cos (2 * π * (T⁻¹ * t) * x)) / (T⁻¹ * t) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    have e1 : cos (2 * π * (T⁻¹ * t) * x) = cos (t * y) := by
      rw [show 2 * π * (T⁻¹ * t) * x = t * |y| by rw [hx]; field_simp, ← cos_abs (t * y), abs_mul, abs_of_pos ht]
    rw [e1, show t / T = T⁻¹ * t by ring]; field_simp
  rw [h2, h1]
  have h3 := N1_ge hx0
  have e : 2 / π * ((T ^ 2)⁻¹ * (T * (π ^ 2 * (x * N1 x) + (1 + cos (2 * π * x))))) = 2 * π / T * (x * N1 x + (1 + cos (2 * π * x)) / π ^ 2) := by field_simp
  rw [e]
  calc |y| = 2 * π / T * x := by rw [hx]; field_simp
    _ ≤ _ := by gcongr

theorem kmult : Mult km where
  meas := km_meas
  nn := km_nn
  le := km_le
  out := fun _ h => km_out h
  quad := ⟨π ^ 2 / 6, by positivity, fun _ h => km_quad h⟩
  major := km_major

end
end Halfspace.Erasure.Wide

import Half.Dist

/-! # The integral of `exp (-c D ^ 2) / t ^ 2` far from zero -/

namespace Halfspace

open Real Finset MeasureTheory Filter

variable {n : ℕ}

/-- One coordinate: the function is periodic, and one period is part of a normal integral. -/
theorem int_dpi {α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (T : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ t in T..T + l, exp (-c * dpi (t * α) ^ 2 / α ^ 2) ≤ √(π / c) * (1 + l * |α|) := by
  have hα' : 0 < |α| := abs_pos.2 hα
  have hd : ∀ t, dpi (t * α) = dpi (t * |α|) := fun t => by
    rcases abs_choice α with h | h <;> rw [h]
    rw [mul_neg, dpi_neg_eq]
  set f : ℝ → ℝ := fun t => exp (-c * dpi (t * α) ^ 2 / α ^ 2) with hf
  have fc : Continuous f := by
    have := continuous_dpi; fun_prop
  have f0 : ∀ t, 0 ≤ f t := fun t => (exp_pos _).le
  set P := π / |α| with hP
  have P0 : 0 < P := div_pos pi_pos hα'
  have fp : Function.Periodic f P := fun t => by
    simp only [hf, hd]
    rw [add_mul, hP, div_mul_cancel₀ _ hα'.ne', periodic_dpi]
  have h1 : ∫ t in (-(P / 2))..(-(P / 2) + P), f t ≤ √(π / c) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian c]
    refine (setIntegral_mono_on fc.integrableOn_Ioc (integrable_exp_neg_mul_sq hc).integrableOn measurableSet_Ioc fun t ht => ?_).trans
      (setIntegral_le_integral (integrable_exp_neg_mul_sq hc) (Eventually.of_forall fun t => (exp_pos _).le))
    have h2 : abs (t * |α|) ≤ π / 2 := by
      rw [abs_mul, abs_abs]
      have : |t| ≤ P / 2 := abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩
      calc _ ≤ P / 2 * |α| := mul_le_mul_of_nonneg_right this hα'.le
        _ = _ := by rw [hP]; field_simp
    refine le_of_eq ?_
    simp only [hf, hd]
    rw [dpi_eq h2, sq_abs, mul_pow, sq_abs]; congr 1; field_simp
  set k := ⌈l / P⌉ with hk
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast Int.ceil_nonneg (div_nonneg hl P0.le)
  have k1 : l ≤ k * P := by rw [← div_le_iff₀ P0]; exact Int.le_ceil _
  have k2 : (k : ℝ) ≤ 1 + l * |α| := by
    have h3 := (Int.ceil_lt_add_one (l / P)).le
    have h4 : l / P ≤ l * |α| := by
      rw [hP, div_div_eq_mul_div]; exact div_le_self (by positivity) (by linarith [pi_gt_three])
    linarith
  calc _ ≤ ∫ t in T..T + k • P, f t := by
        rw [zsmul_eq_mul]
        exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) (Eventually.of_forall f0) (fc.intervalIntegrable _ _)
    _ = k * ∫ t in (-(P / 2))..(-(P / 2) + P), f t := by
        rw [fp.intervalIntegral_add_zsmul_eq _ _ fun _ _ => fc.intervalIntegrable _ _, fp.intervalIntegral_add_eq T (-(P / 2)), zsmul_eq_mul]
    _ ≤ (1 + l * |α|) * √(π / c) := mul_le_mul k2 h1 (intervalIntegral.integral_nonneg (by linarith) fun t _ => f0 t) (by positivity)
    _ = _ := mul_comm _ _

/-- The mean of exponentials, with weights `a i ^ 2`. -/
theorem exp_D_le (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (c t : ℝ) :
    exp (-c * D a t ^ 2) ≤ ∑ i, a i ^ 2 * exp (-c * dpi (t * a i) ^ 2 / a i ^ 2) := by
  have := convexOn_exp.map_sum_le (t := univ) (w := fun i => a i ^ 2) (p := fun i => -c * dpi (t * a i) ^ 2 / a i ^ 2)
    (fun _ _ => sq_nonneg _) ha fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  rw [D_sq_eq, mul_sum]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (a i) 0 with h | h
  · simp [h, dpi]
  · field_simp

theorem sum_cube_le (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) : ∑ i, a i ^ 2 * |a i| ≤ √(∑ i, a i ^ 4) := by
  refine le_sqrt_of_sq_le ?_
  have := sum_mul_sq_le_sq_mul_sq univ (fun i => a i ^ 2) fun i => |a i|
  simp only [sq_abs, ha, mul_one] at this
  refine this.trans (le_of_eq (sum_congr rfl fun i _ => by ring))

theorem int_D (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {c : ℝ} (hc : 0 < c) (T : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ t in T..T + l, exp (-c * D a t ^ 2) ≤ √(π / c) * (1 + l * √(∑ i, a i ^ 4)) := by
  have hcont : ∀ i, Continuous fun t : ℝ => a i ^ 2 * exp (-c * dpi (t * a i) ^ 2 / a i ^ 2) := fun i => by
    have := continuous_dpi; fun_prop
  have hD := continuous_D a
  calc _ ≤ ∫ t in T..T + l, ∑ i, a i ^ 2 * exp (-c * dpi (t * a i) ^ 2 / a i ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
          ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _) fun t _ => exp_D_le a ha c t
    _ = ∑ i, a i ^ 2 * ∫ t in T..T + l, exp (-c * dpi (t * a i) ^ 2 / a i ^ 2) := by
        rw [intervalIntegral.integral_finsetSum fun i _ => (hcont i).intervalIntegrable _ _]
        exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ i, a i ^ 2 * (√(π / c) * (1 + l * |a i|)) := by
        refine sum_le_sum fun i _ => ?_
        rcases eq_or_ne (a i) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (int_dpi h hc T hl) (sq_nonneg _)
    _ = √(π / c) * (1 + l * ∑ i, a i ^ 2 * |a i|) := by
        trans √(π / c) * (∑ i, a i ^ 2 + l * ∑ i, a i ^ 2 * |a i|)
        · rw [mul_sum, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
        · rw [ha]
    _ ≤ _ := by gcongr; exact sum_cube_le a ha

theorem inv_sq_integrable {T : ℝ} (hT : 0 < T) : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ioi T) := by
  refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hT).congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := hT.trans ht
  simp only
  rw [rpow_neg ht'.le, one_div]; norm_cast

theorem inv_sq_int {T : ℝ} (hT : 0 < T) : ∫ t in Set.Ioi T, 1 / t ^ 2 = 1 / T := by
  have h := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hT
  have e : ∫ t in Set.Ioi T, 1 / t ^ 2 = ∫ t in Set.Ioi T, t ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := hT.trans ht
    rw [rpow_neg ht'.le, one_div]; norm_cast
  rw [e, h]; norm_num; rw [rpow_neg_one]

/-- A continuous function with values in `[0, 1]`, divided by `t ^ 2`. -/
theorem div_sq_integrable_Ioi {g : ℝ → ℝ} (hg : Continuous g) (h1 : ∀ t, |g t| ≤ 1) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi T) := by
  refine Integrable.mono' (inv_sq_integrable hT) (hg.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  exact div_le_div_of_nonneg_right (h1 t) (sq_nonneg t)

/-- From a linear bound for the integral of `g` to a bound for the integral of `g / t ^ 2`. -/
theorem int_div_sq_le {g : ℝ → ℝ} (hg : Continuous g) (h1 : ∀ t, |g t| ≤ 1) {T K b : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h : ∀ l, 0 ≤ l → ∫ t in T..T + l, g t ≤ K * (1 + l * b)) :
    ∫ t in Set.Ioi T, g t / t ^ 2 ≤ K * (1 / T ^ 2 + 2 * b / T) := by
  have hi := div_sq_integrable_Ioi hg h1 hT
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi T hi tendsto_id) ?_
  filter_upwards [eventually_ge_atTop T] with X hX
  simp only [id]
  set v : ℝ → ℝ := fun s => ∫ t in T..s, g t with hv
  have v1 : ∀ s, T ≤ s → v s ≤ K * (1 + s * b) := fun s hs => by
    have := h (s - T) (by linarith)
    rw [add_sub_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK)
    nlinarith
  set Φ : ℝ → ℝ := fun s => (∫ t in T..s, g t / t ^ 2) - v s / s ^ 2 + K * (1 / s ^ 2 + 2 * b / s) with hΦ
  have hd : ∀ s, T ≤ s → HasDerivAt Φ (2 * (v s - K * (1 + s * b)) / s ^ 3) s := fun s hs => by
    have s0 : 0 < s := hT.trans_le hs
    have hmeas : Measurable fun t : ℝ => g t / t ^ 2 := hg.measurable.div (measurable_id.pow_const 2)
    have d1 : HasDerivAt (fun s => ∫ t in T..s, g t / t ^ 2) (g s / s ^ 2) s := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ hmeas.stronglyMeasurable.stronglyMeasurableAtFilter ?_
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]; exact hi.mono_set Set.Ioc_subset_Ioi_self
      · exact hg.continuousAt.div (continuousAt_id.pow 2) (by positivity)
    have d2 : HasDerivAt v (g s) s := (hg.integral_hasStrictDerivAt T s).hasDerivAt
    have d3 := d2.div (hasDerivAt_pow 2 s) (by positivity)
    have d4 := ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_pow 2 s) (by positivity)).add
      ((hasDerivAt_const s (2 * b)).div (hasDerivAt_id s) s0.ne')
    refine ((d1.sub d3).add (d4.const_mul K)).congr_deriv ?_
    simp only [id]; field_simp; ring
  have ha : AntitoneOn Φ (Set.Icc T X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs).1).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := (interior_subset hs).1
    have s0 : 0 < s := hT.trans_le hs'
    rw [(hd s hs').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [v1 s hs']) (by positivity)
  have h2 := ha (Set.left_mem_Icc.2 hX) (Set.right_mem_Icc.2 hX) hX
  have X0 : 0 < X := hT.trans_le hX
  have h3 : v X / X ^ 2 ≤ K * (1 / X ^ 2 + 2 * b / X) := by
    calc _ ≤ K * (1 + X * b) / X ^ 2 := div_le_div_of_nonneg_right (v1 X hX) (sq_nonneg _)
      _ = K * (1 / X ^ 2 + b / X) := by field_simp
      _ ≤ _ := by gcongr; linarith
  simp only [hΦ, hv, intervalIntegral.integral_same, zero_div, sub_zero, zero_add] at h2 h3
  linarith

theorem tail_D (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, exp (-c * D a t ^ 2) / t ^ 2 ≤ √(π / c) * (1 / T ^ 2 + 2 * √(∑ i, a i ^ 4) / T) := by
  have hD := continuous_D a
  refine int_div_sq_le (by fun_prop) (fun t => ?_) hT (sqrt_nonneg _) (sqrt_nonneg _) fun l hl => int_D a ha hc T hl
  rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [mul_nonneg hc.le (sq_nonneg (D a t))]

end Halfspace

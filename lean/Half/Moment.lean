import Half.Cube
import Half.Tail

/-! # The first moment as an integral, and its lower bound by a normal one -/

namespace Halfspace

open Real Finset MeasureTheory Filter Topology

variable {n : ℕ}

theorem Ex_one_sub_cos (a : Fin n → ℝ) (s t : ℝ) :
    Ex (fun x => 1 - cos (t * (lin a x + s))) = 1 - cos (t * s) * ∏ i, cos (t * a i) := by
  have h2 := Ex_cos (t • a) (t * s)
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ∀ x, cos (t * (lin a x + s)) = cos (lin (t • a) x + t * s) := fun x => by rw [lin_smul, mul_add]
  rw [Ex_sub, Ex_const, ← h2, Ex_congr h3]

theorem moment_eq (a : Fin n → ℝ) (s : ℝ) :
    Ex (fun x => |lin a x + s|) = (2 / π) * ∫ t in Set.Ioi 0, (1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 := by
  have h : ∀ x, |lin a x + s| = (2 / π) * ∫ t in Set.Ioi 0, (1 - cos (t * (lin a x + s))) / t ^ 2 := fun x => abs_eq_int _
  rw [Ex_congr h, Ex_mul_left]; congr 1
  unfold Ex
  rw [← integral_finsetSum _ fun x _ => one_sub_cos_integrable _, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← Ex_one_sub_cos, Ex, ← sum_div]; ring

theorem moment_integrable (a : Fin n → ℝ) (s : ℝ) :
    IntegrableOn (fun t => (1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2) (Set.Ioi 0) := by
  have h : IntegrableOn (fun t => (∑ x : Cube n, (1 - cos (t * (lin a x + s))) / t ^ 2) / 2 ^ n) (Set.Ioi 0) :=
    (integrable_finsetSum _ fun x _ => one_sub_cos_integrable _).div_const _
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  rw [← Ex_one_sub_cos, Ex, ← sum_div]; ring

/-- `t ^ k` times the normal density is integrable. -/
theorem pow_gauss_integrable (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * exp (-t ^ 2 / 2)) (Set.Ioi 0) := by
  have := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num) (s := k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).integrableOn (s := Set.Ioi 0)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast]; congr 2; ring

theorem exp_ge_sq {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ exp y := by linarith [quadratic_le_exp_of_nonneg hy]

theorem sq_gauss_int : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2) = √(π / 2) := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => t * exp (-t ^ 2 / 2)) (exp (-t ^ 2 / 2) - t ^ 2 * exp (-t ^ 2 / 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => exp (-t ^ 2 / 2)) (exp (-t ^ 2 / 2) * -t) t := by
      refine (((hasDerivAt_pow 2 t).neg).div_const 2).exp.congr_deriv ?_
      simp; ring
    exact ((hasDerivAt_id t).mul h1).congr_deriv (by simp only [id]; ring)
  have hl : Tendsto (fun t : ℝ => t * exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t => 2 * t⁻¹) ?_ ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
    · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h1 := add_one_le_exp (t ^ 2 / 2)
      rw [neg_div, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) ht]
      nlinarith
  have hg := gauss_integrable.integrableOn (s := Set.Ioi 0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) hd (hg.sub (pow_gauss_integrable 2)) hl
  rw [integral_sub hg (pow_gauss_integrable 2), gauss_int_Ioi] at h
  linarith

theorem prod_cos_le (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {t : ℝ} (h : ∀ i, |t * a i| ≤ 1) :
    ∏ i, cos (t * a i) ≤ exp (-t ^ 2 / 2) * exp (-(t ^ 4 * ∑ i, a i ^ 4) / 12) := by
  have h1 : ∀ i, |t * a i| < π / 2 := fun i => (h i).trans_lt (by linarith [pi_gt_three])
  have e : exp (-t ^ 2 / 2) * exp (-(t ^ 4 * ∑ i, a i ^ 4) / 12) = ∏ i, exp (-(t * a i) ^ 2 / 2 - (t * a i) ^ 4 / 12) := by
    rw [← exp_add, ← exp_sum]; congr 1
    rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_neg_distrib]
    simp only [mul_pow, ← mul_sum, ha]; ring
  rw [e]
  exact prod_le_prod₀ (fun i _ => cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.1 (h1 i)).1], (abs_lt.1 (h1 i)).2.le⟩)
    fun i _ => cos_le_quartic (h1 i)

theorem low_moment (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, |a i| ≤ δ) :
    k0 * (1 + (∑ i, a i ^ 4) / 12) - (2 / π) * ((∑ i, a i ^ 4) ^ 2 / 288 * (∫ t in Set.Ioi 0, t ^ 6 * exp (-t ^ 2 / 2))
      + (∑ i, a i ^ 4) * δ + ∫ t in Set.Ioi (1 / δ), exp (-(D a t) ^ 2 / 2) / t ^ 2) ≤ Ex fun x => |lin a x| := by
  set β := ∑ i, a i ^ 4 with hβ
  have β0 : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have T0 : 0 < 1 / δ := by positivity
  set A6 := ∫ t in Set.Ioi 0, t ^ 6 * exp (-t ^ 2 / 2)
  have hD := continuous_D a
  have i1 : IntegrableOn (fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi (1 / δ)) := by
    refine Integrable.mono' (inv_sq_integrable T0) ((by fun_prop : Continuous fun t => exp (-(D a t) ^ 2 / 2)).measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (exp_le_one_iff.2 (by nlinarith [sq_nonneg (D a t)])) (sq_nonneg _)
  have i2 : IntegrableOn (fun t => β * (1 / t ^ 2) + exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi (1 / δ)) :=
    ((inv_sq_integrable T0).const_mul β).add i1
  have i3 : IntegrableOn (Set.indicator (Set.Ioi (1 / δ)) fun t => β * (1 / t ^ 2) + exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi 0) :=
    (i2.integrable_indicator measurableSet_Ioi).integrableOn
  have i4 : IntegrableOn (fun t => β / 12 * (t ^ 2 * exp (-t ^ 2 / 2)) - β ^ 2 / 288 * (t ^ 6 * exp (-t ^ 2 / 2))) (Set.Ioi 0) :=
    ((pow_gauss_integrable 2).const_mul _).sub ((pow_gauss_integrable 6).const_mul _)
  have key := setIntegral_mono_on (i4.sub i3) ((moment_integrable a 0).sub one_sub_gauss_integrable) measurableSet_Ioi fun t ht => (by
    have ht : 0 < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    have G0 := exp_pos (-t ^ 2 / 2)
    simp only [Pi.sub_apply, mul_zero, cos_zero, one_mul]
    rw [div_sub_div_same, show 1 - ∏ i, cos (t * a i) - (1 - exp (-t ^ 2 / 2)) = exp (-t ^ 2 / 2) - ∏ i, cos (t * a i) by ring, le_div_iff₀ t2]
    by_cases h : 1 / δ < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h)]
      have h1 := (le_abs_self _).trans (abs_prod_cos_le a t)
      have h2 : t ^ 4 * exp (-t ^ 2 / 2) ≤ 12 := by
        have := exp_ge_sq (show 0 ≤ t ^ 2 / 2 by positivity)
        rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        nlinarith
      have e : (β / 12 * (t ^ 2 * exp (-t ^ 2 / 2)) - β ^ 2 / 288 * (t ^ 6 * exp (-t ^ 2 / 2)) - (β * (1 / t ^ 2) + exp (-(D a t) ^ 2 / 2) / t ^ 2)) * t ^ 2
          = β / 12 * (t ^ 4 * exp (-t ^ 2 / 2)) - β ^ 2 / 288 * (t ^ 8 * exp (-t ^ 2 / 2)) - β - exp (-(D a t) ^ 2 / 2) := by
        field_simp; ring
      rw [e]
      have h3 : β / 12 * (t ^ 4 * exp (-t ^ 2 / 2)) ≤ β / 12 * 12 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 0 ≤ β ^ 2 / 288 * (t ^ 8 * exp (-t ^ 2 / 2)) := by positivity
      linarith
    · rw [Set.indicator_of_notMem (by simpa using h), sub_zero]
      push Not at h
      have h1 := prod_cos_le a ha (t := t) fun i => by
        rw [abs_mul, abs_of_pos ht]
        calc _ ≤ 1 / δ * δ := mul_le_mul h (hd i) (abs_nonneg _) (by positivity)
          _ = 1 := by field_simp
      have h2 : exp (-(t ^ 4 * β) / 12) ≤ 1 - t ^ 4 * β / 12 + (t ^ 4 * β / 12) ^ 2 / 2 := by
        have h0 : 0 ≤ t ^ 4 * β / 12 := by positivity
        have := quadratic_le_exp_of_nonneg h0
        rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith [sq_nonneg (t ^ 4 * β / 12 - 1)])]
        refine le_trans ?_ this
        rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (t ^ 4 * β / 12 - 1)])]
        nlinarith [sq_nonneg ((t ^ 4 * β / 12) ^ 2)]
      have h3 := mul_le_mul_of_nonneg_left h2 G0.le
      rw [← hβ] at h1
      nlinarith)
  simp only [Pi.sub_apply] at key
  rw [integral_sub i4 i3, integral_sub ((pow_gauss_integrable 2).const_mul _) ((pow_gauss_integrable 6).const_mul _), integral_const_mul, integral_const_mul,
    sq_gauss_int, integral_sub (moment_integrable a 0) one_sub_gauss_integrable, setIntegral_indicator measurableSet_Ioi,
    show Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 / δ) = Set.Ioi (1 / δ) from Set.inter_eq_right.2 fun t ht => T0.trans ht,
    integral_add ((inv_sq_integrable T0).const_mul β) i1, integral_const_mul, inv_sq_int T0, one_div_one_div] at key
  have h1 := moment_eq a 0
  simp only [add_zero] at h1
  have hk : (2 / π) * √(π / 2) = k0 := by rw [k0_eq_int, one_sub_gauss_int]
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 / π by positivity)
  rw [mul_sub, mul_sub (2 / π) _ (∫ t in Set.Ioi 0, (1 - exp (-t ^ 2 / 2)) / t ^ 2), ← k0_eq_int] at h2
  have e : 2 / π * (β / 12 * √(π / 2) - β ^ 2 / 288 * A6) = k0 * (β / 12) - 2 / π * (β ^ 2 / 288 * A6) := by rw [← hk]; ring
  rw [e] at h2
  linarith

end Halfspace

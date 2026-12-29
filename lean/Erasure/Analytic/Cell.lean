import Half.Moment

/-!
# The far part of the cosine integral (proof of (4.1), the cells)

For `w > 0` the function `exp (-dpi (t w) ^ 2 / (2 w ^ 2)) / t ^ 2` has integral at most `(40/9) √(2π) w ^ 2 / π ^ 2` beyond the first cell.
-/
namespace Halfspace.Analytic
open Real MeasureTheory Set Filter Topology
noncomputable section

/-- The bound for `|cos (t w)| ^ (1 / w ^ 2)`. -/
def bump (w t : ℝ) : ℝ := exp (-dpi (t * w) ^ 2 / (2 * w ^ 2))

lemma bump_nonneg (w t : ℝ) : 0 ≤ bump w t := (exp_pos _).le

lemma bump_le_one (w t : ℝ) : bump w t ≤ 1 := by
  unfold bump
  rw [exp_le_one_iff, neg_div]
  exact neg_nonpos.2 (by positivity)

lemma bump_meas (w : ℝ) : Measurable (bump w) := by
  have h1 : Measurable fun t : ℝ => ((round (t * w / π) : ℤ) : ℝ) := by
    simp only [round_eq]
    exact measurable_from_top.comp (Int.measurable_floor.comp (by fun_prop))
  unfold bump dpi; fun_prop

lemma dpi_cell {y : ℝ} (j : ℤ) (h1 : -(π / 2) < y - j * π) (h2 : y - j * π < π / 2) :
    dpi y = |y - j * π| := by
  have hr : round (y / π) = j := by
    rw [round_eq, Int.floor_eq_iff]
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ pi_pos]; linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ pi_pos]; linarith
  rw [dpi, hr, mul_comm π]

lemma bump_cell {w t : ℝ} (hw : 0 < w) (j : ℤ) (h : |t - j * π / w| < π / (2 * w)) :
    bump w t = exp (-(t - j * π / w) ^ 2 / 2) := by
  rw [abs_lt] at h
  have e : t * w - j * π = (t - j * π / w) * w := by field_simp
  have e2 : π / (2 * w) * w = π / 2 := by field_simp
  have h1 := mul_lt_mul_of_pos_right h.1 hw
  have h2 := mul_lt_mul_of_pos_right h.2 hw
  rw [neg_mul, e2] at h1
  rw [e2] at h2
  rw [bump, dpi_cell j (by rw [e]; exact h1) (by rw [e]; exact h2), sq_abs, e]
  congr 1; field_simp

lemma chord {y : ℝ} (h : |y| ≤ 1 / 2) : 1 / (1 + y) ^ 2 ≤ 20 / 9 - 32 / 9 * y := by
  rw [abs_le] at h
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * y ^ 2 by nlinarith) (show 0 ≤ 11 + 8 * y by linarith)]

lemma gauss_all : ∫ x : ℝ, exp (-x ^ 2 / 2) = 2 * √(π / 2) := by
  have h := integral_comp_abs (f := fun x : ℝ => exp (-x ^ 2 / 2))
  simp only [sq_abs, gauss_int_Ioi] at h
  exact h

lemma bump_sq_int (w : ℝ) {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t => bump w t / t ^ 2) (Ioi c) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc
  refine Integrable.mono' h ((bump_meas w).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht : 0 < t := hc.trans ht
  rw [norm_eq_abs, abs_of_nonneg (div_nonneg (bump_nonneg _ _) (by positivity)), rpow_neg ht.le,
    rpow_two, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (bump_le_one _ _)

lemma cell_int {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in ((j - 1 / 2) * π / w)..((j + 1 / 2) * π / w), bump w t / t ^ 2 ≤
      40 / 9 * √(π / 2) * w ^ 2 / π ^ 2 * (1 / (j : ℝ) ^ 2) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set T := j * π / w with hT
  set h := π / (2 * w) with hh
  have hp := pi_pos
  have hh0 : 0 < h := by positivity
  have hT0 : 0 < T := by positivity
  have hle : 2 * h ≤ T := by
    rw [hT, hh, ← sub_nonneg, show j * π / w - 2 * (π / (2 * w)) = (j - 1) * π / w by field_simp]
    exact div_nonneg (mul_nonneg (by linarith) hp.le) hw.le
  have hs := intervalIntegral.integral_comp_add_left (a := -h) (b := h) (fun t => bump w t / t ^ 2) T
  rw [show ((j : ℝ) - 1 / 2) * π / w = T + -h by rw [hT, hh]; field_simp; ring,
    show ((j : ℝ) + 1 / 2) * π / w = T + h by rw [hT, hh]; field_simp, ← hs]
  let g := fun x : ℝ => 20 / 9 / T ^ 2 * exp (-x ^ 2 / 2) - 32 / 9 / T ^ 3 * (x * exp (-x ^ 2 / 2))
  have hg : Continuous g := by fun_prop
  have hi : IntervalIntegrable (fun x => bump w (T + x) / (T + x) ^ 2) volume (-h) h := by
    have h1 : IntervalIntegrable (fun t => bump w t / t ^ 2) volume (T + -h) (T + h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (bump_sq_int w (show 0 < T + -h by linarith)).mono_set Ioc_subset_Ioi_self
    simpa using h1.comp_add_left T
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hi (hg.intervalIntegrable _ _)
    (fun x hx => ?_)).trans ?_
  · have hx' : |x| < h := abs_lt.2 ⟨hx.1, hx.2⟩
    have e : bump w (T + x) = exp (-x ^ 2 / 2) := by
      have := bump_cell (t := T + x) hw (j : ℤ) (by
        push_cast; rw [show T + x - j * π / w = x by rw [hT]; ring]; exact hx')
      rw [this]; push_cast; rw [show T + x - j * π / w = x by rw [hT]; ring]
    have hc := chord (y := x / T) (by rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; linarith)
    have e1 : 1 / (T + x) ^ 2 = 1 / T ^ 2 * (1 / (1 + x / T) ^ 2) := by
      have : T + x ≠ 0 := by have := (abs_lt.1 hx').1; intro h0; linarith
      have : 1 + x / T ≠ 0 := by rw [show 1 + x / T = (T + x) / T by field_simp]; positivity
      rw [show T + x = T * (1 + x / T) by field_simp]; field_simp
    rw [e, div_eq_mul_one_div, e1]
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ exp (-x ^ 2 / 2) * (1 / T ^ 2) by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
    simp only [g]; field_simp
  · have ho : ∫ x in (-h)..h, x * exp (-x ^ 2 / 2) = 0 := by
      have h1 := intervalIntegral.integral_comp_neg (a := -h) (b := h) (fun x : ℝ => x * exp (-x ^ 2 / 2))
      simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at h1
      linarith
    have hle2 : ∫ x in (-h)..h, exp (-x ^ 2 / 2) ≤ 2 * √(π / 2) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← gauss_all]
      exact setIntegral_le_integral gauss_integrable (Eventually.of_forall fun _ => (exp_pos _).le)
    simp only [g]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ho, mul_zero, sub_zero]
    refine (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq ?_
    rw [hT]; field_simp; ring

lemma sum_inv_sq (N : ℕ) : ∑ j ∈ Finset.range (N + 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (N + 1 : ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : 1 / ((N + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N + 1 : ℝ) - 1 / (N + 1 + 1 : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    push_cast at h ih ⊢
    linarith

/-- The integral over all cells but the first. -/
theorem bump_far {w : ℝ} (hw : 0 < w) : ∫ t in Ioi (π / (2 * w)), bump w t / t ^ 2 ≤
    80 / 9 * √(π / 2) * w ^ 2 / π ^ 2 := by
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1 / 2) * π / w
  have hp := pi_pos
  have ha0 : a 0 = π / (2 * w) := by simp only [a]; field_simp; norm_num
  have hpos (j : ℕ) : 0 < a j := by simp only [a]; positivity
  have hmono : Monotone a := fun i j h => by
    simp only [a]
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have hint (j : ℕ) : IntervalIntegrable (fun t => bump w t / t ^ 2) volume (a j) (a (j + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono (Nat.le_succ j))]
    exact (bump_sq_int w (hpos j)).mono_set Ioc_subset_Ioi_self
  have hlim : Tendsto (fun N : ℕ => a (N + 1)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * (π / w)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity)
    refine tendsto_atTop_mono (fun N => ?_) h1
    simp only [a]
    rw [← mul_div_assoc]; gcongr; linarith
  rw [← ha0]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi (a 0) (bump_sq_int w (hpos 0)) hlim)
    (Eventually.of_forall fun N => ?_)
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hint j]
  have h1 : ∑ j ∈ Finset.range (N + 1), ∫ t in (a j)..(a (j + 1)), bump w t / t ^ 2 ≤
      ∑ j ∈ Finset.range (N + 1), 40 / 9 * √(π / 2) * w ^ 2 / π ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      have h := cell_int hw (j := j + 1) (by omega)
      simp only [a]
      convert h using 2
      push_cast; ring
  rw [← Finset.mul_sum] at h1
  refine h1.trans ?_
  have h2 := sum_inv_sq N
  have h3 : (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (h2.trans (show _ ≤ (2 : ℝ) by linarith)) (by positivity)).trans_eq ?_
  ring

end
end Halfspace.Analytic

import Wide.Signed.Taylor
import Wide.Signed.HI
import Half.Fourier1d

/-! # The sine integral against a decreasing weight (Section 6) -/
namespace Halfspace.Erasure.Wide
open Real Finset MeasureTheory OP
noncomputable section

/-! ## The sine integral from below -/

theorem sinc_pos_eq {z : ℝ} (hz : 0 < z) : sinc z = sin z / z := sinc_of_ne_zero hz.ne'

theorem si_int (a b : ℝ) : IntervalIntegrable sinc volume a b := continuous_sinc.intervalIntegrable a b

theorem si_poly {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 18 ≤ ∫ z in (0 : ℝ)..x, sinc z ∧ x - x ^ 3 / 18 + x ^ 5 / 600 - x ^ 7 / 35280 ≤ ∫ z in (0 : ℝ)..x, sinc z := by
  have p1 : ∀ x : ℝ, ∫ z in (0 : ℝ)..x, (1 - z ^ 2 / 6) = x - x ^ 3 / 18 := fun x => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => z - z ^ 3 / 18) (fun z _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
    · refine ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 18)).congr_deriv ?_; push_cast; ring
  have p2 : ∀ x : ℝ, ∫ z in (0 : ℝ)..x, (1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040) = x - x ^ 3 / 18 + x ^ 5 / 600 - x ^ 7 / 35280 := fun x => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => z - z ^ 3 / 18 + z ^ 5 / 600 - z ^ 7 / 35280) (fun z _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
    · refine ((((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 18)).add ((hasDerivAt_pow 5 z).div_const 600)).sub ((hasDerivAt_pow 7 z).div_const 35280)).congr_deriv ?_
      push_cast; ring
  constructor
  · rw [← p1]
    refine intervalIntegral.integral_mono_on hx (Continuous.intervalIntegrable (by fun_prop) _ _) (si_int _ _) fun z hz => ?_
    rcases hz.1.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [sinc_pos_eq h, le_div_iff₀ h]; linarith [sin_gt_sub_cube h]
  · rw [← p2]
    refine intervalIntegral.integral_mono_on hx (Continuous.intervalIntegrable (by fun_prop) _ _) (si_int _ _) fun z hz => ?_
    rcases hz.1.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [sinc_pos_eq h, le_div_iff₀ h]; linarith [sin_low7 h.le]

/-- `Si x ≥ .9 min (x, 1.25)`. -/
theorem si_low {x : ℝ} (hx : 0 ≤ x) : 0.9 * min x 1.25 ≤ ∫ z in (0 : ℝ)..x, sinc z := by
  have h125 : 1.125 ≤ ∫ z in (0 : ℝ)..1.25, sinc z := by have := (si_poly (x := 1.25) (by norm_num)).1; norm_num at this ⊢; linarith
  have hpi := pi_gt_d2; have hpi' := pi_lt_d2
  rcases le_total x 1.25 with h | h
  · rw [min_eq_left h]
    refine le_trans ?_ (si_poly hx).1
    nlinarith [mul_nonneg hx (by nlinarith : 0 ≤ 1.8 - x ^ 2)]
  · rw [min_eq_right h]
    have e : (0.9 : ℝ) * 1.25 = 1.125 := by norm_num
    rw [e]
    rcases le_total x π with h' | h'
    · rw [← intervalIntegral.integral_add_adjacent_intervals (si_int 0 1.25) (si_int 1.25 x)]
      have : 0 ≤ ∫ z in (1.25 : ℝ)..x, sinc z := intervalIntegral.integral_nonneg h fun z hz => by
        have hz0 : 0 < z := by linarith [hz.1]
        rw [sinc_pos_eq hz0]; exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hz0.le (hz.2.trans h')) hz0.le
      linarith
    · -- beyond `π`: the rest is at least `-2 / π`
      have s1 : 1.8 ≤ ∫ z in (0 : ℝ)..π, sinc z := by
        have h0 : (3.14 : ℝ) ≤ π := hpi.le
        rw [← intervalIntegral.integral_add_adjacent_intervals (si_int 0 3.14) (si_int 3.14 π)]
        have h1 := (si_poly (x := 3.14) (by norm_num)).2
        have : 0 ≤ ∫ z in (3.14 : ℝ)..π, sinc z := intervalIntegral.integral_nonneg h0 fun z hz => by
          have hz0 : 0 < z := by linarith [hz.1]
          rw [sinc_pos_eq hz0]; exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hz0.le hz.2) hz0.le
        norm_num at h1 ⊢; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (si_int 0 π) (si_int π x)]
      have pos : ∀ z ∈ Set.uIcc π x, 0 < z := fun z hz => by rw [Set.uIcc_of_le h'] at hz; linarith [hz.1, pi_pos]
      have hd : ∀ z ∈ Set.uIcc π x, HasDerivAt (fun z => -(cos z / z) + 1 / z) (sinc z - (1 - cos z) / z ^ 2) z := fun z hz => by
        have h0 := (pos z hz).ne'
        have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / z ^ 2)) z := by simpa using hasDerivAt_inv h0
        refine (((hasDerivAt_cos z).div (hasDerivAt_id z) h0).neg.add h2).congr_deriv ?_
        rw [sinc_of_ne_zero h0]; simp only [id]; field_simp; ring
      have nz : ∀ z ∈ Set.uIcc π x, z ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (pos z hz).ne'
      have cn : ContinuousOn (fun z : ℝ => (1 - cos z) / z ^ 2) (Set.uIcc π x) := (continuous_const.sub continuous_cos).continuousOn.div (continuous_pow 2).continuousOn nz
      have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_sinc.continuousOn.sub cn).intervalIntegrable)
      rw [intervalIntegral.integral_sub (si_int _ _) cn.intervalIntegrable] at h3
      have h4 : 0 ≤ ∫ z in π..x, (1 - cos z) / z ^ 2 := intervalIntegral.integral_nonneg h' fun z _ => div_nonneg (by linarith [cos_le_one z]) (sq_nonneg z)
      have hx0 : 0 < x := by linarith
      have h5 : 0 ≤ -(cos x / x) + 1 / x := by rw [← neg_div, ← add_div]; exact div_nonneg (by linarith [cos_le_one x]) hx0.le
      have h6 : -(cos π / π) + 1 / π ≤ 0.64 := by
        rw [cos_pi, ← neg_div, neg_neg, ← add_div, div_le_iff₀ pi_pos]; linarith
      linarith

/-! ## Decreasing weights -/

/-- The second mean value inequality in the form used here. -/
theorem weight_step {w w' h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t) (hwc : Continuous w') (hneg : ∀ t ∈ Set.Icc a b, w' t ≤ 0)
    (hh : Continuous h) (hK : ∀ t ∈ Set.Icc a b, 0 ≤ c + ∫ s in a..t, h s) : w b * (c + ∫ s in a..b, h s) ≤ w a * c + ∫ t in a..b, w t * h t := by
  have hd : ∀ t, HasDerivAt (fun t => c + ∫ s in a..t, h s) (h t) t := fun t => (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _) hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add c
  have hK' : Continuous fun t => c + ∫ s in a..t, h s := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := w) (v := fun t => c + ∫ s in a..t, h s) (u' := w') (v' := h) (a := a) (b := b)
    (fun t ht => hw t (by rwa [Set.uIcc_of_le hab] at ht)) (fun t _ => hd t) (hwc.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
  have h1 : ∫ t in a..b, w' t * (c + ∫ s in a..t, h s) ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => -(w' t * (c + ∫ s in a..t, h s))) hab fun t ht => by
      have := mul_nonneg (by linarith [hneg t ht] : 0 ≤ -w' t) (hK t ht); linarith
    rw [intervalIntegral.integral_neg] at this; linarith
  simp only [intervalIntegral.integral_same, add_zero] at hp
  rw [hp]; linarith

/-- The integral of a decreasing weight against `sin (t x) / t`. -/
theorem weight_sine {w w' : ℝ → ℝ} {t0 x m : ℝ} (ht : 2.5 ≤ t0) (hw : ∀ t ∈ Set.Icc 0 t0, HasDerivAt w (w' t) t) (hwc : Continuous w') (hneg : ∀ t ∈ Set.Icc 0 t0, w' t ≤ 0)
    (hw0 : ∀ t ∈ Set.Icc 0 t0, 0 ≤ w t) (hm : 0 ≤ m) (hm1 : m ≤ x) (hm2 : m ≤ 1 / 2) :
    0.9 * m * ∫ t in (0 : ℝ)..2.5, w t ≤ ∫ t in (0 : ℝ)..t0, w t * (x * sinc (t * x)) := by
  have hx : 0 ≤ x := hm.trans hm1
  have cS : Continuous fun t => x * sinc (t * x) := by have := continuous_sinc; fun_prop
  have S : ∀ t, 0 ≤ t → 0.9 * (m * min t 2.5) ≤ ∫ s in (0 : ℝ)..t, x * sinc (s * x) := fun t h0 => by
    have h1 : ∫ s in (0 : ℝ)..t, x * sinc (s * x) = ∫ z in (0 : ℝ)..t * x, sinc z := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right, zero_mul]
    rw [h1]
    refine le_trans ?_ (si_low (mul_nonneg h0 hx))
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
    · calc m * min t 2.5 ≤ x * t := mul_le_mul hm1 (min_le_left _ _) (le_min h0 (by norm_num)) hx
        _ = t * x := mul_comm _ _
    · calc m * min t 2.5 ≤ 1 / 2 * 2.5 := mul_le_mul hm2 (min_le_right _ _) (le_min h0 (by norm_num)) (by norm_num)
        _ = 1.25 := by norm_num
  have ci : ∀ a b, IntervalIntegrable (fun t => x * sinc (t * x)) volume a b := fun a b => cS.intervalIntegrable a b
  have e1 : ∀ t, ∫ s in (0 : ℝ)..t, (x * sinc (s * x) - 0.9 * m) = (∫ s in (0 : ℝ)..t, x * sinc (s * x)) - 0.9 * m * t := fun t => by
    rw [intervalIntegral.integral_sub (ci _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]; ring
  have s1 := weight_step (w := w) (w' := w') (h := fun t => x * sinc (t * x) - 0.9 * m) (a := 0) (b := 2.5) (c := 0) (by norm_num)
    (fun t h => hw t ⟨h.1, h.2.trans ht⟩) hwc (fun t h => hneg t ⟨h.1, h.2.trans ht⟩) (by fun_prop) fun t h => by
      have := S t h.1; rw [min_eq_left h.2] at this; rw [e1]; linarith
  have s2 := weight_step (w := w) (w' := w') (h := fun t => x * sinc (t * x)) (a := 2.5) (b := t0) (c := (∫ s in (0 : ℝ)..2.5, x * sinc (s * x)) - 0.9 * m * 2.5) ht
    (fun t h => hw t ⟨le_trans (by norm_num) h.1, h.2⟩) hwc (fun t h => hneg t ⟨le_trans (by norm_num) h.1, h.2⟩) cS fun t h => by
      have h1 := S t (le_trans (by norm_num) h.1)
      rw [min_eq_right h.1, ← intervalIntegral.integral_add_adjacent_intervals (ci 0 2.5) (ci 2.5 t)] at h1
      linarith
  have h3 : 0 ≤ w t0 * ((∫ s in (0 : ℝ)..2.5, x * sinc (s * x)) - 0.9 * m * 2.5 + ∫ s in (2.5 : ℝ)..t0, x * sinc (s * x)) := by
    refine mul_nonneg (hw0 t0 ⟨by linarith, le_rfl⟩) ?_
    have h1 := S t0 (by linarith)
    rw [min_eq_right ht, ← intervalIntegral.integral_add_adjacent_intervals (ci 0 2.5) (ci 2.5 t0)] at h1
    linarith
  have wc : ContinuousOn w (Set.Icc 0 t0) := fun t h => (hw t h).continuousAt.continuousWithinAt
  have wi1 : IntervalIntegrable w volume 0 2.5 := (wc.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right ht)).intervalIntegrable
  have wi2 : IntervalIntegrable w volume 2.5 t0 := (wc.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  have wm1 := wi1.mul_continuousOn cS.continuousOn
  have wm2 := wi2.mul_continuousOn cS.continuousOn
  have e2 : ∫ t in (0 : ℝ)..2.5, w t * (x * sinc (t * x) - 0.9 * m) = (∫ t in (0 : ℝ)..2.5, w t * (x * sinc (t * x))) - 0.9 * m * ∫ t in (0 : ℝ)..2.5, w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub wm1 (wi1.const_mul _)]
    congr 1; funext t; ring
  rw [e1, e2, zero_add, mul_zero, zero_add] at s1
  rw [← intervalIntegral.integral_add_adjacent_intervals wm1 wm2]
  linarith

end
end Halfspace.Erasure.Wide

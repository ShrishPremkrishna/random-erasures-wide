import Wide.StarInt
import Wide.StarFour

/-! # `I(b)` for `b ≤ 1/11`: the second half of the band reflected, a Gaussian piece and two constant ones -/
namespace Halfspace.Erasure.Wide
open Real Noise OP MeasureTheory
noncomputable section

theorem edge_le {c b r : ℝ} (hc : 1 / 22 ≤ c) (hb : 0 < b) (hb1 : b ≤ 1 / 11) (hr : 0 ≤ r) (h : 11 * exp (-(22 * c)) ≤ r ^ 2) : 1 / √b * exp (-(c / b)) ≤ r := by
  refine le_of_sq_le_sq ?_ hr
  refine le_trans ?_ h
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / b := ⟨_, rfl⟩
  have z1 : 11 ≤ z := by rw [hz, le_div_iff₀ hb]; linarith
  rw [mul_pow, one_div_pow, sq_sqrt hb.le, ← exp_natCast_mul, ← hz, show c / b = c * z by rw [hz]; ring]
  have h1 : z ≤ 11 * exp (2 * c * (z - 11)) := by
    have h2 := add_one_le_exp (2 * c * (z - 11))
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 z1)]
  calc _ ≤ 11 * exp (2 * c * (z - 11)) * exp ((2 : ℕ) * -(c * z)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring

theorem fold_le {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : kk x + kk (π - x) ≤ 1 + 1.05 * x ∧ kk x + kk (π - x) ≤ 1.602 := by
  have a := kk_up h0 h1.le
  have b := kk_up' h0 h1.le
  have x1 : x ≤ 1.571 := by linarith [half_le h1.le]
  have h2 : 0 ≤ x ^ 2 * (1.571 - x) := mul_nonneg (sq_nonneg x) (by linarith)
  constructor
  · norm_num at h2 b ⊢; nlinarith only [a, b, h2, sq_nonneg x]
  · norm_num at b x1 ⊢; nlinarith only [a, b, mul_nonneg (sub_nonneg.2 x1) (sq_nonneg (x - 142 / 100)), sq_nonneg (x - 142 / 100), h0, x1]

theorem II_small {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 11) : II b ≤ 4.79 := by
  have hp := pi_pos
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hq := sqrt_pos.2 hb
  set w : ℝ → ℝ := fun x => exp (-((1 - cos (2 * x)) / b / 5)) with hw
  have wc : Continuous w := by fun_prop
  have w0 : ∀ x, 0 < w x := fun x => exp_pos _
  have j0 : IntervalIntegrable (fun x => kk x * w x) volume 0 π := (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).2 (kk_int wc)
  have sub : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ π → IntervalIntegrable (fun x => kk x * w x) volume s t := fun {s t} h1 h2 h3 =>
    j0.mono_set (by rw [Set.uIcc_of_le hp.le, Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3)
  have wr : ∀ x, w (π - x) = w x := fun x => by simp only [hw]; rw [show 2 * (π - x) = 2 * π - 2 * x by ring, cos_two_pi_sub]
  have j3 : IntervalIntegrable (fun x => kk (π - x) * w x) volume 0 (π / 2) := by
    have := ((sub (s := π / 2) (t := π) (by linarith) (by linarith) le_rfl).comp_sub_left π).symm; simpa [sub_half, wr] using this
  have fold : ∫ x in Set.Ioo (0 : ℝ) π, kk x * w x = ∫ x in (0 : ℝ)..(π / 2), (kk x + kk (π - x)) * w x := by
    rw [ioo_pi, ← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by linarith) (by linarith : π / 2 ≤ π)) (sub (by linarith) (by linarith) le_rfl)]
    have r : ∫ x in (π / 2)..π, kk x * w x = ∫ x in (0 : ℝ)..(π / 2), kk (π - x) * w x := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) (fun x => kk x * w x) π
      simp only [wr, sub_half, sub_zero] at this; exact this.symm
    rw [r, ← intervalIntegral.integral_add (sub le_rfl (by linarith) (by linarith)) j3]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have jF : IntervalIntegrable (fun x => (kk x + kk (π - x)) * w x) volume 0 (π / 2) := ((sub le_rfl (by linarith) (by linarith : π / 2 ≤ π)).add j3).congr fun x _ => by ring
  have sF : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ π / 2 → IntervalIntegrable (fun x => (kk x + kk (π - x)) * w x) volume s t := fun {s t} h1 h2 h3 =>
    jF.mono_set (by rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ π / 2), Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3)
  -- the Gaussian piece
  have c0 : 0 < 0.325 / b := by positivity
  have P1 : ∫ x in (0 : ℝ)..0.75, (kk x + kk (π - x)) * w x ≤ TI 0 (0.325 / b) 0 + 1.05 * TI 1 (0.325 / b) 0 := by
    have hi : IntegrableOn (fun x : ℝ => x ^ 0 * exp (-(0.325 / b * x ^ 2)) + 1.05 * (x ^ 1 * exp (-(0.325 / b * x ^ 2)))) (Set.Ioi 0) := (TI_integrable 0 c0).add ((TI_integrable 1 c0).const_mul _)
    have e : TI 0 (0.325 / b) 0 + 1.05 * TI 1 (0.325 / b) 0 = ∫ x in Set.Ioi (0 : ℝ), (x ^ 0 * exp (-(0.325 / b * x ^ 2)) + 1.05 * (x ^ 1 * exp (-(0.325 / b * x ^ 2)))) := by
      rw [integral_add (TI_integrable 0 c0) ((TI_integrable 1 c0).const_mul _), integral_const_mul, TI, TI]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (sF le_rfl (by norm_num) (by norm_num at p1 ⊢; linarith))
      (g := fun x : ℝ => x ^ 0 * exp (-(0.325 / b * x ^ 2)) + 1.05 * (x ^ 1 * exp (-(0.325 / b * x ^ 2)))) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_).trans ?_
    · have h1 := (fold_le hx.1 (by have := hx.2; norm_num at this p1 ⊢; linarith)).1
      have h2 : w x ≤ exp (-(0.325 / b * x ^ 2)) := by
        simp only [hw]; gcongr
        have h3 := cos_upper4 (2 * x)
        have h4 : x ^ 2 ≤ 0.75 ^ 2 := by have := hx.1; have := hx.2; gcongr
        have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
        rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ hb (by positivity)]
        have h6 : 1.625 * x ^ 2 ≤ 1 - cos (2 * x) := by norm_num at h5 ⊢; nlinarith only [h3, h5]
        have := mul_le_mul_of_nonneg_right h6 hb.le
        norm_num at this ⊢; linarith
      have hx0 := hx.1
      calc _ ≤ (1 + 1.05 * x) * exp (-(0.325 / b * x ^ 2)) := mul_le_mul h1 h2 (w0 x).le (by positivity)
        _ = _ := by ring
    · rw [e, intervalIntegral.integral_of_le (by norm_num)]
      have hn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x ^ 0 * exp (-(0.325 / b * x ^ 2)) + 1.05 * (x ^ 1 * exp (-(0.325 / b * x ^ 2))) := fun x hx => by
        have : (0 : ℝ) < x := hx
        positivity
      exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hn)) (Filter.Eventually.of_forall fun x hx => (Set.mem_Ioc.1 hx).1)
  have flat : ∀ {s t e : ℝ}, 0 ≤ s → s ≤ t → t ≤ π / 2 → (∀ x, s < x → x < t → 5 * e ≤ 1 - cos (2 * x)) → ∫ x in s..t, (kk x + kk (π - x)) * w x ≤ (t - s) * (1.602 * exp (-(e / b))) := fun {s t e} h1 h2 h3 h4 => by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo h2 (sF h1 h2 h3) (g := fun _ => 1.602 * exp (-(e / b))) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]))
    have h5 := (fold_le (h1.trans_lt hx.1) (hx.2.trans_le h3)).2
    have h6 : w x ≤ exp (-(e / b)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      rw [div_right_comm]; gcongr; linarith [h4 x hx.1 hx.2]
    exact mul_le_mul h5 h6 (w0 x).le (by norm_num)
  have P2 := flat (s := 0.75) (t := 1) (e := 0.184) (by norm_num) (by norm_num) (by norm_num at p1 ⊢; linarith) fun x h1 h2 => by
    have h3 : cos (2 * x) ≤ cos 1.5 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num at h1 ⊢; linarith)
    have h4 := cos_upper4 1.5
    have h5 := cos_up8 (x := 1.5) (by norm_num)
    norm_num at h3 h5 ⊢; linarith
  have P3 := flat (s := 1) (t := π / 2) (e := 0.28) (by norm_num) (by linarith) le_rfl fun x h1 h2 => by
    have := cos_mid (u := 2 * x) (by linarith) (by linarith)
    norm_num at this ⊢; linarith
  have E2 := edge_le (c := 0.184) (r := 0.445) (by norm_num) hb hb1 (by norm_num) (by
    have h1 : exp (-2.024 : ℝ) ≤ 0.1334 := exp_neg_le 256 (x := 2.024) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have h2 : exp (-(22 * 0.184) : ℝ) = exp (-2.024) ^ 2 := by rw [← exp_natCast_mul]; congr 1; norm_num
    have h3 : exp (-2.024 : ℝ) ^ 2 ≤ 0.1334 ^ 2 := by gcongr
    rw [h2]; norm_num at h3 ⊢; linarith)
  have E3 := edge_le (c := 0.28) (r := 0.158) (by norm_num) hb hb1 (by norm_num) (by
    have h1 : exp (-3.08 : ℝ) ≤ 0.0473 := exp_neg_le 256 (x := 3.08) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have h2 : exp (-(22 * 0.28) : ℝ) = exp (-3.08) ^ 2 := by rw [← exp_natCast_mul]; congr 1; norm_num
    have h3 : exp (-3.08 : ℝ) ^ 2 ≤ 0.0473 ^ 2 := by gcongr
    rw [h2]; norm_num at h3 ⊢; linarith)
  have T0 : 2 / √b * TI 0 (0.325 / b) 0 ≤ 3.1093 := by
    have : √(π / (0.325 / b)) = √(π / 0.325) * √b := by rw [← sqrt_mul (by positivity)]; congr 1; field_simp
    rw [TI_zero, this, show 2 / √b * (√(π / 0.325) * √b / 2) = √(π / 0.325) by field_simp, sqrt_le_left (by norm_num), div_le_iff₀ (by norm_num)]
    norm_num at p2 ⊢; linarith
  have T1 : 2 / √b * TI 1 (0.325 / b) 0 ≤ 0.9279 := by
    have q1 : √b ≤ 0.30152 := by rw [sqrt_le_left (by norm_num)]; refine hb1.trans ?_; norm_num
    have e : 2 / √b * TI 1 (0.325 / b) 0 = √b / 0.325 := by
      rw [TI_one c0]; have := sq_sqrt hb.le; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, exp_zero]
      field_simp; linarith
    rw [e, div_le_iff₀ (by norm_num)]; norm_num at q1 ⊢; linarith
  rw [II_eq hb]
  change 2 / √b * ∫ x in Set.Ioo (0 : ℝ) π, kk x * w x ≤ _
  rw [fold, ← intervalIntegral.integral_add_adjacent_intervals (sF le_rfl (by norm_num) (by norm_num at p1 ⊢; linarith) : IntervalIntegrable _ volume 0 0.75) (sF (by norm_num) (by norm_num at p1 ⊢; linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (sF (by norm_num) (by norm_num) (by linarith) : IntervalIntegrable _ volume 0.75 1) (sF (by norm_num) (by linarith) le_rfl)]
  have hs : 2 / √b = 2 * (1 / √b) := by ring
  have k0 : 0 < 1 / √b := by positivity
  have R2 : 2 / √b * ((1 - 0.75) * (1.602 * exp (-(0.184 / b)))) ≤ 0.801 * 0.445 := by
    rw [hs]; refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left E2 (by norm_num : (0 : ℝ) ≤ 0.801)); ring
  have R3 : 2 / √b * ((π / 2 - 1) * (1.602 * exp (-(0.28 / b)))) ≤ 1.829 * 0.158 := by
    rw [hs]; refine le_trans ?_ (mul_le_mul_of_nonneg_left E3 (by norm_num : (0 : ℝ) ≤ 1.829))
    have : 0 < 1 / √b * exp (-(0.28 / b)) := by positivity
    rw [show 2 * (1 / √b) * ((π / 2 - 1) * (1.602 * exp (-(0.28 / b)))) = (2 * (π / 2 - 1) * 1.602) * (1 / √b * exp (-(0.28 / b))) by ring]
    gcongr; norm_num at p2 ⊢; linarith
  have := mul_le_mul_of_nonneg_left (add_le_add P1 (add_le_add P2 P3)) (by positivity : 0 ≤ 2 / √b)
  refine this.trans ?_
  rw [mul_add, mul_add, mul_add]
  have e5 : 2 / √b * (1.05 * TI 1 (0.325 / b) 0) = 1.05 * (2 / √b * TI 1 (0.325 / b) 0) := by ring
  rw [e5]; norm_num at T0 T1 R2 R3 ⊢; linarith

theorem II_le {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) : II b ≤ 4.79 := by
  rcases le_total b (1 / 11) with h | h
  · exact II_small hb h
  · exact II_mid h h1

end
end Halfspace.Erasure.Wide

import Common.NormF.Int
import Common.NormF.Mean

/-! # Integrals over the band: a piece `c / t`, and a function of the distance to the end of the band -/
namespace Halfspace.Erasure.Wide
open Real Noise OP MeasureTheory
noncomputable section

/-- `1 / t` on `(L, U]`. -/
def lp (L U t : ℝ) : ℝ := (Set.Ioc L U).indicator (fun t => 1 / t) t

theorem lp_nn {L : ℝ} (U : ℝ) (hL : 0 ≤ L) (t : ℝ) : 0 ≤ lp L U t :=
  Set.indicator_apply_nonneg fun h => one_div_nonneg.2 (hL.trans h.1.le)

theorem lp_of {L U t : ℝ} (h1 : L < t) (h2 : t ≤ U) : lp L U t = 1 / t := Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h1, h2⟩) _

theorem HI_lp {L U : ℝ} (hL : 0 < L) (hU : L ≤ U) : HI (lp L U) (log (U / L)) := by
  have h0 : Set.Ioi (0 : ℝ) ∩ Set.Ioc L U = Set.Ioc L U := Set.inter_eq_right.2 fun t ht => hL.trans ht.1
  have hi : IntegrableOn (fun t : ℝ => 1 / t) (Set.Ioc L U) :=
    (ContinuousOn.integrableOn_Icc (by
      refine continuousOn_const.div continuousOn_id fun t ht => ?_
      exact (hL.trans_le ht.1).ne')).mono_set Set.Ioc_subset_Icc_self
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioc).2 hi).integrableOn
  · change ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc L U).indicator (fun t => 1 / t) t = _
    rw [setIntegral_indicator measurableSet_Ioc, h0, ← intervalIntegral.integral_of_le hU, integral_one_div_of_pos hL (hL.trans_le hU)]

/-- `h (T - t)` for `t < T`. -/
def rp (h : ℝ → ℝ) (T t : ℝ) : ℝ := (Set.Ioo 0 T).indicator (fun t => h (T - t)) t

theorem rp_of {h : ℝ → ℝ} {T t : ℝ} (h1 : 0 < t) (h2 : t < T) : rp h T t = h (T - t) := Set.indicator_of_mem (Set.mem_Ioo.2 ⟨h1, h2⟩) _

theorem rp_nn {h : ℝ → ℝ} (hh : ∀ s, 0 < s → 0 ≤ h s) (T t : ℝ) : 0 ≤ rp h T t := Set.indicator_apply_nonneg fun h1 => hh _ (by linarith [h1.2])

theorem HI_rp {h : ℝ → ℝ} (hc : Continuous h) (hh : ∀ s, 0 < s → 0 ≤ h s) {a : ℝ} (hi : HI h a) {T : ℝ} (hT : 0 < T) : ∃ c ≤ a, HI (rp h T) c := by
  have h0 : Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 T = Set.Ioo 0 T := Set.inter_eq_right.2 fun t ht => ht.1
  have hi' : IntegrableOn (fun t => h (T - t)) (Set.Ioo 0 T) := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  refine ⟨∫ t in Set.Ioc 0 T, h t, ?_, ((integrable_indicator_iff measurableSet_Ioo).2 hi').integrableOn, ?_⟩
  · rw [← hi.2]
    exact setIntegral_mono_set hi.1 ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => hh s hs)) (Filter.Eventually.of_forall fun t ht => ht.1)
  · change ∫ t in Set.Ioi (0 : ℝ), (Set.Ioo 0 T).indicator (fun t => h (T - t)) t = _
    rw [setIntegral_indicator measurableSet_Ioo, h0, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_left (fun t => h t) T]
    simp

/-- The constants of the ranges: moments with `c = .428, .322, .46` and `.2202`. -/
theorem TI6_mid : TI 6 0.428 0 - TI 6 0.428 3.5 ≤ 27.175 := by
  have hc : (0 : ℝ) < 0.428 := by norm_num
  have a0 : TI 0 0.428 0 ≤ 1.3547 := TI_zero_le hc (by norm_num) (by norm_num)
  have a2 := TI_step0 0 hc
  have a4 := TI_step0 2 hc
  have a6 := TI_step0 4 hc
  have b2 := TI_step 0 hc 3.5
  have b4 := TI_step 2 hc 3.5
  have b6 := TI_step 4 hc 3.5
  have b0 := TI_nonneg 0 (c := 0.428) (L := 3.5) (by norm_num)
  have hE : (0.00528 : ℝ) ≤ exp (-(0.428 * 3.5 ^ 2)) := by
    have h1 : exp (-(0.428 * 3.5 ^ 2) : ℝ) = exp (-0.243) * (exp 1 ^ 5)⁻¹ := by rw [← exp_natCast_mul, ← exp_neg, ← exp_add]; congr 1; norm_num
    have h2 : (2.7182818286 ^ 5 : ℝ)⁻¹ ≤ (exp 1 ^ 5)⁻¹ := by gcongr; exact exp_one_lt_d9.le
    have h3 : (0.7839 : ℝ) ≤ exp (-0.243) := by
      have := add_one_le_exp (-0.243 / 64 : ℝ)
      have h4 : exp (-0.243 : ℝ) = exp (-0.243 / 64) ^ 64 := by rw [← exp_natCast_mul]; congr 1; norm_num
      rw [h4]
      calc (0.7839 : ℝ) ≤ (-0.243 / 64 + 1) ^ 64 := by norm_num
        _ ≤ _ := by gcongr
    rw [h1]
    calc (0.00528 : ℝ) ≤ 0.7839 * (2.7182818286 ^ 5)⁻¹ := by norm_num
      _ ≤ _ := by gcongr
  set E := exp (-(0.428 * 3.5 ^ 2) : ℝ)
  norm_num at a0 a2 a4 a6 b2 b4 b6 b0 ⊢
  linarith

theorem TI4_tail : TI 4 0.322 3.5 ≤ 1.85 := by
  have hc : (0 : ℝ) < 0.322 := by norm_num
  have hE : exp (-(0.322 * 3.5 ^ 2)) ≤ (0.01944 : ℝ) := by
    have h1 : exp (-(0.322 * 3.5 ^ 2) : ℝ) = exp (-0.4445) * (exp 1 ^ 3 * exp (1 / 2))⁻¹ := by
      rw [← exp_natCast_mul, ← exp_add, ← exp_neg, ← exp_add]; congr 1; norm_num
    have h2 : (1.6487 : ℝ) ≤ exp (1 / 2) := by
      have := sum_le_exp_of_nonneg (x := 1 / 2) (by norm_num) 8
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
      refine le_trans ?_ this; norm_num
    have h3 : exp (-0.4445 : ℝ) ≤ 0.6422 := exp_neg_le 128 (x := 0.4445) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have h4 : (exp 1 ^ 3 * exp (1 / 2))⁻¹ ≤ (2.7182818283 ^ 3 * 1.6487 : ℝ)⁻¹ := by gcongr; exact exp_one_gt_d9.le
    rw [h1]
    calc _ ≤ (0.6422 : ℝ) * (2.7182818283 ^ 3 * 1.6487 : ℝ)⁻¹ := by gcongr
      _ ≤ _ := by norm_num
  have b0 := TI_succ 0 hc (L := 3.5) (by norm_num)
  have b1 := TI_one_le hc hE
  have b2 := TI_step 0 hc 3.5
  have b4 := TI_step 2 hc 3.5
  set E := exp (-(0.322 * 3.5 ^ 2) : ℝ)
  norm_num at b0 b1 b2 b4 hE ⊢
  linarith

end
end Halfspace.Erasure.Wide

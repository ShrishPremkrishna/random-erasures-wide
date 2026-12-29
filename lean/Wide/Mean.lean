import Wide.Cells
import Wide.Core
import Wide.Rows
import Common.Tails
import Common.NormF.Int

/-! # The absolute mean on the cube, `Mean`, for the four pairs

The comparison with the Gaussian is used up to `|t v i| = π / 2`, where `1 - cos x e^(x²/2) ≤ x⁴/12 + .035 x⁶`; then the cells of `Wide/Cells.lean`. This gives
`E|U| ≤ κ + (.3325 + .2185 s + .0003) B` for `v i ^ 2 ≤ s ≤ 1/8`, Proposition 2.1. -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Halfspace.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-- The cosine against the Gaussian, up to `π / 2`. -/
theorem cos_low' {x : ℝ} (h : |x| ≤ π / 2) : exp (-x ^ 2 / 2) * (1 - (x ^ 4 / 12 + 0.035 * x ^ 6)) ≤ cos x := by
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 h).1 (abs_le.1 h).2
  rcases le_or_gt (1 - (x ^ 4 / 12 + 0.035 * x ^ 6)) 0 with h1 | h1
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h1).trans hc
  have h2 := cos_lower6 x
  have h3 : 1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 + (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24 ≤ exp (x ^ 2 / 2) := by
    have := sum_le_exp_of_nonneg (x := x ^ 2 / 2) (by positivity) 5
    norm_num [sum_range_succ, Nat.factorial] at this; linarith
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul h3 le_rfl hc (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  obtain ⟨z, hz⟩ : ∃ z, z = x ^ 2 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  rw [show x ^ 4 = z ^ 2 by rw [hz]; ring, show x ^ 6 = z ^ 3 by rw [hz]; ring] at h1 ⊢
  rw [← hz]
  have z1 : z ≤ 2.45 := by
    by_contra hh; push Not at hh
    have a : (2.45 : ℝ) ^ 2 ≤ z ^ 2 := by gcongr
    have b : (2.45 : ℝ) ^ 3 ≤ z ^ 3 := by gcongr
    norm_num at a b h1; linarith
  have a : z ^ 2 ≤ 2.45 ^ 2 := by gcongr
  have b : z ^ 4 ≤ 2.45 ^ 4 := by gcongr
  have q : 0 ≤ 23 / 1800 - 19 / 5760 * z - 7 / 11520 * z ^ 2 + 11 / 138240 * z ^ 3 - 1 / 276480 * z ^ 4 := by
    have : 0 ≤ z ^ 3 := by positivity
    norm_num at a b; linarith
  have := mul_nonneg (pow_nonneg z0 3) q
  linarith

theorem prod_near' (hv : ∑ i, v i ^ 2 = 1) {s : ℝ} (hs : ∀ i, v i ^ 2 ≤ s) {t : ℝ} (h : ∀ i, |t * v i| ≤ π / 2) :
    exp (-t ^ 2 / 2) - ∏ i, cos (t * v i) ≤ exp (-t ^ 2 / 2) * ((t ^ 4 / 12 + 0.035 * s * t ^ 6) * B4 v) := by
  let e := fun i => exp (-(t * v i) ^ 2 / 2)
  let q := fun i => cos (t * v i) / e i
  have he (i) : 0 < e i := exp_pos _
  have hprod : ∏ i, e i = exp (-t ^ 2 / 2) := by
    simp only [e]
    rw [← exp_sum]; congr 1
    simp only [mul_pow, ← neg_mul, mul_div_right_comm]
    rw [← Finset.mul_sum, hv, mul_one]
  have hq1 (i) : q i ≤ 1 := by
    rw [div_le_one (he i)]
    refine (cos_le_quartic' (h i)).trans (exp_le_exp.2 ?_)
    have : 0 ≤ (t * v i) ^ 4 := by positivity
    linarith
  have hq0 (i) : 0 ≤ q i := div_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 (h i)).1 (abs_le.1 (h i)).2) (he i).le
  have hq2 (i) : 1 - q i ≤ (t ^ 4 / 12 + 0.035 * s * t ^ 6) * v i ^ 4 := by
    have h3 : 1 - ((t * v i) ^ 4 / 12 + 0.035 * (t * v i) ^ 6) ≤ q i := by
      rw [le_div_iff₀ (he i), mul_comm]; exact cos_low' (h i)
    have h4 : t ^ 6 * v i ^ 4 * v i ^ 2 ≤ t ^ 6 * v i ^ 4 * s := by gcongr; exact hs i
    rw [mul_pow, mul_pow] at h3; linarith
  have hp : ∏ i, cos (t * v i) = exp (-t ^ 2 / 2) * ∏ i, q i := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (he i).ne').symm
  have h4 := abs_prod_sub_prod Finset.univ q (fun _ => 1) (fun i => abs_le.2 ⟨by linarith [hq0 i], hq1 i⟩) (fun _ => by simp)
  rw [Finset.prod_const_one, abs_sub_comm] at h4
  rw [hp, show exp (-t ^ 2 / 2) - exp (-t ^ 2 / 2) * ∏ i, q i = exp (-t ^ 2 / 2) * (1 - ∏ i, q i) by ring]
  refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans h4).trans ?_) (exp_pos _).le
  rw [B4, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [abs_sub_comm, abs_of_nonneg (by linarith [hq1 i])]; exact hq2 i

/-- Everywhere: the first term near zero, the second beyond the first cell of the largest coordinate. -/
theorem prod_error' (hv : ∑ i, v i ^ 2 = 1) {s : ℝ} (hs : ∀ i, v i ^ 2 ≤ s) (s1 : s ≤ 1 / 8) {t : ℝ} (ht : 0 < t) :
    exp (-t ^ 2 / 2) - ∏ i, cos (t * v i) ≤
      B4 v / 12 * (t ^ 2 * tp 2 (1 / 2) 0 t) + 0.035 * s * B4 v * (t ^ 2 * tp 4 (1 / 2) 0 t) + B4 v / 3 * (t ^ 2 * tp 2 (1 / 2) 4.4 t) + ∑ i, v i ^ 2 * farb |v i| t := by
  have hf : 0 ≤ ∑ i, v i ^ 2 * farb |v i| t := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (farb_nonneg _ _)
  have hB := B4_nonneg v
  have eN : exp (-(1 / 2 * t ^ 2)) = exp (-t ^ 2 / 2) := by congr 1; ring
  have g3 := tp_nonneg 2 (1 / 2) 4.4 ht.le
  have N0 := exp_pos (-t ^ 2 / 2)
  rw [tp_of_lt (k := 2) ht, tp_of_lt (k := 4) ht, eN]
  by_cases h : ∀ i, |t * v i| ≤ π / 2
  · have := prod_near' hv hs h
    have : 0 ≤ B4 v / 3 * (t ^ 2 * tp 2 (1 / 2) 4.4 t) := by positivity
    linarith
  push Not at h
  obtain ⟨j, hj⟩ := h
  have s0 : 0 ≤ s := (sq_nonneg _).trans (hs j)
  have h157 : (1.57 : ℝ) ≤ π / 2 := by linarith [pi_gt_d2]
  have h1 : (6 : ℝ) ≤ t ^ 4 * B4 v := by
    have h2 : v j ^ 4 ≤ B4 v := Finset.single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (Finset.mem_univ j)
    have h3 : (1.57 : ℝ) ^ 4 ≤ |t * v j| ^ 4 := by gcongr; linarith
    have h4 : |t * v j| ^ 4 = t ^ 4 * v j ^ 4 := by rw [Even.pow_abs (by decide), mul_pow]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 4 by positivity)
    rw [h4] at h3; norm_num at h3; linarith
  have t4 : 4.4 < t := by
    have h3 : (1.57 : ℝ) ^ 2 ≤ |t * v j| ^ 2 := by gcongr; linarith
    rw [sq_abs, mul_pow] at h3
    have h4 : t ^ 2 * v j ^ 2 ≤ t ^ 2 * (1 / 8) := by gcongr; exact (hs j).trans s1
    refine lt_of_pow_lt_pow_left₀ 2 ht.le ?_
    norm_num at h3 ⊢; linarith
  rw [tp_of_lt t4, eN]
  have h2 : ∑ i, v i ^ 2 * bump |v i| t ≤ exp (-t ^ 2 / 2) + ∑ i, v i ^ 2 * farb |v i| t := by
    calc _ ≤ ∑ i, (v i ^ 2 * exp (-t ^ 2 / 2) + v i ^ 2 * farb |v i| t) := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]
          by_cases h0 : v i = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h0) ht) (sq_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]
  have h4 := (abs_le.1 (prod_far hv t)).1
  have h5 := mul_le_mul_of_nonneg_right h1 N0.le
  have h6 : 0 ≤ B4 v / 12 * (t ^ 2 * (t ^ 2 * exp (-t ^ 2 / 2))) := by positivity
  have h7 : 0 ≤ 0.035 * s * B4 v * (t ^ 2 * (t ^ 4 * exp (-t ^ 2 / 2))) := by positivity
  linarith

theorem farb_int' {w : ℝ} (hw : 0 < w) : IntegrableOn (fun t => farb w t / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, farb w t / t ^ 2 ≤ √(π / 2) * w ^ 2 / 3 * (1 + 5 * w ^ 2 / π ^ 2) := by
  refine ⟨(farb_int hw).1, ?_⟩
  have hc : 0 < π / (2 * w) := by have := pi_pos; positivity
  have he : (fun t => farb w t / t ^ 2) = (Set.Ioi (π / (2 * w))).indicator (fun t => bump w t / t ^ 2) := by
    funext t; unfold farb
    by_cases h : t ∈ Set.Ioi (π / (2 * w))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]
  rw [he, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hc.le)]
  exact bump_far' hw

theorem K_root : 2 / π * √(π / 2) = k0 := by
  refine (sq_eq_sq₀ (by positivity) k0_pos.le).1 ?_
  rw [k0_sq, mul_pow, sq_sqrt (by positivity)]; field_simp

theorem mean_of {s C : ℝ} (s1 : s ≤ 1 / 8) (h : 0.79789 * (5 / 12 + 0.105 * s + 0.16889 * s) + 0.0003 ≤ C) : Mean s C := by
  intro n v hv hs
  have s0 : 0 ≤ s := by
    obtain ⟨i⟩ : Nonempty (Fin n) := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hv
    exact (sq_nonneg _).trans (hs i)
  have hB := B4_nonneg v
  have hm := moment_eq v 0
  have hi := moment_integrable v 0
  simp only [add_zero, mul_zero, cos_zero, one_mul] at hm hi
  have hF (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb |v i| t / t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ √(π / 2) * (1 / 3 * (1 + 5 * s / π ^ 2)) * v i ^ 4 := by
    by_cases h0 : v i = 0
    · simp [h0]
    · have := farb_int' (abs_pos.2 h0)
      refine ⟨this.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this.2 (sq_nonneg _)).trans ?_
      rw [sq_abs]
      calc _ = √(π / 2) * (1 / 3 * (1 + 5 * v i ^ 2 / π ^ 2)) * v i ^ 4 := by ring
        _ ≤ _ := by gcongr; exact hs i
  have hsum : IntegrableOn (fun t => ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) (Set.Ioi 0) := integrable_finsetSum _ fun i _ => (hF i).1
  have hG : HI _ _ := (((HI_tp 2 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (B4 v / 12)).add ((HI_tp 4 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (0.035 * s * B4 v))).add
    ((HI_tp 2 (c := 1 / 2) (L := 4.4) (by norm_num) (by norm_num)).mul (B4 v / 3))
  have h1 : (Ex fun x => |lin v x|) - k0 = 2 / π * ∫ t in Set.Ioi 0, (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 := by
    rw [hm, k0_eq_int, ← mul_sub, ← integral_sub hi one_sub_gauss_integrable]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  have i1 : IntegrableOn (fun t => (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2) (Set.Ioi 0) :=
    (Integrable.sub hi one_sub_gauss_integrable).congr (Filter.Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have h2 := setIntegral_mono_on i1 (hG.1.add hsum) measurableSet_Ioi fun t ht => by
    have ht : 0 < t := ht
    rw [div_le_iff₀ (by positivity)]
    refine (prod_error' hv hs s1 ht).trans_eq ?_
    simp only [Pi.add_apply]
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by field_simp
  simp only [Pi.add_apply] at h2
  rw [integral_add hG.1 hsum, hG.2, integral_finsetSum _ fun i _ => (hF i).1] at h2
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hF i).2
  rw [← Finset.mul_sum] at h3
  have r0 : TI 0 (1 / 2) 0 = √(π / 2) := by
    rw [TI_zero, show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]; ring
  have r2 := TI_step0 0 (c := 1 / 2) (by norm_num)
  have r4 := TI_step0 2 (c := 1 / 2) (by norm_num)
  have e1 : exp (-(1 / 2 * (4.4 : ℝ) ^ 2)) ≤ 0.00015 := exp_neg_le 64 (x := 9.68) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u2 := TI_step 0 (c := 1 / 2) (by norm_num) 4.4
  have u0 := TI0_tail (c := 1 / 2) (L := 4.4) (by norm_num) (by norm_num) e1
  norm_num at r2 r4 e1 u2 u0
  have b2 : TI 2 (1 / 2) (22 / 5) ≤ 0.001 := by rw [u2]; norm_num; linarith
  have key : (Ex fun x => |lin v x|) - k0 ≤ 2 / π * (B4 v / 12 * √(π / 2) + 0.035 * s * B4 v * (3 * √(π / 2)) + B4 v / 3 * 0.001 + √(π / 2) * (1 / 3 * (1 + 5 * s / π ^ 2)) * B4 v) := by
    rw [h1]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    have b2' : TI 2 (1 / 2) 4.4 ≤ 0.001 := by norm_num at b2 ⊢; exact b2
    rw [r4, r2, r0]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left b2' (by positivity))) h3
  have e : 2 / π * (B4 v / 12 * √(π / 2) + 0.035 * s * B4 v * (3 * √(π / 2)) + B4 v / 3 * 0.001 + √(π / 2) * (1 / 3 * (1 + 5 * s / π ^ 2)) * B4 v) =
      (k0 * (5 / 12 + 0.105 * s + 5 / 3 * (1 / π ^ 2) * s) + 2 / π * (0.001 / 3)) * B4 v := by rw [← K_root]; ring
  rw [e] at key
  have p2 : 1 / π ^ 2 ≤ 0.10133 := by
    rw [div_le_iff₀ (by positivity)]
    have : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr; exact pi_gt_d4.le
    norm_num at this; linarith
  have fin : k0 * (5 / 12 + 0.105 * s + 5 / 3 * (1 / π ^ 2) * s) + 2 / π * (0.001 / 3) ≤ C := by
    refine le_trans (add_le_add ?_ ?_) h
    · have k := k0_lt'
      have k2 := k0_pos
      refine mul_le_mul k ?_ (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_right p2 s0
      linarith
    · linarith [K_le]
  have := mul_le_mul_of_nonneg_right fin hB
  linarith

theorem meanOA : Mean rO.sA rO.CA := mean_of (by norm_num [rO]) (by norm_num [rO])
theorem meanOB : Mean rO.sB rO.CB := mean_of (by norm_num [rO]) (by norm_num [rO])
theorem meanBA : Mean rB.sA rB.CA := mean_of (by norm_num [rB]) (by norm_num [rB])
theorem meanBB : Mean rB.sB rB.CB := mean_of (by norm_num [rB]) (by norm_num [rB])

end
end Halfspace.Erasure.Wide

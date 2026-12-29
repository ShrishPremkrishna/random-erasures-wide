import Erasure.Analytic.Cell
import Erasure.Interfaces
import Half.CosProd

/-!
# The absolute mean (proof of (4.1)): `|E|U| - κ| ≤ B`
-/
namespace Halfspace.Analytic
open Real MeasureTheory Set Filter Topology
noncomputable section

/-- The cosine against the Gaussian, up to `π / 2`. -/
lemma cos_low {x : ℝ} (h : |x| ≤ π / 2) : exp (-x ^ 2 / 2) * (1 - x ^ 4 / 3) ≤ cos x := by
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 h).1 (abs_le.1 h).2
  rcases le_or_gt (1 - x ^ 4 / 3) 0 with h1 | h1
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h1).trans hc
  have hs : 0 ≤ x ^ 2 / 2 := by positivity
  have he := quadratic_le_exp_of_nonneg hs
  have h2 := one_sub_sq_div_two_le_cos (x := x)
  refine le_trans ?_ h2
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  have h3 : x ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg (x ^ 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (show 0 ≤ 1 - x ^ 2 / 2 by linarith))
  nlinarith [mul_nonneg (mul_nonneg hs hs) (show 0 ≤ 1 - x ^ 2 / 2 by linarith)]

variable {n : ℕ} {v : Fin n → ℝ}

/-- The product of the cosines near zero. -/
lemma prod_near (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (h : ∀ i, |t * v i| ≤ π / 2) :
    |exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)| ≤ exp (-t ^ 2 / 2) * (t ^ 4 / 3 * ∑ i, v i ^ 4) := by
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
  have hq0 (i) : 0 ≤ q i := div_nonneg
    (cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 (h i)).1 (abs_le.1 (h i)).2) (he i).le
  have hq2 (i) : 1 - q i ≤ t ^ 4 / 3 * v i ^ 4 := by
    have := cos_low (h i)
    have h3 : 1 - (t * v i) ^ 4 / 3 ≤ q i := by
      rw [le_div_iff₀ (he i), mul_comm]; exact this
    linarith [mul_pow t (v i) 4]
  have hp : ∏ i, cos (t * v i) = exp (-t ^ 2 / 2) * ∏ i, q i := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (he i).ne').symm
  have h4 := abs_prod_sub_prod Finset.univ q (fun _ => 1)
    (fun i => abs_le.2 ⟨by linarith [hq0 i], hq1 i⟩) (fun _ => by simp)
  rw [Finset.prod_const_one, abs_sub_comm] at h4
  rw [hp, show exp (-t ^ 2 / 2) - exp (-t ^ 2 / 2) * ∏ i, q i = exp (-t ^ 2 / 2) * (1 - ∏ i, q i) by ring,
    abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left (h4.trans ?_) (exp_pos _).le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [abs_sub_comm, abs_of_nonneg (by linarith [hq1 i])]; exact hq2 i

/-- The product of the cosines anywhere, by convexity. -/
lemma prod_far (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) :
    |∏ i, cos (t * v i)| ≤ ∑ i, v i ^ 2 * bump |v i| t := by
  have h1 : |∏ i, cos (t * v i)| ≤ exp (∑ i, v i ^ 2 * (-dpi (t * |v i|) ^ 2 / (2 * |v i| ^ 2))) := by
    rw [Finset.abs_prod, exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hc : |cos (t * v i)| = |cos (t * |v i|)| := by
      rcases abs_choice (v i) with h | h <;> rw [h]
      rw [mul_neg, cos_neg]
    rw [hc]
    by_cases h0 : v i = 0
    · simp [h0]
    · refine (abs_cos_le _).trans_eq ?_
      have : |v i| ≠ 0 := abs_ne_zero.2 h0
      congr 1; rw [← sq_abs (v i)]; field_simp
  refine h1.trans ?_
  have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun i => v i ^ 2)
    (p := fun i => -dpi (t * |v i|) ^ 2 / (2 * |v i| ^ 2)) (fun i _ => sq_nonneg _) hv (fun _ _ => mem_univ _)
  simpa only [smul_eq_mul, bump] using this

/-- The far part of `bump`. -/
def farb (w t : ℝ) : ℝ := (Ioi (π / (2 * w))).indicator (bump w) t

lemma bump_split {w t : ℝ} (hw : 0 < w) (ht : 0 < t) : bump w t ≤ exp (-t ^ 2 / 2) + farb w t := by
  unfold farb
  by_cases h : t ∈ Ioi (π / (2 * w))
  · rw [indicator_of_mem h]; linarith [exp_pos (-t ^ 2 / 2)]
  · rw [indicator_of_notMem h, add_zero]
    rcases (not_lt.1 (show ¬ π / (2 * w) < t from h)).eq_or_lt with h1 | h1
    · have h2 : t * w = π / 2 := by rw [h1]; field_simp
      rw [bump, h2, dpi, show π / 2 / π = 1 / 2 by field_simp]
      have : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
      rw [this, Int.cast_one, mul_one, sq_abs]
      apply le_of_eq; congr 1
      have h3 : t = π / 2 / w := by rw [← h2]; field_simp
      rw [h3]; field_simp; ring
    · have := bump_cell (t := t) hw 0 (by simpa [abs_of_pos ht] using h1)
      rw [this]; simp

lemma farb_nonneg (w t : ℝ) : 0 ≤ farb w t := indicator_nonneg (fun _ _ => bump_nonneg _ _) _

/-- The error of the cosine product, at every point. -/
lemma prod_error (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 < t) :
    |exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)| ≤
      exp (-t ^ 2 / 2) * (t ^ 4 / 3 * ∑ i, v i ^ 4) + ∑ i, v i ^ 2 * farb |v i| t := by
  have hf : 0 ≤ ∑ i, v i ^ 2 * farb |v i| t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (farb_nonneg _ _)
  by_cases h : ∀ i, |t * v i| ≤ π / 2
  · linarith [prod_near hv h]
  push Not at h
  obtain ⟨j, hj⟩ := h
  have h1 : (6 : ℝ) ≤ t ^ 4 * ∑ i, v i ^ 4 := by
    have h2 : v j ^ 4 ≤ ∑ i, v i ^ 4 :=
      Finset.single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (Finset.mem_univ j)
    have h3 : (π / 2) ^ 4 ≤ |t * v j| ^ 4 := by gcongr
    have h4 : |t * v j| ^ 4 = t ^ 4 * v j ^ 4 := by rw [Even.pow_abs (by decide), mul_pow]
    have h5 : (6 : ℝ) ≤ (π / 2) ^ 4 := by
      have : (1.57 : ℝ) ≤ π / 2 := by linarith [pi_gt_d2]
      calc (6 : ℝ) ≤ 1.57 ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 4 by positivity)
    linarith
  have h2 : ∑ i, v i ^ 2 * bump |v i| t ≤ exp (-t ^ 2 / 2) + ∑ i, v i ^ 2 * farb |v i| t := by
    calc _ ≤ ∑ i, (v i ^ 2 * exp (-t ^ 2 / 2) + v i ^ 2 * farb |v i| t) := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]
          by_cases h0 : v i = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h0) ht) (sq_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]
  have h3 := abs_sub (exp (-t ^ 2 / 2)) (∏ i, cos (t * v i))
  rw [abs_of_pos (exp_pos _)] at h3
  have h4 := prod_far hv t
  nlinarith [exp_pos (-t ^ 2 / 2)]

lemma farb_int {w : ℝ} (hw : 0 < w) : IntegrableOn (fun t => farb w t / t ^ 2) (Ioi 0) ∧
    ∫ t in Ioi 0, farb w t / t ^ 2 ≤ 80 / 9 * √(π / 2) * w ^ 2 / π ^ 2 := by
  have hc : 0 < π / (2 * w) := by have := pi_pos; positivity
  have he : (fun t => farb w t / t ^ 2) = (Ioi (π / (2 * w))).indicator (fun t => bump w t / t ^ 2) := by
    funext t; unfold farb
    by_cases h : t ∈ Ioi (π / (2 * w))
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_div]
  have hs : Ioi (0 : ℝ) ∩ Ioi (π / (2 * w)) = Ioi (π / (2 * w)) :=
    inter_eq_right.2 (Ioi_subset_Ioi hc.le)
  rw [he]
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).2 (bump_sq_int w hc)).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, hs]
  exact bump_far hw

theorem abs_mean : Erasure.AbsMean 1 := by
  intro n v hv
  have hv' := hv
  have hm := moment_eq v 0
  have hi := moment_integrable v 0
  simp only [add_zero, mul_zero, cos_zero, one_mul] at hm hi
  have hK : 0 < 2 / π := by have := pi_pos; positivity
  have hF (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb |v i| t / t ^ 2)) (Ioi 0) ∧
      ∫ t in Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ 80 / 9 * √(π / 2) / π ^ 2 * v i ^ 4 := by
    by_cases h0 : v i = 0
    · simp [h0]
    · have := farb_int (abs_pos.2 h0)
      refine ⟨this.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this.2 (sq_nonneg _)).trans_eq ?_
      rw [sq_abs]; ring
  have hg : IntegrableOn (fun t : ℝ => (∑ i, v i ^ 4) / 3 * (t ^ 2 * exp (-t ^ 2 / 2))) (Ioi 0) :=
    (pow_gauss_integrable 2).const_mul _
  have hsum : IntegrableOn (fun t => ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (hF i).1
  have h1 : (Ex fun x => |lin v x|) - k0 = 2 / π * ∫ t in Ioi 0, (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 := by
    rw [hm, k0_eq_int, ← mul_sub, ← integral_sub hi one_sub_gauss_integrable]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have h2 : |∫ t in Ioi 0, (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2| ≤
      ∫ t in Ioi 0, ((∑ i, v i ^ 4) / 3 * (t ^ 2 * exp (-t ^ 2 / 2)) + ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) := by
    rw [← norm_eq_abs]
    refine norm_integral_le_of_norm_le (hg.add hsum) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_))
    have ht : 0 < t := ht
    rw [norm_eq_abs, abs_div, abs_of_pos (show 0 < t ^ 2 by positivity), div_le_iff₀ (by positivity)]
    refine (prod_error hv ht).trans_eq ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [integral_add hg hsum, integral_const_mul, sq_gauss_int, integral_finsetSum _ fun i _ => (hF i).1] at h2
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hF i).2
  rw [← Finset.mul_sum] at h3
  have hB : 0 ≤ ∑ i, v i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  rw [h1, abs_mul, abs_of_pos hK, one_mul, Erasure.B4]
  refine (mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) hK.le).trans ?_
  have hs : √(π / 2) ≤ 1.2534 := by
    rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
  have hp : (3.1415 : ℝ) < π := pi_gt_d4
  have h5 : 2 / π * ((1 / 3 + 80 / 9 / π ^ 2) * √(π / 2)) ≤ 1 := by
    have e1 : 2 / π ≤ 2 / 3.1415 := by gcongr
    have e2 : 80 / 9 / π ^ 2 ≤ 80 / 9 / (3.1415 : ℝ) ^ 2 := by gcongr
    calc _ ≤ 2 / 3.1415 * ((1 / 3 + 80 / 9 / (3.1415 : ℝ) ^ 2) * 1.2534) := by gcongr
      _ ≤ 1 := by norm_num
  have := mul_le_mul_of_nonneg_right h5 hB
  rw [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  ring

end
end Halfspace.Analytic

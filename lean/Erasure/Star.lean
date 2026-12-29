import Erasure.Setup
import Erasure.Levels

/-! # The star norm: triangle inequality, smoothing, and Lemma 5.5 -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- Minkowski's inequality for a finite weighted sum of squares. -/
theorem mink {ι : Type*} (t : Finset ι) {w f g h : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i) (hh : ∀ i ∈ t, |h i| ≤ |f i| + |g i|) :
    √(∑ i ∈ t, w i * h i ^ 2) ≤ √(∑ i ∈ t, w i * f i ^ 2) + √(∑ i ∈ t, w i * g i ^ 2) := by
  have hP : 0 ≤ ∑ i ∈ t, w i * f i ^ 2 := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hQ : 0 ≤ ∑ i ∈ t, w i * g i ^ 2 := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt hP, sq_sqrt hQ]
  have h1 : ∑ i ∈ t, w i * h i ^ 2 ≤ ∑ i ∈ t, w i * f i ^ 2 + 2 * ∑ i ∈ t, w i * (|f i| * |g i|) + ∑ i ∈ t, w i * g i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h2 : h i ^ 2 ≤ (|f i| + |g i|) ^ 2 := by rw [← sq_abs (h i)]; have := hh i hi; gcongr
    have h3 : (|f i| + |g i|) ^ 2 = f i ^ 2 + 2 * (|f i| * |g i|) + g i ^ 2 := by rw [add_sq, sq_abs, sq_abs]; ring
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left h2 (hw i hi); linarith
  have h4 : ∑ i ∈ t, w i * (|f i| * |g i|) ≤ √(∑ i ∈ t, w i * f i ^ 2) * √(∑ i ∈ t, w i * g i ^ 2) := by
    rw [← sqrt_mul hP]
    refine le_sqrt_of_sq_le ?_
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) fun i _ => ?_
    rw [mul_pow, mul_pow, sq_abs, sq_abs]; exact le_of_eq (by ring)
  linarith

theorem star_triangle (L M : Finset (Fin n) → ℝ) : star (fun A => L A + M A) ≤ star L + star M :=
  mink _ (fun _ _ => by positivity) fun _ _ => abs_add_le _ _

theorem star_smul {r : ℝ} (hr : 0 ≤ r) (L : Finset (Fin n) → ℝ) : star (fun A => r * L A) = r * star L := by
  have : starSq (fun A => r * L A) = r ^ 2 * starSq L := by
    rw [starSq, starSq, mul_sum]; exact sum_congr rfl fun A _ => by ring
  rw [star, this, sqrt_mul (sq_nonneg r), sqrt_sq hr, star]

theorem EI_mink (hp : 0 ≤ p) (hp1 : p ≤ 1) {X Y Z : Finset (Fin n) → ℝ} (h : ∀ I, |X I| ≤ |Y I| + |Z I|) :
    √(EI p fun I => X I ^ 2) ≤ √(EI p fun I => Y I ^ 2) + √(EI p fun I => Z I ^ 2) :=
  mink _ (fun I _ => mu_nonneg hp hp1 I) fun I _ => h I

/-- The star norm is at most the norm after smoothing. -/
theorem star_le_smooth (F K : Cube n → ℝ) : star (fun A => coeff F A - coeff K A) ≤ nrm (T (3 / 4) fun y => F y - K y) / (3 / 4) ^ 3 := by
  refine sqrt_le_iff.2 ⟨by unfold nrm; positivity, ?_⟩
  rw [div_pow, nrm_sq, le_div_iff₀ (by norm_num), starSq, sum_mul]
  refine (sum_le_sum fun A hA => le_of_eq ?_).trans (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _)
  have hA := (mem_filter.1 hA).2
  rw [coeff_T, coeff_sub, mul_pow, ← pow_mul, ← pow_mul, mul_right_comm, ← pow_add]
  congr 2; omega

theorem starSq_le_sum (L : Finset (Fin n) → ℝ) : starSq L ≤ ∑ A, L A ^ 2 :=
  (sum_le_sum fun A _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _)

/-- Lemma 2.1 in the star norm. -/
theorem star_contraction (hp : 0 < p) (hp1 : p ≤ 1) (L : Finset (Fin n) → Finset (Fin n) → ℝ) (h : ∀ I A, ¬ A ⊆ I → L I A = 0) :
    star (fun A => EI p (fun I => L I A) / √p ^ A.card) ≤ √(EI p fun I => starSq (L I)) := by
  refine sqrt_le_sqrt ?_
  simp only [starSq]; rw [EI_sum]
  refine sum_le_sum fun A _ => ?_
  rw [EI_mul_left]
  exact mul_le_mul_of_nonneg_left (contraction hp hp1 A _ fun I hI => h I A hI) (by positivity)

/-! ## Lemma 5.5 -/

theorem pow_dev_small {u : ℝ} (h0 : 0 ≤ u) {j : ℕ} (hj : 2 ≤ j) : 1 - u ^ j ≤ j / 2 * (1 - u ^ 2) := by
  have h := one_add_mul_self_le_rpow_one_add (s := u ^ 2 - 1) (p := (j : ℝ) / 2) (by nlinarith) (by rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : 1 * 2 ≤ j))
  have e : (1 + (u ^ 2 - 1)) ^ ((j : ℝ) / 2) = u ^ j := by
    rw [add_sub_cancel, ← rpow_natCast u 2, ← rpow_mul h0, ← rpow_natCast u j]; congr 1; push_cast; ring
  rw [e] at h; linarith

theorem pow_dev {u : ℝ} (h0 : 0 ≤ u) {j : ℕ} (hj : 2 ≤ j) : (u ^ j - 1) ^ 2 ≤ (j : ℝ) ^ 2 / 4 * ((u ^ 2 - 1) ^ 2 * (1 + (u ^ j) ^ 2)) := by
  have hj0 : (0 : ℝ) ≤ j := by positivity
  rcases le_total u 1 with h | h
  · have h1 := pow_dev_small h0 hj
    have h2 : 0 ≤ 1 - u ^ j := sub_nonneg.2 (pow_le_one₀ h0 h)
    have h3 : (1 - u ^ j) ^ 2 ≤ (j / 2 * (1 - u ^ 2)) ^ 2 := by gcongr
    have h4 : 0 ≤ (j : ℝ) ^ 2 / 4 * ((u ^ 2 - 1) ^ 2 * (u ^ j) ^ 2) := by positivity
    linarith
  · have hu : 0 < u := by linarith
    have h1 := pow_dev_small (inv_nonneg.2 h0) hj
    have h2 : u ^ j - 1 ≤ j / 2 * (u ^ 2 - 1) * u ^ j := by
      have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 j)
      rw [sub_mul, inv_pow, inv_mul_cancel₀ (by positivity), one_mul] at h3
      refine h3.trans ?_
      have h4 : 1 - u⁻¹ ^ 2 ≤ u ^ 2 - 1 := by
        rw [inv_pow]
        have : 2 ≤ u ^ 2 + (u ^ 2)⁻¹ := by
          have h5 : 0 < u ^ 2 := by positivity
          rw [← sub_nonneg, show u ^ 2 + (u ^ 2)⁻¹ - 2 = (u ^ 2 - 1) ^ 2 / u ^ 2 by field_simp; ring]; positivity
        linarith
      gcongr
    have h5 : 0 ≤ u ^ j - 1 := sub_nonneg.2 (one_le_pow₀ h)
    have h6 : (u ^ j - 1) ^ 2 ≤ (j / 2 * (u ^ 2 - 1) * u ^ j) ^ 2 := by gcongr
    have h7 : 0 ≤ (j : ℝ) ^ 2 / 4 * (u ^ 2 - 1) ^ 2 := by positivity
    linarith

/-- The constant of the level `2 i + 3`. -/
def cc (i : ℕ) : ℝ := aj (2 * i + 3) * (((2 * i + 3 : ℕ) : ℝ) ^ 2 * (2 + 5 / 2 * ((2 * i + 3 : ℕ) : ℝ) ^ 2) / 4)

theorem cc_nonneg (i : ℕ) : 0 ≤ cc i := mul_nonneg (aj_nonneg _) (by positivity)

/-- Lemma 3.2, (3.3). -/
theorem sum_cc (m : ℕ) : ∑ i ∈ range m, ((3 / 4 : ℝ) ^ 4) ^ i * cc i ≤ 25 := by
  set t : ℕ → ℝ := fun i => ((3 / 4 : ℝ) ^ 4) ^ i * cc i with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => mul_nonneg (by positivity) (cc_nonneg i)
  have a5 : aj 5 = 2 / π / 6 * (9 / 20) := (aj_step 3).trans (by rw [aj_three]; push_cast; ring)
  have a7 : aj 7 = 2 / π / 6 * (9 / 20) * (25 / 42) := (aj_step 5).trans (by rw [a5]; push_cast; ring)
  have a9 : aj 9 = 2 / π / 6 * (9 / 20) * (25 / 42) * (49 / 72) := (aj_step 7).trans (by rw [a7]; push_cast; ring)
  have hr : ∀ i, t (i + 1 + 3) ≤ 0.58 * t (i + 3) := fun i => by
    have h1 : cc (i + 1 + 3) = aj (2 * (i + 3) + 3) * (((2 * i + 9 : ℕ) : ℝ) ^ 2 * ((2 * i + 11) * (2 + 5 / 2 * (2 * i + 11) ^ 2)) / (4 * (2 * i + 10))) := by
      rw [cc, show 2 * (i + 1 + 3) + 3 = 2 * (i + 3) + 3 + 2 by ring, aj_step]; push_cast; field_simp; ring
    have h2 : (3 / 4 : ℝ) ^ 4 * cc (i + 1 + 3) ≤ 0.58 * cc (i + 3) := by
      rw [h1, cc, mul_left_comm, mul_left_comm (0.58 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (aj_nonneg _)
      have hi : (0 : ℝ) ≤ i := by positivity
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      push_cast
      have h3 : (3 / 4 : ℝ) ^ 4 * ((2 * i + 11) * (2 + 5 / 2 * (2 * i + 11) ^ 2)) ≤ 0.58 * (2 + 5 / 2 * (2 * i + 9) ^ 2) * (2 * i + 10) := by
        have h4 := mul_nonneg hi hi
        have h5 := mul_nonneg h4 hi
        norm_num; nlinarith
      have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 * (i : ℝ) + 9))
      have e : (2 * ((i : ℝ) + 3) + 3) = 2 * i + 9 := by ring
      rw [e]; linarith
    calc t (i + 1 + 3) = ((3 / 4 : ℝ) ^ 4) ^ (i + 3) * ((3 / 4) ^ 4 * cc (i + 1 + 3)) := by rw [ht]; ring
      _ ≤ ((3 / 4 : ℝ) ^ 4) ^ (i + 3) * (0.58 * cc (i + 3)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [ht]; ring
  have h1 := sum_geo (u := fun i => t (i + 3)) (fun i => ht0 _) (by norm_num) (by norm_num) hr m
  have h2 : ∑ i ∈ range m, t i ≤ ∑ i ∈ range (m + 3), t i := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => ht0 i
  rw [sum_range_succ', sum_range_succ', sum_range_succ'] at h2
  have e0 : t 0 = 2 / π / 6 * (9 * (2 + 5 / 2 * 9) / 4) := by rw [ht]; simp only [cc, mul_zero, zero_add, aj_three]; norm_num
  have e1 : t (0 + 1) = (3 / 4) ^ 4 * (2 / π / 6 * (9 / 20) * (25 * (2 + 5 / 2 * 25) / 4)) := by rw [ht]; simp only [cc, zero_add, mul_one, a5]; norm_num
  have e2 : t (0 + 1 + 1) = ((3 / 4) ^ 4) ^ 2 * (2 / π / 6 * (9 / 20) * (25 / 42) * (49 * (2 + 5 / 2 * 49) / 4)) := by
    rw [ht]; simp only [cc, zero_add]; rw [show 2 * (1 + 1) + 3 = 7 by rfl, a7]; norm_num
  have e3 : t (0 + 3) = ((3 / 4) ^ 4) ^ 3 * (2 / π / 6 * (9 / 20) * (25 / 42) * (49 / 72) * (81 * (2 + 5 / 2 * 81) / 4)) := by
    rw [ht]; simp only [cc, zero_add]; rw [show 2 * 3 + 3 = 9 by rfl, a9]; norm_num
  rw [e0, e1, e2] at h2
  rw [e3, le_div_iff₀ (by norm_num)] at h1
  have hK := K_lt
  norm_num at h1 h2 ⊢
  linarith

end
end Halfspace.Erasure

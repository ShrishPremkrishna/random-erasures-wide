import Wide.StarMom
import Wide.StarJ
import Wide.StarPoly2

/-! # `I(b)` for `1/11 ≤ b ≤ 2`: the moment polynomial of degree 10 (Lemma 7.5) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section

theorem ioo_pi (f : ℝ → ℝ) : ∫ x in Set.Ioo (0 : ℝ) π, f x = ∫ x in (0 : ℝ)..π, f x := by
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]

theorem kk_meas : Measurable kk := by unfold kk; fun_prop

theorem kk_int {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn (fun x => kk x * g x) (Set.Ioo 0 π) := by
  have h1 : IntegrableOn (fun x => |g x|) (Set.Ioo 0 π) := (hg.abs.integrableOn_Icc (a := 0) (b := π)).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by have := hg.measurable; have := kk_meas; fun_prop)) ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kk_nonneg hx.1 hx.2)]; exact mul_le_of_le_one_left (abs_nonneg _) (kk_le_one hx.1 hx.2)

theorem km_pi {x : ℝ} (h0 : 0 < x) (h1 : x < π) : km (x / π) = kk x := by
  rw [km_in (div_pos h0 pi_pos) ((div_lt_one pi_pos).2 h1), mul_div_cancel₀ _ pi_pos.ne']

theorem km_band (f : ℝ → ℝ) : ∫ x in Set.Ioi (0 : ℝ), km (x / π) * f x = ∫ x in Set.Ioo (0 : ℝ) π, kk x * f x := by
  have e : Set.EqOn (fun x => km (x / π) * f x) ((Set.Ioo 0 π).indicator fun x => kk x * f x) (Set.Ioi 0) := fun x hx => by
    have hx : (0 : ℝ) < x := hx
    simp only
    by_cases h : x < π
    · rw [Set.indicator_of_mem (Set.mem_Ioo.2 ⟨hx, h⟩), km_pi hx h]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ioo.1 h').2), km_out ((one_le_div pi_pos).2 (not_lt.1 h)), zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 fun x (hx : x ∈ Set.Ioo 0 π) => (Set.mem_Ioo.1 hx).1]

/-- `I(b)` in the angle `x = u / 2`. -/
theorem II_eq {b : ℝ} (hb : 0 < b) : II b = 2 / √b * ∫ x in Set.Ioo (0 : ℝ) π, kk x * exp (-((1 - cos (2 * x)) / b / 5)) := by
  have hq := sqrt_pos.2 hb
  have h := integral_comp_mul_left_Ioi (fun x => km (x / π) * exp (-((1 - cos (2 * x)) / b / 5))) 0 (by positivity : 0 < √b / 2)
  rw [mul_zero] at h
  have e1 : ∀ t, km (√b / 2 * t / π) * exp (-((1 - cos (2 * (√b / 2 * t))) / b / 5)) = km (t / TS b) * exp (-((1 - cos (t * √b)) / b / 5)) := fun t => by
    have a1 : √b / 2 * t / π = t / TS b := by rw [TS]; field_simp
    have a2 : 2 * (√b / 2 * t) = t * √b := by ring
    rw [a1, a2]
  simp only [e1] at h
  rw [II, h, smul_eq_mul, inv_div]
  rw [km_band fun x => exp (-((1 - cos (2 * x)) / b / 5))]

/-- The moment of order zero. -/
theorem M0_le : 2 * ∫ x in Set.Ioo (0 : ℝ) π, kk x ≤ 4.53 := by
  have hp := pi_pos
  have i0 : IntegrableOn kk (Set.Ioo 0 π) := by simpa using kk_int (g := fun _ => 1) continuous_const
  have ii : ∀ f : ℝ → ℝ, Continuous f → ∀ a b, IntervalIntegrable f volume a b := fun f hf a b => hf.intervalIntegrable _ _
  have j0 : IntervalIntegrable kk volume 0 π := (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).2 i0
  have j1 : IntervalIntegrable kk volume 0 (π / 2) := j0.mono_set (by rw [Set.uIcc_of_le hp.le, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by linarith))
  have j2 : IntervalIntegrable kk volume (π / 2) π := j0.mono_set (by rw [Set.uIcc_of_le hp.le, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (by linarith))
  have j3 : IntervalIntegrable (fun x => kk (π - x)) volume 0 (π / 2) := by
    have := (j2.comp_sub_left π).symm; simpa [sub_half] using this
  rw [ioo_pi, ← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  have r : ∫ x in (π / 2)..π, kk x = ∫ x in (0 : ℝ)..(π / 2), kk (π - x) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => kk x) π]; simp [sub_half]
  rw [r]
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (0 : ℝ) ≤ π / 2) j1 (ii (fun x => 1 - x ^ 2 / 12) (by fun_prop) _ _) fun x hx => kk_up hx.1 hx.2.le
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (0 : ℝ) ≤ π / 2) j3 (ii (fun x => 1.05 * x - x ^ 2 / 2 + x ^ 3 / 10) (by fun_prop) _ _) fun x hx => kk_up' hx.1 hx.2.le
  have e1 : ∫ x in (0 : ℝ)..(π / 2), (1 - x ^ 2 / 12) = π / 2 - (π / 2) ^ 3 / 36 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x - x ^ 3 / 36) (fun x _ => by
      refine ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 36)).congr_deriv ?_; push_cast; ring) (ii _ (by fun_prop) _ _)]; simp
  have e2 : ∫ x in (0 : ℝ)..(π / 2), (1.05 * x - x ^ 2 / 2 + x ^ 3 / 10) = 0.525 * (π / 2) ^ 2 - (π / 2) ^ 3 / 6 + (π / 2) ^ 4 / 40 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 0.525 * x ^ 2 - x ^ 3 / 6 + x ^ 4 / 40) (fun x _ => by
      refine ((((hasDerivAt_pow 2 x).const_mul (0.525 : ℝ)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 40)).congr_deriv ?_; push_cast; ring) (ii _ (by fun_prop) _ _)]; simp
  rw [e1] at h1; rw [e2] at h2
  obtain ⟨y, hy⟩ : ∃ y, y = π / 2 := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  have y1 : 1.57079 ≤ y := by rw [hy]; linarith [pi_gt_d6]
  have y2 : y ≤ 1.5708 := by rw [hy]; linarith [pi_lt_d6]
  have s1 : y ^ 2 ≤ 1.5708 ^ 2 := by gcongr
  have s2 : (1.57079 : ℝ) ^ 3 ≤ y ^ 3 := by gcongr
  have s3 : y ^ 4 ≤ 1.5708 ^ 4 := by gcongr
  norm_num at *; linarith

/-- `√b I(b)` against the polynomial, `a = 1 / (5 b)`. -/
theorem II_poly {b a : ℝ} (hb : 0 < b) (ha : a = 1 / (5 * b)) : √b * II b ≤ Pm a := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have hq := sqrt_pos.2 hb
  rw [II_eq hb, ← mul_assoc, show √b * (2 / √b) = 2 by field_simp]
  set co : ℕ → ℝ := fun j => (-(2 * a)) ^ (j + 1) / (j + 1).factorial with hco
  have hF : ∀ j, IntegrableOn (Fn (2 * j)) (Set.Ioo 0 π) := fun j => (Continuous.integrableOn_Icc (by unfold Fn; fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have i0 : IntegrableOn kk (Set.Ioo 0 π) := by simpa using kk_int (g := fun _ => 1) continuous_const
  have iS : IntegrableOn (fun x => ∑ j ∈ range 10, co j * Fn (2 * j) x) (Set.Ioo 0 π) := integrable_finsetSum _ fun j _ => (hF j).const_mul _
  have key := setIntegral_mono_on (kk_int (g := fun x => exp (-((1 - cos (2 * x)) / b / 5))) (by fun_prop)) (i0.add iS) measurableSet_Ioo fun x hx => by
    have h1 := exp_neg_alt 11 (y := 2 * a * sin x ^ 2) (by positivity)
    have e1 : (1 - cos (2 * x)) / b / 5 = 2 * a * sin x ^ 2 := by rw [cos_two_mul, cos_sq', ha]; field_simp; ring
    have h2 : exp (-(2 * a * sin x ^ 2)) ≤ ∑ j ∈ range 11, (-(2 * a * sin x ^ 2)) ^ j / j.factorial := by norm_num at h1 ⊢; linarith
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h2 (kk_nonneg hx.1 hx.2)).trans (le_of_eq ?_)
    rw [sum_range_succ', mul_add, mul_sum, Pi.add_apply, add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun j _ => ?_
      rw [Fn_eq _ hx.1 hx.2, hco]; simp only
      rw [show -(2 * a * sin x ^ 2) = -(2 * a) * sin x ^ 2 by ring, mul_pow, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by ring]; ring
  have e2 := integral_add i0 iS
  simp only [Pi.add_apply] at key e2
  rw [e2, integral_finsetSum _ fun j _ => (hF j).const_mul _] at key
  have e3 : ∀ j, ∫ x in Set.Ioo (0 : ℝ) π, co j * Fn (2 * j) x = co j * ∫ x in (0 : ℝ)..π, Fn (2 * j) x := fun j => by rw [integral_const_mul, ioo_pi]
  rw [sum_congr rfl fun j _ => e3 j] at key
  have m0 := M0_le
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := moments
  simp only [sum_range_succ, range_zero, sum_empty, hco, Nat.factorial] at key
  norm_num at key m0
  have lo : ∀ {c M X : ℝ} (k : ℕ), Odd k → 0 ≤ c → M ≤ 2 * X → (-(2 * a)) ^ k * c * X * 2 ≤ -(c * M * (2 * a) ^ k) := fun {c M X} k hk hc h => by
    rw [hk.neg_pow]; have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c * (2 * a) ^ k); linarith
  have up : ∀ {c M X : ℝ} (k : ℕ), Even k → 0 ≤ c → 2 * X ≤ M → (-(2 * a)) ^ k * c * X * 2 ≤ c * M * (2 * a) ^ k := fun {c M X} k hk hc h => by
    rw [hk.neg_pow]; have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c * (2 * a) ^ k); linarith
  have q1 := lo (c := 1) 1 (by decide) (by norm_num) m1
  have q2 := up (c := 1 / 2) 2 (by decide) (by norm_num) m2
  have q3 := lo (c := 1 / 6) 3 (by decide) (by norm_num) m3
  have q4 := up (c := 1 / 24) 4 (by decide) (by norm_num) m4
  have q5 := lo (c := 1 / 120) 5 (by decide) (by norm_num) m5
  have q6 := up (c := 1 / 720) 6 (by decide) (by norm_num) m6
  have q7 := lo (c := 1 / 5040) 7 (by decide) (by norm_num) m7
  have q8 := up (c := 1 / 40320) 8 (by decide) (by norm_num) m8
  have q9 := lo (c := 1 / 362880) 9 (by decide) (by norm_num) m9
  have q10 := up (c := 1 / 3628800) 10 (by decide) (by norm_num) m10
  refine (mul_le_mul_of_nonneg_left key (by norm_num)).trans ?_
  unfold Pm
  ring_nf at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 m0 ⊢
  linarith

/-- From a certificate at the tangent `y`. -/
theorem II_of {b a h y : ℝ} (hb : 0 < b) (ha : a = 1 / (5 * b)) (hy : 0 < y) (hP : 0 ≤ Pm a) (hc : 0 ≤ 2 * y * h - Pm a * (5 * a + y ^ 2)) : II b ≤ h := by
  have hq := sqrt_pos.2 hb
  have h1 := II_poly hb ha
  have h2 : 1 / √b ≤ (5 * a + y ^ 2) / (2 * y) := by
    have e : 5 * a = (1 / √b) ^ 2 := by rw [ha, one_div_pow, sq_sqrt hb.le]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 / √b - y)]
  calc II b = √b * II b * (1 / √b) := by field_simp
    _ ≤ Pm a * ((5 * a + y ^ 2) / (2 * y)) := mul_le_mul h1 h2 (by positivity) hP
    _ ≤ h := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

theorem II_nonneg (b : ℝ) : 0 ≤ II b := setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (km_nn _) (exp_pos _).le

theorem II_mid {b : ℝ} (h0 : 1 / 11 ≤ b) (h1 : b ≤ 1) : II b ≤ 4.79 := by
  have hb : 0 < b := by linarith
  have hP : 0 ≤ Pm (1 / (5 * b)) := (mul_nonneg (sqrt_nonneg _) (II_nonneg b)).trans (II_poly hb rfl)
  have a1 : 1 / 5 ≤ 1 / (5 * b) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have a2 : 1 / (5 * b) ≤ 11 / 5 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases le_total (1 / (5 * b)) (19 / 10) with h | h
  · refine II_of (y := 377 / 200) hb rfl (by norm_num) hP ((pI1 a1 h).trans (le_of_eq ?_)); unfold Pm; ring
  · refine II_of (y := 3083 / 1000) hb rfl (by norm_num) hP ((pI2 h a2).trans (le_of_eq ?_)); unfold Pm; ring

theorem II_big {b : ℝ} (h0 : 1 ≤ b) (h1 : b ≤ 2) : II b ≤ 3.75 := by
  have hb : 0 < b := by linarith
  have hP : 0 ≤ Pm (1 / (5 * b)) := (mul_nonneg (sqrt_nonneg _) (II_nonneg b)).trans (II_poly hb rfl)
  have a1 : 1 / 10 ≤ 1 / (5 * b) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have a2 : 1 / (5 * b) ≤ 1 / 5 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine II_of (y := 867 / 1000) hb rfl (by norm_num) hP ((pI3 a1 a2).trans (le_of_eq ?_)); unfold Pm; ring

end
end Halfspace.Erasure.Wide

import Half.SliceCos

/-! # Moments of the Gauss function, and the product of cosines near zero -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

/-! ### Moments -/

lemma gm_int {N : ℝ} (hN : 0 < N) (r : ℕ) : IntegrableOn (fun u : ℝ => u ^ r * exp (-(N / 2) * u ^ 2)) (Set.Ioi 0) := by
  have h0 : (-1 : ℝ) < r := by have : (0 : ℝ) ≤ r := by positivity
                               linarith
  have := (integrable_rpow_mul_exp_neg_mul_sq (b := N / 2) (by positivity) h0).integrableOn (s := Set.Ioi 0)
  simpa only [rpow_natCast] using this

lemma gm_step {N : ℝ} (hN : 0 < N) (r : ℕ) : ∫ u in Set.Ioi (0 : ℝ), u ^ (r + 2) * exp (-(N / 2) * u ^ 2)
    = (r + 1) / N * ∫ u in Set.Ioi (0 : ℝ), u ^ r * exp (-(N / 2) * u ^ 2) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => -(u ^ (r + 1) * exp (-(N / 2) * u ^ 2)) / N)
      (u ^ (r + 2) * exp (-(N / 2) * u ^ 2) - (r + 1) / N * (u ^ r * exp (-(N / 2) * u ^ 2))) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => exp (-(N / 2) * u ^ 2)) (exp (-(N / 2) * u ^ 2) * (-(N / 2) * (2 * u))) u := by
      have := ((hasDerivAt_pow 2 u).const_mul (-(N / 2))).exp
      simpa using this
    have h := (((hasDerivAt_pow (r + 1) u).mul h1).neg).div_const N
    refine h.congr_deriv ?_
    push_cast
    field_simp; ring
  have i1 := gm_int hN (r + 1)
  have i2 := gm_int hN (r + 2)
  have i0 := (gm_int hN r).const_mul ((r + 1) / N : ℝ)
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun u _ => hd u) (i2.sub i0) (i1.neg.div_const N)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt (fun u _ => hd u) (i2.sub i0) hl
  rw [integral_sub i2 i0, integral_const_mul] at h
  rw [zero_pow (by omega), zero_mul, neg_zero, zero_div, sub_zero] at h
  linarith

lemma gm0 {N : ℝ} (hN : 0 < N) : √N * ∫ u in Set.Ioi (0 : ℝ), exp (-(N / 2) * u ^ 2) = √(π / 2) := by
  have h := gauss_half hN
  have h2 := k0_sq
  have hk := k0_pos
  have e : √(π / 2) = k0 * (π / 2) := by
    refine (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 ?_
    calc _ = k0 ^ 2 * (π / 2) ^ 2 := by ring
      _ = _ := by rw [h2]; field_simp
  rw [e, h]; field_simp

lemma gm2 {N : ℝ} (hN : 0 < N) : √N * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * exp (-(N / 2) * u ^ 2) = √(π / 2) / N := by
  have := gm_step hN 0
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero] at this
  rw [this, ← gm0 hN]; ring

lemma gm4 {N : ℝ} (hN : 0 < N) : √N * ∫ u in Set.Ioi (0 : ℝ), u ^ 4 * exp (-(N / 2) * u ^ 2) = 3 * √(π / 2) / N ^ 2 := by
  have := gm_step hN 2
  rw [this, mul_left_comm, gm2 hN]; push_cast; field_simp; ring

lemma gm6 {N : ℝ} (hN : 0 < N) : √N * ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * exp (-(N / 2) * u ^ 2) = 15 * √(π / 2) / N ^ 3 := by
  have := gm_step hN 4
  rw [this, mul_left_comm, gm4 hN]; push_cast; field_simp; ring

/-- The part of a moment beyond `a`. -/
lemma gm_tail {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (r : ℕ) :
    ∫ u in Set.Ioi a, u ^ r * exp (-(N / 2) * u ^ 2) ≤ (1 / a ^ 2) * ∫ u in Set.Ioi (0 : ℝ), u ^ (r + 2) * exp (-(N / 2) * u ^ 2) := by
  have hs : Set.Ioi a ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi ha.le
  have i2 : IntegrableOn (fun u : ℝ => 1 / a ^ 2 * (u ^ (r + 2) * exp (-(N / 2) * u ^ 2))) (Set.Ioi 0) := (gm_int hN (r + 2)).const_mul (1 / a ^ 2)
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((gm_int hN r).mono_set hs) (i2.mono_set hs) measurableSet_Ioi fun u (hu : a < u) => ?_).trans
    (setIntegral_mono_set i2 ?_ (Eventually.of_forall hs))
  · have hu0 := ha.trans hu
    have : 1 ≤ 1 / a ^ 2 * u ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; gcongr
    calc _ = 1 * (u ^ r * exp (-(N / 2) * u ^ 2)) := (one_mul _).symm
      _ ≤ 1 / a ^ 2 * u ^ 2 * (u ^ r * exp (-(N / 2) * u ^ 2)) := by gcongr
      _ = _ := by ring
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
    simp only [Pi.zero_apply]; positivity

/-! ### Near zero -/

section near
variable {n : ℕ} (k : Fin n → ℝ) {u N S4 : ℝ} (h2 : ∑ i, k i ^ 2 = N) (h4 : ∑ i, k i ^ 4 = S4) (hu : ∀ i, |u * k i| ≤ 1)
include h2 h4 hu

lemma near_le : ∏ i, cos (u * k i) ≤ exp (-(N / 2) * u ^ 2) * exp (-(S4 * u ^ 4 / 12)) := by
  have hp := pi_gt_three
  calc _ ≤ ∏ i, exp (-(u * k i) ^ 2 / 2 - (u * k i) ^ 4 / 12) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => cos_le_quartic' ((hu i).trans (by linarith))
        have := abs_le.1 (hu i)
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    _ = _ := by
        rw [← exp_sum, ← exp_add, ← h2, ← h4]; congr 1
        rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_neg_distrib]
        simp only [mul_pow, ← mul_sum]; ring

lemma near_ge : exp (-(N / 2) * u ^ 2) * exp (-(S4 * u ^ 4 / 6)) ≤ ∏ i, cos (u * k i) := by
  calc _ = ∏ i, exp (-(u * k i) ^ 2 / 2 - (u * k i) ^ 4 / 6) := by
        rw [← exp_sum, ← exp_add, ← h2, ← h4]; congr 1
        rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_neg_distrib]
        simp only [mul_pow, ← mul_sum]; ring
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => cos_ge_quartic (hu i)

lemma near_diff_le : |∏ i, cos (u * k i) - exp (-(N / 2) * u ^ 2)| ≤ exp (-(N / 2) * u ^ 2) * (S4 * u ^ 4 / 6) := by
  have a1 := near_le k h2 h4 hu
  have a2 := near_ge k h2 h4 hu
  have hS : 0 ≤ S4 := by rw [← h4]; positivity
  have hG := exp_pos (-(N / 2) * u ^ 2)
  have a3 : exp (-(S4 * u ^ 4 / 12)) ≤ 1 := exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity)
  have a4 := add_one_le_exp (-(S4 * u ^ 4 / 6))
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left a4 hG.le]

lemma near_diff_ge : exp (-(N / 2) * u ^ 2) * (S4 * u ^ 4 / 12 - (S4 * u ^ 4) ^ 2 / 288) ≤ exp (-(N / 2) * u ^ 2) - ∏ i, cos (u * k i) := by
  have a1 := near_le k h2 h4 hu
  have hS : 0 ≤ S4 := by rw [← h4]; positivity
  have hG := exp_pos (-(N / 2) * u ^ 2)
  set y := S4 * u ^ 4 / 12 with hy
  have hy0 : 0 ≤ y := by positivity
  have a2 : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    have q := quadratic_le_exp_of_nonneg hy0
    have h3 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    calc (1 : ℝ) ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y ^ 2)]
      _ ≤ _ := by gcongr
  have a3 := mul_le_mul_of_nonneg_left a2 hG.le
  have : (S4 * u ^ 4) ^ 2 / 288 = y ^ 2 / 2 := by rw [hy]; ring
  rw [this]; nlinarith

end near

/-! ### The largest entry -/

variable {n : ℕ → ℕ}

lemma Lat.max_entry (L : Lat n) : ∀ᶠ m in atTop, ∃ q > 0, (∀ i, |L.kr m i| ≤ q) ∧ (∃ i, |L.kr m i| = q) ∧ 1 ≤ q ∧ q ^ 2 ≤ √(L.B * L.N m) := by
  filter_upwards [L.N_pos, L.four'] with m hN h4
  have hne : (Finset.univ : Finset (Fin (n m))).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : L.N m = 0 := by simp [Lat.N, h]
    linarith
  obtain ⟨i0, -, h0⟩ := Finset.exists_max_image Finset.univ (fun i => |L.kr m i|) hne
  have hq1 : 1 ≤ |L.kr m i0| := by
    by_contra h
    have hz : L.k m i0 = 0 := by
      have : |((L.k m i0 : ℤ) : ℝ)| < 1 := not_le.1 h
      rw [← Int.cast_abs] at this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    have : L.N m = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have := h0 i (Finset.mem_univ i)
      have h1 : |L.kr m i0| = 0 := by simp [Lat.kr, hz]
      rw [h1] at this
      rw [abs_nonpos_iff.1 this]; norm_num
    linarith
  refine ⟨|L.kr m i0|, by linarith, fun i => h0 i (Finset.mem_univ i), ⟨i0, rfl⟩, hq1, le_sqrt_of_sq_le ?_⟩
  rw [← pow_mul, Even.pow_abs (by decide)]
  exact (Finset.single_le_sum (f := fun i => L.kr m i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)).trans h4

/-- `√(B N) / N → 0` -/
lemma Lat.root_small (L : Lat n) (K : ℝ) : Tendsto (fun m => K * (√(L.B * L.N m) / L.N m)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp L.sqrtN_top).const_mul (K * √L.B)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [L.N_pos] with m hm
  have hs := sqrt_pos.2 hm
  simp only [Function.comp]
  rw [sqrt_mul L.B_pos.le]
  nth_rw 3 [← mul_self_sqrt hm.le]
  field_simp

lemma Lat.inv_small (L : Lat n) (K : ℝ) : Tendsto (fun m => K / L.N m) atTop (𝓝 0) := L.N_top.const_div_atTop K

end Halfspace

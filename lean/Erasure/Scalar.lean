import Erasure.Defs

/-! # Partial sums of the arcsine series (for (3.1), which is `G_series` in `Steps.lean`) -/
namespace Halfspace.Erasure
open Real Finset
noncomputable section

theorem aj_nonneg (j : ℕ) : 0 ≤ aj j := by unfold aj; positivity

theorem aj_one : aj 1 = 2 / π := by simp [aj, gam, k0_sq]

theorem aj_step (j : ℕ) : aj (j + 2) = aj j * (j : ℝ) ^ 2 / ((j + 1) * (j + 2)) := by
  have h : ((j + 2).factorial : ℝ) = (j + 2) * ((j + 1) * j.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h0 : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [aj, aj, gam, h]; field_simp

/-- The coefficient of `t ^ (2 i)` in the derivative. -/
def ec (i : ℕ) : ℝ := (2 * i + 1) * aj (2 * i + 1)

theorem ec_nonneg (i : ℕ) : 0 ≤ ec i := mul_nonneg (by positivity) (aj_nonneg _)

theorem ec_zero : ec 0 = 2 / π := by simp [ec, aj_one]

theorem ec_step (i : ℕ) : (2 * i + 2) * ec (i + 1) = (2 * i + 1) * ec i := by
  rw [ec, ec, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, aj_step]; push_cast; field_simp; ring

theorem ec_le (i : ℕ) : ec i ≤ 2 / π := by
  induction i with
  | zero => exact ec_zero.le
  | succ i ih =>
    have h := ec_step i
    have h0 := ec_nonneg i
    have h1 := ec_nonneg (i + 1)
    have : ec (i + 1) ≤ ec i := by
      by_contra hc; push Not at hc
      have : (2 * (i : ℝ) + 1) * ec i ≤ (2 * i + 1) * ec (i + 1) := by gcongr
      nlinarith
    linarith

/-- The partial sum, up to the level `2 M + 1`. -/
def ser (M : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range (M + 1), aj (2 * i + 1) * t ^ (2 * i + 1)

/-- Its derivative. -/
def dser (M : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range (M + 1), ec i * t ^ (2 * i)

theorem hasDerivAt_ser (M : ℕ) (t : ℝ) : HasDerivAt (ser M) (dser M t) t := by
  unfold ser dser
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (hasDerivAt_pow (2 * i + 1) t).const_mul (aj (2 * i + 1)) using 1
  rw [ec]; push_cast; ring

theorem dser_ode (M : ℕ) (t : ℝ) : ∃ D, HasDerivAt (dser M) D t ∧ (1 - t ^ 2) * D = t * dser M t - (2 * M + 1) * ec M * t ^ (2 * M + 1) := by
  induction M with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · have : dser 0 = fun _ => ec 0 := by funext t; simp [dser]
      rw [this]; exact hasDerivAt_const _ _
    · simp [dser]; ring
  | succ M ih =>
    obtain ⟨D, hD, hE⟩ := ih
    have e : dser (M + 1) = fun t => dser M t + ec (M + 1) * t ^ (2 * (M + 1)) := by
      funext t; rw [dser, sum_range_succ]; rfl
    refine ⟨D + ec (M + 1) * ((2 * M + 2) * t ^ (2 * M + 1)), ?_, ?_⟩
    · rw [e]; refine hD.fun_add ?_
      convert (hasDerivAt_pow (2 * (M + 1)) t).const_mul (ec (M + 1)) using 1
      push_cast; rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega]; ring
    · rw [e]; simp only; rw [mul_add, hE]
      have h := ec_step M
      push_cast
      have h1 : (1 - t ^ 2) * (ec (M + 1) * ((2 * M + 2) * t ^ (2 * M + 1))) = (1 - t ^ 2) * t ^ (2 * M + 1) * ((2 * M + 2) * ec (M + 1)) := by ring
      rw [h1]
      linear_combination (t ^ (2 * M + 1)) * h

theorem dser_nonneg (M : ℕ) {t : ℝ} : 0 ≤ dser M t :=
  sum_nonneg fun i _ => mul_nonneg (ec_nonneg i) (by rw [pow_mul]; positivity)

theorem dser_zero (M : ℕ) : dser M 0 = 2 / π := by
  rw [dser, sum_range_succ', sum_eq_zero fun i _ => by simp]; simp [ec_zero]

/-- The partial sums of the derivative are at most `(2/π) / √(1 - t²)`. -/
theorem dser_le (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : dser M t ≤ 2 / π * (1 / √(1 - t ^ 2)) := by
  have hp : 0 < 1 - t ^ 2 := by nlinarith
  have key : AntitoneOn (fun t => dser M t ^ 2 * (1 - t ^ 2)) (Set.Icc 0 1) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => dser M t ^ 2 * (1 - t ^ 2)) (-(2 * dser M t * ((2 * M + 1) * ec M * t ^ (2 * M + 1)))) t := fun t => by
      obtain ⟨D, hD, hE⟩ := dser_ode M t
      convert (hD.fun_pow 2).fun_mul (((hasDerivAt_pow 2 t).const_sub 1)) using 1
      push_cast; simp only [pow_one]
      linear_combination (-(2 * dser M t)) * hE
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv, neg_nonpos]
    have := dser_nonneg M (t := t); have := ec_nonneg M; have := ht.1.le
    positivity
  have h := key ⟨le_rfl, zero_le_one⟩ ⟨h0, h1.le⟩ h0
  simp only [dser_zero] at h
  rw [mul_one_div, le_div_iff₀ (sqrt_pos.2 hp)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt hp.le]; linarith

/-- They miss it by at most `(2/π) t ^ (2 M + 2) / (1 - t²)`. -/
theorem le_dser (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    2 / π * (1 / √(1 - t ^ 2)) ≤ dser M t + 2 / π * (t ^ (2 * M + 2) / (1 - t ^ 2)) := by
  have hp : 0 < 1 - t ^ 2 := by nlinarith
  set R : ℝ → ℝ := fun t => dser M t + 2 / π * (t ^ (2 * M + 2) / (1 - t ^ 2)) with hR
  have hd : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ D, HasDerivAt (fun t => R t ^ 2 * (1 - t ^ 2)) D t ∧ 0 ≤ D := fun t h0 h1 => by
    have hp : 0 < 1 - t ^ 2 := by nlinarith
    obtain ⟨D, hD, hE⟩ := dser_ode M t
    have h2 := (((hasDerivAt_pow (2 * M + 2) t).fun_div ((hasDerivAt_pow 2 t).const_sub 1) hp.ne').const_mul (2 / π))
    have h3 := ((hD.fun_add h2).fun_pow 2).fun_mul ((hasDerivAt_pow 2 t).const_sub 1)
    refine ⟨_, h3, ?_⟩
    push_cast; simp only [pow_one]
    have hRn : 0 ≤ R t := add_nonneg (dser_nonneg M) (by positivity)
    change 0 ≤ 2 * R t * _ * (1 - t ^ 2) + R t ^ 2 * _
    have e1 : (1 - t ^ 2) * (D + 2 / π * (((2 * M + 2) * t ^ (2 * M + 1) * (1 - t ^ 2) - t ^ (2 * M + 2) * (-(2 * t))) / (1 - t ^ 2) ^ 2)) - t * R t
        = 2 / π * ((2 * M + 2) * t ^ (2 * M + 1)) - (2 * M + 1) * ec M * t ^ (2 * M + 1) + 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2)) := by
      rw [mul_add, hE, hR]; field_simp; ring
    have h4 : (2 * M + 1) * ec M * t ^ (2 * M + 1) ≤ 2 / π * ((2 * M + 2) * t ^ (2 * M + 1)) := by
      calc _ ≤ (2 * M + 1) * (2 / π) * t ^ (2 * M + 1) := by gcongr; exact ec_le M
        _ ≤ (2 * M + 2) * (2 / π) * t ^ (2 * M + 1) := by gcongr; norm_num
        _ = _ := by ring
    have h5 : 0 ≤ 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2)) := by positivity
    have h6 := mul_nonneg (mul_nonneg zero_le_two hRn) (by rw [e1]; linarith : 0 ≤ (1 - t ^ 2) * (D + 2 / π * (((2 * M + 2) * t ^ (2 * M + 1) * (1 - t ^ 2) - t ^ (2 * M + 2) * (-(2 * t))) / (1 - t ^ 2) ^ 2)) - t * R t)
    refine h6.trans (le_of_eq ?_); ring
  have key : MonotoneOn (fun t => R t ^ 2 * (1 - t ^ 2)) (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨D, h, -⟩ := hd t ht.1 ht.2; exact h.continuousAt.continuousWithinAt
    · rw [interior_Ico] at ht; obtain ⟨D, h, -⟩ := hd t ht.1.le ht.2; exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at ht; obtain ⟨D, h, h'⟩ := hd t ht.1.le ht.2; rw [h.deriv]; exact h'
  have h := key ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  have e0 : R 0 = 2 / π := by simp [hR, dser_zero]
  simp only [e0] at h
  change _ ≤ R t
  rw [mul_one_div, div_le_iff₀ (sqrt_pos.2 hp)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (add_nonneg (dser_nonneg M) (by positivity)) (sqrt_nonneg _))
  rw [mul_pow, sq_sqrt hp.le]; linarith

theorem ser_zero (M : ℕ) : ser M 0 = 0 := sum_eq_zero fun i _ => by simp

/-- The partial sums are below. -/
theorem ser_le (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ser M t ≤ G t := by
  have key : MonotoneOn (fun t => G t - ser M t) (Set.Icc 0 1) := by
    have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => G t - ser M t) (2 / π * (1 / √(1 - t ^ 2)) - dser M t) t := fun t ht =>
      ((hasDerivAt_arcsin (by linarith [ht.1]) ht.2.ne).const_mul (2 / π)).fun_sub (hasDerivAt_ser M t)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ (fun t ht => ?_) fun t ht => ?_
    · refine ContinuousOn.sub (continuousOn_const.mul continuous_arcsin.continuousOn) fun t _ => (hasDerivAt_ser M t).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hd t ht).deriv]; linarith [dser_le M ht.1.le ht.2]
  have h := key ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  simp only [ser_zero, G, arcsin_zero, mul_zero, sub_zero] at h
  rw [G]; linarith

/-- The error of the partial sums. -/
theorem le_ser (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : G t ≤ ser M t + 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2)) := by
  have hd : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ D, HasDerivAt (fun t => ser M t + 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2)) - G t) D t ∧ 0 ≤ D := fun t h0 h1 => by
    have hp : 0 < 1 - t ^ 2 := by nlinarith
    have h2 := (((hasDerivAt_pow (2 * M + 3) t).fun_div ((hasDerivAt_pow 2 t).const_sub 1) hp.ne').const_mul (2 / π))
    have h3 := ((hasDerivAt_ser M t).fun_add h2).fun_sub ((hasDerivAt_arcsin (by linarith) h1.ne).const_mul (2 / π))
    refine ⟨_, h3, ?_⟩
    have h4 := le_dser M h0 h1
    push_cast; simp only [pow_one]
    have h5 : t ^ (2 * M + 2) / (1 - t ^ 2) ≤ ((2 * M + 3) * t ^ (2 * M + 2) * (1 - t ^ 2) - t ^ (2 * M + 3) * (-(2 * t))) / (1 - t ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ hp (by positivity)]
      have h6 : 0 ≤ t ^ (2 * M + 2) := by positivity
      have h7 : 0 ≤ t ^ (2 * M + 3) * (2 * t) := by positivity
      have h8 : 0 ≤ (M : ℝ) := by positivity
      have h9 : 0 ≤ t ^ (2 * M + 2) * (1 - t ^ 2) * (1 - t ^ 2) := by positivity
      nlinarith [mul_nonneg h8 h9, mul_nonneg h7 hp.le]
    have h6 : 2 / π * (t ^ (2 * M + 2) / (1 - t ^ 2)) ≤ 2 / π * (((2 * M + 3) * t ^ (2 * M + 2) * (1 - t ^ 2) - t ^ (2 * M + 3) * (-(2 * t))) / (1 - t ^ 2) ^ 2) := by
      gcongr
    linarith
  have key : MonotoneOn (fun t => ser M t + 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2)) - G t) (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨D, h, -⟩ := hd t ht.1 ht.2; exact h.continuousAt.continuousWithinAt
    · rw [interior_Ico] at ht; obtain ⟨D, h, -⟩ := hd t ht.1.le ht.2; exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at ht; obtain ⟨D, h, h'⟩ := hd t ht.1.le ht.2; rw [h.deriv]; exact h'
  have h := key ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  simp [ser_zero, G] at h
  rw [G]; linarith

end
end Halfspace.Erasure

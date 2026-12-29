import Wide.StarErr
import Common.NormF.Int

/-! # The third error, `k (φ - N) |A|`, in four ranges of the angle `u = t √b` (end of Section 7) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section

/-- `g(s) = (2 s)^(3/2) e^(-.92 s)`. -/
def gS (s : ℝ) : ℝ := √((2 * s) ^ 3) * exp (-(23 / 25 * s))

theorem gS_nn (s : ℝ) : 0 ≤ gS s := by unfold gS; positivity

theorem gS_sq {s : ℝ} (hs : 0 ≤ s) : gS s ^ 2 = 8 * s ^ 3 * exp (-(46 / 25 * s)) := by
  rw [gS, mul_pow, sq_sqrt (by positivity), ← exp_natCast_mul]; congr 1
  · ring
  · congr 1; push_cast; ring

/-- `s ^ m e^(-1.84 s)` decreases from `m / 1.84`. -/
theorem pow_exp_anti (m : ℕ) {s0 s : ℝ} (h0 : 0 < s0) (hm : m / s0 ≤ 46 / 25) (h : s0 ≤ s) : s ^ m * exp (-(46 / 25 * s)) ≤ s0 ^ m * exp (-(46 / 25 * s0)) := by
  have h1 : (s / s0) ^ m ≤ exp (46 / 25 * (s - s0)) := by
    have h2 := add_one_le_exp (s / s0 - 1)
    have h3 : 0 ≤ s / s0 := div_nonneg (h0.le.trans h) h0.le
    calc _ ≤ exp (s / s0 - 1) ^ m := by gcongr; linarith
      _ = exp (m / s0 * (s - s0)) := by rw [← exp_natCast_mul]; congr 1; field_simp
      _ ≤ _ := by gcongr
  have h2 : s ^ m = s0 ^ m * (s / s0) ^ m := by rw [← mul_pow]; congr 1; field_simp
  rw [h2]
  calc _ ≤ s0 ^ m * exp (46 / 25 * (s - s0)) * exp (-(46 / 25 * s)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

theorem gS_anti {s0 s : ℝ} (h0 : 75 / 46 ≤ s0) (h : s0 ≤ s) : gS s ≤ gS s0 := by
  have h1 : 0 < s0 := by linarith
  refine le_of_sq_le_sq ?_ (gS_nn _)
  rw [gS_sq h1.le, gS_sq (h1.le.trans h)]
  have := pow_exp_anti 3 h1 (by rw [div_le_iff₀ h1]; push_cast; linarith) h
  linarith

theorem exp_neg_lo3 {x : ℝ} (hx : 0 ≤ x) : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  have k := mono0 (f := fun y => 1 - exp y * (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (f' := fun y => y ^ 3 * exp y / 6) (fun y => by
    refine ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_exp y).mul ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)))).congr_deriv ?_
    simp only [id, Pi.add_apply, Pi.sub_apply]; push_cast; ring) (by simp) (fun y hy => by positivity) hx
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith

/-- A Gaussian majorant that decreases. -/
theorem gS_le {s : ℝ} (hs : 0 ≤ s) : gS s ≤ 2.03 * ((1 + 3 / 5 * s) * exp (-(3 / 5 * s))) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [gS_sq hs, mul_pow, mul_pow, ← exp_natCast_mul]
  have h1 : 8 * s ^ 3 ≤ 2.03 ^ 2 * (1 + 3 / 5 * s) ^ 2 * exp (16 / 25 * s) := by
    set d := 16 / 25 * s - 31 / 20 with hd
    have h2 : 1 + d + d ^ 2 / 2 + d ^ 3 / 6 ≤ exp d := by
      have key : ∀ d : ℝ, 0 ≤ d → 1 + d + d ^ 2 / 2 + d ^ 3 / 6 ≤ exp d := fun d hd => by
        have := sum_le_exp_of_nonneg hd 4
        simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
        push_cast at this; linarith
      rcases le_total 0 d with h | h
      · exact key d h
      · have := exp_neg_lo3 (x := -d) (by linarith)
        rw [neg_neg] at this; linarith
    have h3 : (4.711 : ℝ) ≤ exp (31 / 20) := by
      have := sum_le_exp_of_nonneg (x := 31 / 20) (by norm_num) 10
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
      refine le_trans ?_ this; norm_num
    have h4 : exp (16 / 25 * s) = exp (31 / 20) * exp d := by rw [← exp_add]; congr 1; rw [hd]; ring
    have h5 : 4.711 * (1 + d + d ^ 2 / 2 + d ^ 3 / 6) ≤ exp (16 / 25 * s) := by
      rw [h4]; refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2.03 ^ 2 * (1 + 3 / 5 * s) ^ 2)
    refine le_trans ?_ h6
    rw [← sub_nonneg]
    rcases le_total s 2 with a | a
    · refine (pD1 hs a).trans (le_of_eq ?_); rw [hd]; ring
    rcases le_total s 3 with b | b
    · refine (pD2 a b).trans (le_of_eq ?_); rw [hd]; ring
    rcases le_total s 4 with c | c
    · refine (pD3 b c).trans (le_of_eq ?_); rw [hd]; ring
    rcases le_total s 8 with e | e
    · refine (pD4 c e).trans (le_of_eq ?_); rw [hd]; ring
    · refine (pD5 e).trans (le_of_eq ?_); rw [hd]; ring
  calc _ ≤ 2.03 ^ 2 * (1 + 3 / 5 * s) ^ 2 * exp (16 / 25 * s) * exp (-(46 / 25 * s)) := by gcongr
    _ = 2.03 ^ 2 * (1 + 3 / 5 * s) ^ 2 * (exp (16 / 25 * s) * exp (-(46 / 25 * s))) := by ring
    _ = _ := by rw [← exp_add, mul_assoc]; congr 3; push_cast; ring

theorem maj_anti {s0 s : ℝ} (h0 : 0 ≤ s0) (h : s0 ≤ s) : (1 + 3 / 5 * s) * exp (-(3 / 5 * s)) ≤ (1 + 3 / 5 * s0) * exp (-(3 / 5 * s0)) := by
  have h1 := add_one_le_exp (3 / 5 * (s - s0))
  have h2 : 1 + 3 / 5 * s ≤ (1 + 3 / 5 * s0) * exp (3 / 5 * (s - s0)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by linarith)); nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  calc _ ≤ (1 + 3 / 5 * s0) * exp (3 / 5 * (s - s0)) * exp (-(3 / 5 * s)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- The middle angles: `g(μ) ≤ c √b` for `μ ≥ h / b`. -/
theorem gS_mid {h c b s : ℝ} (hh : 6 / 5 ≤ h) (hc : 0 ≤ c) (hb : 0 < b) (hb1 : b ≤ 0.18) (hs : h / b ≤ s)
    (hn : 8 / h * (h / 0.18) ^ 4 * exp (-(46 / 25 * (h / 0.18))) ≤ c ^ 2) : gS s ≤ c * √b := by
  have h0 : 0 < h := by linarith
  have s0 : 0 < s := (by positivity : 0 < h / b).trans_le hs
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [gS_sq s0.le, mul_pow, sq_sqrt hb.le]
  have h1 : 1 ≤ b * s / h := by rw [le_div_iff₀ h0, one_mul]; rw [div_le_iff₀ hb] at hs; linarith
  have h2 : h / 0.18 ≤ s := (by gcongr : h / 0.18 ≤ h / b).trans hs
  have h3 := pow_exp_anti 4 (by positivity : 0 < h / 0.18) (by rw [div_le_iff₀ (by positivity)]; push_cast; rw [← sub_nonneg]; norm_num; linarith) h2
  set E := exp (-(46 / 25 * s))
  have E0 : 0 < E := exp_pos _
  calc 8 * s ^ 3 * E = 8 * s ^ 3 * E * 1 := by ring
    _ ≤ 8 * s ^ 3 * E * (b * s / h) := by gcongr
    _ = 8 / h * b * (s ^ 4 * E) := by ring
    _ ≤ 8 / h * b * ((h / 0.18) ^ 4 * exp (-(46 / 25 * (h / 0.18)))) := by gcongr
    _ = b * (8 / h * (h / 0.18) ^ 4 * exp (-(46 / 25 * (h / 0.18)))) := by ring
    _ ≤ b * c ^ 2 := by gcongr
    _ = _ := by ring

theorem mid1 : 8 / 1.4 * (1.4 / 0.18) ^ 4 * exp (-(46 / 25 * (1.4 / 0.18))) ≤ (0.1135 : ℝ) ^ 2 := by
  have h1 : exp (-(46 / 25 * (1.4 / 0.18)) : ℝ) = exp (-(14 / 45)) * (exp 1 ^ 14)⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg, ← exp_add]; congr 1; norm_num
  have h2 : (exp 1 ^ 14)⁻¹ ≤ (2.7182818283 ^ 14 : ℝ)⁻¹ := by gcongr; exact exp_one_gt_d9.le
  have h3 : exp (-(14 / 45) : ℝ) ≤ 0.735 := exp_neg_le 64 (x := 14 / 45) (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [h1]
  calc _ ≤ 8 / 1.4 * (1.4 / 0.18) ^ 4 * ((0.735 : ℝ) * (2.7182818283 ^ 14 : ℝ)⁻¹) := by gcongr
    _ ≤ _ := by norm_num

theorem mid2 : 8 / 1.2 * (1.2 / 0.18) ^ 4 * exp (-(46 / 25 * (1.2 / 0.18))) ≤ (0.25 : ℝ) ^ 2 := by
  have h1 : exp (-(46 / 25 * (1.2 / 0.18)) : ℝ) = exp (-(4 / 15)) * (exp 1 ^ 12)⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg, ← exp_add]; congr 1; norm_num
  have h2 : (exp 1 ^ 12)⁻¹ ≤ (2.7182818283 ^ 12 : ℝ)⁻¹ := by gcongr; exact exp_one_gt_d9.le
  have h3 : exp (-(4 / 15) : ℝ) ≤ 0.767 := exp_neg_le 64 (x := 4 / 15) (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [h1]
  calc _ ≤ 8 / 1.2 * (1.2 / 0.18) ^ 4 * ((0.767 : ℝ) * (2.7182818283 ^ 12 : ℝ)⁻¹) := by gcongr
    _ ≤ _ := by norm_num

/-! ## `1 - e^(-x)` -/

theorem one_sub_exp_le {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : 1 - exp (-x) ≤ x * exp (-(x / 3)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = x / 3 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by linarith
  have h3 := exp_bound' y0 (by linarith) (n := 3) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h3
  push_cast at h3
  have h4 := exp_neg_lo3 (x := 2 * y) (by linarith)
  have h5 : exp y - exp (-(2 * y)) ≤ 3 * y := by
    have : 0 ≤ y ^ 2 * (3 / 2 - 14 / 9 * y) := mul_nonneg (sq_nonneg y) (by linarith)
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (exp_pos (-y)).le
  rw [sub_mul, ← exp_add, ← exp_add, show y + -y = 0 by ring, exp_zero, show -(2 * y) + -y = -x by rw [hy]; ring, show 3 * y = x by rw [hy]; ring] at h6
  rw [← hy]; exact h6

theorem one_sub_exp_sqrt {x : ℝ} (h0 : 0 ≤ x) : 1 - exp (-x) ≤ √(x / 2) := by
  refine le_sqrt_of_sq_le ?_
  have h1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have := sq_exp_le h0
  linarith

end
end Halfspace.Erasure.Wide

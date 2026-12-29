import Common.Main

/-! # The constants of the row `p ≤ 1/200` -/
namespace Halfspace.Erasure.OP
open Real
noncomputable section

/-- The row `p ≤ 1/200`. -/
def row : Consts where
  p0 := 1 / 200
  b0 := 1 / 10
  ca := 1
  cs := 3 / 100
  cA := 3 / 5
  w1 := 1
  w := 11 / 10
  cL := 1 / 4
  xB := 16 / 5
  xD := 31 / 10
  yb := 43 / 10
  yD := 17 / 5

theorem row_cutoff (p b : ℝ) (hp : 0 < p) (hp0 : p ≤ 1 / 200) (hb : b ≤ 5 / 2)
    (h : 2 / π * (1 + p / 6) - p ≤ (1 - p) * (k0 - (k0 * (3 / 100) - 1 * p) / 2 * b) ^ 2) : b ≤ 1 / 10 := by
  by_contra hc; push Not at hc
  have hk := k0_gt
  have hk2 := k0_lt
  have hK2 : k0 ^ 2 = 2 / π := k0_sq
  set t := (k0 * (3 / 100) - 1 * p) / 2 * b with ht
  have hc0 : 0.0093 + (0.005 - p) / 2 ≤ (k0 * (3 / 100) - 1 * p) / 2 := by linarith
  have hs : 0.00093 + (0.005 - p) / 20 ≤ t := by
    calc _ = (0.0093 + (0.005 - p) / 2) * (1 / 10) := by ring
      _ ≤ (k0 * (3 / 100) - 1 * p) / 2 * b := by gcongr; linarith
  have ht1 : t ≤ 0.03 := by
    calc t ≤ 0.012 * (5 / 2) := by rw [ht]; gcongr; linarith
      _ = _ := by norm_num
  set s := 0.00093 + (0.005 - p) / 20 with hs'
  have h1 : (k0 - t) ^ 2 ≤ (k0 - s) ^ 2 := by gcongr; linarith
  have h2 : (k0 - s) ^ 2 ≤ k0 ^ 2 - 2 * 0.7978 * s + s ^ 2 := by nlinarith
  have hs2 : s ^ 2 ≤ 0.0012 * s := by nlinarith
  have h3 : (1 - p) * (k0 - t) ^ 2 ≤ (1 - p) * (k0 ^ 2 - 1.594 * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hK2] at h3
  have h4 := mul_lt_mul_of_pos_right K_gt hp
  have h5 : 2 / π * (1 + p / 6) - p - (1 - p) * (2 / π - 1.594 * s) = 7 / 6 * (2 / π * p) - p + 1.594 * s - 1.594 * (p * s) := by ring
  have hs0 : 0 ≤ s := by linarith
  have h6 : p * s ≤ 0.005 * s := mul_le_mul_of_nonneg_right (by linarith) hs0
  linarith

theorem row_final (p d b α β γ : ℝ) (hd : 0 < d) (hp : p = d ^ 2) (hp0 : p ≤ 1 / 200) (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hb : b = α ^ 2) (hb0 : b ≤ 1 / 10) :
    -(2 / π * (3 / 100)) * b - 3 / 5 * (β ^ 2 + γ ^ 2) + p * (k0 * 1 + 11 / 10) * b + (1 + 1) * p ^ 2 * b + 7 / 20 * β * (7 / 20 * γ + 3 / 100 * k0 * b)
      + p * ((16 / 5 * (d * α) + 31 / 10 * β) * (43 / 10 * α + 17 / 5 * γ)) < 0 := by
  have hd1 : d ≤ 0.07072 := by
    refine le_of_sq_le_sq ?_ (by norm_num); rw [← hp]; norm_num; linarith
  have hpp : 0 < p := by rw [hp]; positivity
  have hα1 : α ≤ 0.3163 := by
    refine le_of_sq_le_sq ?_ (by norm_num); rw [← hb]; norm_num; linarith
  have hK := K_gt
  have hk := k0_lt
  have hk0 := k0_pos
  have a2 : 0 < α ^ 2 := by positivity
  have ab : 0 ≤ α * β := by positivity
  have ag : 0 ≤ α * γ := by positivity
  have bg : 2 * (β * γ) ≤ β ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg (β - γ)]
  have t1 : 2 / π * (3 / 100) * b ≥ 0.019098 * α ^ 2 := by rw [hb]; have := mul_lt_mul_of_pos_right hK a2; linarith
  have t2 : p * (k0 * 1 + 11 / 10) * b ≤ 0.00949 * α ^ 2 := by
    rw [hb]; refine mul_le_mul_of_nonneg_right ?_ a2.le
    calc p * (k0 * 1 + 11 / 10) ≤ 1 / 200 * (0.798 * 1 + 11 / 10) := by gcongr
      _ ≤ 0.00949 := by norm_num
  have t3 : (1 + 1) * p ^ 2 * b ≤ 0.00005 * α ^ 2 := by
    rw [hb]; refine mul_le_mul_of_nonneg_right ?_ a2.le
    calc (1 + 1) * p ^ 2 ≤ (1 + 1) * (1 / 200) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have t4 : 7 / 20 * β * (3 / 100 * k0 * b) ≤ 0.00266 * (α * β) := by
    calc 7 / 20 * β * (3 / 100 * k0 * b) = 7 / 20 * (3 / 100) * k0 * α * (α * β) := by rw [hb]; ring
      _ ≤ 7 / 20 * (3 / 100) * 0.798 * 0.3163 * (α * β) := by gcongr
      _ ≤ _ := by refine mul_le_mul_of_nonneg_right ?_ ab; norm_num
  have t5 : p * ((16 / 5 * (d * α) + 31 / 10 * β) * (43 / 10 * α + 17 / 5 * γ)) ≤
      1 / 200 * ((16 / 5 * (0.07072 * α) + 31 / 10 * β) * (43 / 10 * α + 17 / 5 * γ)) := by gcongr
  have e1 : 0.0701 * (α * β) ≤ 0.51 * β ^ 2 + 0.0025 * α ^ 2 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.51) (sq_nonneg (β - 0.0688 * α)), a2]
  have e2 : 0.0046 * (α * γ) ≤ 0.05 * γ ^ 2 + 0.0002 * α ^ 2 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.05) (sq_nonneg (γ - 0.046 * α)), a2]
  linarith [sq_nonneg β, sq_nonneg γ]

theorem numbers : Numbers row (7 / 20) (69 / 10000) where
  p0_pos := by norm_num [row]
  p0_le := by norm_num [row]
  ca_nn := by norm_num [row]
  cs_nn := by norm_num [row]
  cA_le := by norm_num [row]
  cL_nn := by norm_num [row]
  xB_nn := by norm_num [row]
  xD_nn := by norm_num [row]
  yb_nn := by norm_num [row]
  yD_nn := by norm_num [row]
  e_nn := by norm_num
  δ_nn := by norm_num
  cutoff := fun p b h0 h1 _ h3 h4 => row_cutoff p b h0 h1 h3 h4
  deficit := by norm_num [row]
  linear := by
    have : √(69 / 10000 : ℝ) ≤ 1 / 10 := by rw [sqrt_le_left (by norm_num)]; norm_num
    norm_num [row] at *; linarith
  final := fun p d b α β γ h0 h1 h2 h3 h4 h5 h6 h7 => row_final p d b α β γ h0 h1 h2 h3 h4 h5 h6 h7

/-- The first milestone: the odd theorem for `p ≤ 1/200`, from the steps. -/
theorem odd_200 (S : Steps row) : ErasureStatement.oddFamily (1 / 200) := odd_of numbers S

end
end Halfspace.Erasure.OP

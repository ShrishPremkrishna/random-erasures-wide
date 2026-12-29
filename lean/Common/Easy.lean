import Common.Row200
import Erasure.Scalar.All

/-! # The steps that need only small changes of the first package: the mean on the cube and the collision bound -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ}

/-- The mean on the cube and the collision bound for `d ^ 2 ≤ 1/100`. -/
theorem le_J100 {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {d : ℝ} (h0 : 0 < d) (h1 : d ^ 2 ≤ 1 / 100) : G d - d ^ 3 * B4 v ≤ J v d := by
  have hd1 : d < 1 := by nlinarith
  have hB := B4_nonneg v
  have hnB := B4_pos hv
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hv
    · exact h
  -- the collisions
  set u : ℕ → ℝ := fun i => aj (2 * i + 3) * (((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) - 1) / 2) * d ^ (2 * i + 3) with hu
  have hcol : ∑ i ∈ range n, u i ≤ 0.4 * d ^ 3 := by
    refine (sum_geo (r := 4 * d ^ 2) (fun i => ?_) (by positivity) (by linarith) (fun i => ?_) n).trans ?_
    · refine mul_nonneg (mul_nonneg (aj_nonneg _) ?_) (by positivity)
      push_cast; have : (0 : ℝ) ≤ i := by positivity
      nlinarith
    · have h2 : u (i + 1) = aj (2 * i + 3) * d ^ (2 * i + 3) * d ^ 2 * (((2 * i + 3 : ℕ) : ℝ) ^ 2 / 2) := by
        rw [hu]; simp only
        rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by ring, aj_step]; push_cast; field_simp; ring
      have h3 : 4 * d ^ 2 * u i = aj (2 * i + 3) * d ^ (2 * i + 3) * d ^ 2 * (2 * (((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) - 1))) := by
        rw [hu]; ring
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (aj_nonneg _) (by positivity)) (by positivity))
      push_cast; have : (0 : ℝ) ≤ i := by positivity
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      have : u 0 = 2 / π / 2 * d ^ 3 := by rw [hu]; simp only [mul_zero, zero_add]; rw [aj_three]; push_cast; ring
      rw [this]
      have hd3 : 0 < d ^ 3 := by positivity
      nlinarith [K_lt]
  -- the tail
  have htail : 2 / π * (d ^ (2 * n + 3) / (1 - d ^ 2)) ≤ 0.5 * d ^ 3 * B4 v := by
    have h2 : d ^ (2 * n) * (2 * n) ≤ 1 := by
      have h3 : (d ^ 2) ^ n ≤ (1 / 100) ^ n := by gcongr
      have h4 : (2 * n : ℝ) ≤ 100 ^ n := by
        have := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) n
        have hn' : (0 : ℝ) ≤ n := by positivity
        norm_num at this; nlinarith
      rw [pow_mul]
      calc _ ≤ (1 / 100 : ℝ) ^ n * 100 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have h5 : d ^ (2 * n) ≤ B4 v / 2 := by
      have h6 : d ^ (2 * n) * (2 * n) ≤ n * B4 v := h2.trans hnB
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith), pow_add]
    have hd3 : 0 < d ^ 3 := by positivity
    have hK := K_lt
    have h7 : 2 / π * (d ^ (2 * n) * d ^ 3) ≤ 0.63664 * (B4 v / 2 * d ^ 3) := by gcongr
    nlinarith [mul_nonneg hd3.le hB]
  have hJ : J v d = ∑ j ∈ range (2 * (n + 1)), d ^ j * Hlev v j := sum_Hc v fun j => d ^ j
  have hlow : ser n d - B4 v * ∑ i ∈ range n, u i ≤ J v d := by
    have e1 : ∑ i ∈ range n, u i = ∑ j ∈ range (2 * (n + 1)), aj j * ((j : ℝ) * (j - 1) / 2) * d ^ j := by
      rw [sum_odd (fun j hj => by rw [aj_even hj]; ring), sum_range_succ']; simp [hu]
      exact sum_congr rfl fun i _ => by rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]; ring
    rw [hJ, e1, ← sum_aj, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    calc _ = d ^ j * (aj j * (1 - (j : ℝ) * (j - 1) / 2 * B4 v)) := by ring
      _ ≤ _ := by gcongr; exact le_Hlev hv j
  have h8 := le_ser n h0.le hd1
  have h9 : B4 v * ∑ i ∈ range n, u i ≤ B4 v * (0.4 * d ^ 3) := by gcongr
  have h10 : 0 ≤ d ^ 3 * B4 v := by positivity
  linarith

theorem collision : Collision row := fun _ _ _ hv h0 h1 => le_J100 hv h0 (h1.trans (by norm_num [row]))

theorem mean : Mean row := fun n v hv => by
  have := (abs_le.1 (Scalar.interfaces.absMean n v hv.unit)).2
  simp only [row]; linarith

end
end Halfspace.Erasure.OP

import Wide.Core

/-!
# The numbers of the two theorems
-/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section

theorem k0_lt' : k0 ≤ 0.79789 := by
  rw [k0, sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]; linarith [pi_gt_d6]

theorem K_gt' : 0.636619 < 2 / π := by rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d6]

/-- `x + y ≥ 1.5787`, then `y ≥ .7274`, `y ≥ .74539`. -/
def rO : Rounds where
  S := 1.5787
  q0 := 0.4
  sA := 0.125
  CA := 0.427
  sB := 0.0946
  CB := 0.3744
  yA := 0.7274
  yB := 0.74539

/-- `x + y ≥ 1.5221`, then `y ≥ .7066`, `y ≥ .7103`. -/
def rB : Rounds where
  S := 1.5221
  q0 := 0.393
  sA := 0.051
  CA := 0.345
  sB := 0.0401
  CB := 0.345
  yA := 0.7066
  yB := 0.7103

theorem numO : Numbers rowO rO 0.79789 [O1, O2] O3 where
  k1_ge := k0_lt'
  p0_pos := by norm_num [rowO]
  p0_le := by norm_num [rowO]
  cs_nn := by norm_num [rowO]
  c12_nn := by norm_num [rowO]
  ε_nn := by norm_num [rowO]
  first p h0 h1 := by
    have h1 : p ≤ 1 / 20 := h1
    have e : ee rowO p = p := by simp [ee, rowO]
    have hK := K_gt'
    have h2 : (0.636619 : ℝ) ^ 2 ≤ (2 / π * (1 + p / 6)) ^ 2 := by
      refine pow_le_pow_left₀ (by norm_num) (hK.le.trans (le_mul_of_one_le_right (by linarith) (by linarith))) 2
    have h3 : p ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    rw [e]; norm_num [rO] at *; linarith
  sum p h0 h1 := by
    have h1 : p ≤ 1 / 20 := h1
    have e : ee rowO p = p := by simp [ee, rowO]
    have h2 : 0.636619 * (1 + p / 6) ≤ 2 / π * (1 + p / 6) := mul_le_mul_of_nonneg_right K_gt'.le (by linarith)
    rw [e]; norm_num [rO] at *; linarith
  q0_pos := by norm_num [rO]
  hA := by norm_num [rO, rowO]
  CA_nn := by norm_num [rO]
  yA := by norm_num [rO]
  yA_pos := by norm_num [rO]
  hB := by norm_num [rO, rowO]
  CB_nn := by norm_num [rO]
  yB := by norm_num [rO]
  yB_pos := by norm_num [rO]
  hmb := by norm_num [rO, rowO]
  cm := by
    have : (0.9746 : ℝ) ≤ √(1 - rowO.p0) := le_sqrt_of_sq_le (by norm_num [rowO])
    have := mul_le_mul_of_nonneg_left this (by norm_num [rowO] : 0 ≤ rowO.cm)
    refine le_trans ?_ this; norm_num [rowO]
  cover b h0 h1 := by
    have h1 : b ≤ 1.8 := h1
    rcases le_total b 0.18 with h | h
    · exact Or.inr ⟨h0, h⟩
    · rcases le_total b 0.4 with h' | h'
      · exact Or.inl ⟨O2, by simp, h, h'⟩
      · exact Or.inl ⟨O1, by simp, h', h1⟩
  y_pos := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [O1, O2, O3]
  y_le := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [O1, O2, O3, rO, rowO]
  stageD := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [O1, O2, rowO]
  stageB := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [O1, O2, rowO]
  bn := by norm_num [O3, rowO]
  yn := by norm_num [O3, rowO]
  r1_nn := by norm_num [rowO]
  r2_nn := by norm_num [rowO]
  lastD := by norm_num [O3, rowO]
  lastB := by norm_num [O3, rowO]

theorem numB : Numbers rowB rB 0.79789 [B0, B1, B2, B3] B4' where
  k1_ge := k0_lt'
  p0_pos := by norm_num [rowB]
  p0_le := by norm_num [rowB]
  cs_nn := by norm_num [rowB]
  c12_nn := by norm_num [rowB]
  ε_nn := by norm_num [rowB]
  first p h0 h1 := by
    have h1 : p ≤ 1 / 50 := h1
    have e : ee rowB p ^ 2 = p := by simp [ee, rowB, sq_sqrt h0.le]
    have hK := K_gt'
    have h2 : (0.636619 : ℝ) ^ 2 ≤ (2 / π * (1 + p / 6)) ^ 2 := by
      refine pow_le_pow_left₀ (by norm_num) (hK.le.trans (le_mul_of_one_le_right (by linarith) (by linarith))) 2
    rw [e]; norm_num [rB] at *; linarith
  sum p h0 h1 := by
    have h1 : p ≤ 1 / 50 := h1
    have e : ee rowB p = √p := by simp [ee, rowB]
    have h2 : 0.636619 * (1 + p / 6) ≤ 2 / π * (1 + p / 6) := mul_le_mul_of_nonneg_right K_gt'.le (by linarith)
    have h3 : √p ≤ 0.1414214 := by rw [sqrt_le_left (by norm_num)]; linarith
    have h4 := sq_nonneg (√p - 0.1414214)
    have h5 := sq_sqrt h0.le
    rw [e]; rw [sub_sq, h5] at h4; norm_num [rB] at *; linarith
  q0_pos := by norm_num [rB]
  hA := by norm_num [rB, rowB]
  CA_nn := by norm_num [rB]
  yA := by norm_num [rB]
  yA_pos := by norm_num [rB]
  hB := by norm_num [rB, rowB]
  CB_nn := by norm_num [rB]
  yB := by norm_num [rB]
  yB_pos := by norm_num [rB]
  hmb := by norm_num [rB, rowB]
  cm := by
    have : (0.9899 : ℝ) ≤ √(1 - rowB.p0) := le_sqrt_of_sq_le (by norm_num [rowB])
    have := mul_le_mul_of_nonneg_left this (by norm_num [rowB] : 0 ≤ rowB.cm)
    refine le_trans ?_ this; norm_num [rowB]
  cover b h0 h1 := by
    have h1 : b ≤ 2 := h1
    rcases le_total b 0.18 with h | h
    · exact Or.inr ⟨h0, h⟩
    rcases le_total b 0.5 with h2 | h2
    · exact Or.inl ⟨B3, by simp, h, h2⟩
    rcases le_total b 1 with h3 | h3
    · exact Or.inl ⟨B2, by simp, h2, h3⟩
    rcases le_total b 1.5 with h4 | h4
    · exact Or.inl ⟨B1, by simp, h3, h4⟩
    · exact Or.inl ⟨B0, by simp, h4, h1⟩
  y_pos := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [B0, B1, B2, B3, B4']
  y_le := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [B0, B1, B2, B3, B4', rB, rowB]
  stageD := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [B0, B1, B2, B3, rowB]
  stageB := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num [B0, B1, B2, B3, rowB]
  bn := by norm_num [B4', rowB]
  yn := by norm_num [B4', rowB]
  r1_nn := by norm_num [rowB]
  r2_nn := by norm_num [rowB]
  lastD := by norm_num [B4', rowB]
  lastB := by norm_num [B4', rowB]

end
end Halfspace.Erasure.Wide

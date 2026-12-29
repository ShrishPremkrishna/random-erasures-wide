import Wide.PertRow

/-! # `Perturb` for the eight ranges. The numbers of the rows are those of Table 4; every condition is checked here. -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem exp_five_18 : exp (5 * (2 : ℕ) / 36) ≤ 1.3203 := by
  have := exp_bound' (x := 5 * (2 : ℕ) / 36) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  refine this.trans ?_; norm_num [sum_range_succ, Nat.factorial]

theorem exp_five_12 : exp (5 * (3 : ℕ) / 36) ≤ 1.517 := by
  have := exp_bound' (x := 5 * (3 : ℕ) / 36) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  refine this.trans ?_; norm_num [sum_range_succ, Nat.factorial]

theorem row_O1 (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.09) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.27) : Row v 3 2.8 := by
  refine row_of hv 0.073 0.0011826 5.5 0 0.050995 5.5 1.517 0.1056 0.2178 0.2381 3.2801 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_O2 (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.02) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.245) : Row v 3 2.2 := by
  refine row_of hv 0.0755 0 5.5 1.517 0.07399 8.5 1.517 0.0977 0.1109 0.0342 3.2254 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_O3 (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.009) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.18) : Row v 3 2.1 := by
  refine row_of hv 0.082 0 6 1.517 0.0838 10 1.517 0.0486 0.0525 0.0098 3.0949 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B1a (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.04) (hr : ∀ T : Finset (Fin n), T.card ≤ 2 → ∑ i ∈ T, v i ^ 2 ≤ 0.08) : Row v 2 1.68 := by
  refine row_of hv 0.092 0.0006624 7 0 0.06472 7 1.3203 0.0093 0.0453 0.0994 2.9219 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl le_rfl) ?_ ?_ exp_five_18 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B1b (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.04) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.12) : Row v 3 2.19 := by
  refine row_of hv 0.088 0.0006336 7 0 0.06472 7 1.517 0.0115 0.0453 0.0994 2.9875 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B2a (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.02) (hr : ∀ T : Finset (Fin n), T.card ≤ 2 → ∑ i ∈ T, v i ^ 2 ≤ 0.08) : Row v 2 1.53 := by
  refine row_of hv 0.092 0.0003024 8 1.3203 0.064 10 1.3203 0.002 0.0189 0.0098 2.9219 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_18 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B2b (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.02) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.12) : Row v 3 1.97 := by
  refine row_of hv 0.088 0.0002736 8 1.517 0.064 10 1.517 0.0027 0.0189 0.0098 2.9875 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B3a (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.01) (hr : ∀ T : Finset (Fin n), T.card ≤ 2 → ∑ i ∈ T, v i ^ 2 ≤ 0.08) : Row v 2 1.49 := by
  refine row_of hv 0.092 0.0001224 8 1.3203 0.082 10 1.3203 0.002 0.0065 0.0098 2.9219 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_18 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B3b (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.01) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.12) : Row v 3 1.91 := by
  refine row_of hv 0.088 0.0000936 8 1.517 0.082 10 1.517 0.0027 0.0065 0.0098 2.9875 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B4a (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.0036) (hr : ∀ T : Finset (Fin n), T.card ≤ 2 → ∑ i ∈ T, v i ^ 2 ≤ 0.08) : Row v 2 1.47 := by
  refine row_of hv 0.092 0.0000072 8 1.3203 0.09352 10 1.3203 0.002 0.0033 0.0098 2.9219 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_18 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem row_B4b (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ 0.0036) (hr : ∀ T : Finset (Fin n), T.card ≤ 3 → ∑ i ∈ T, v i ^ 2 ≤ 0.12) : Row v 3 1.88 := by
  refine row_of hv 0.088 0 8 1.517 0.09352 10 1.517 0.0027 0.0033 0.0098 2.9875 hB hr (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr le_rfl) ?_ ?_ exp_five_12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem B4_le_of {p b1 p0 : ℝ} (hp : 0 < p) (hp0 : p ≤ p0) (b0 : 0 ≤ b1) (h : B4 v / p ≤ b1) : B4 v ≤ b1 * p0 := by
  rw [div_le_iff₀ hp] at h; exact h.trans (by gcongr)

theorem smallB {p : ℝ} (hp0 : p ≤ 1 / 50) (h : ∀ i, v i ^ 2 ≤ 2 * p) {j : ℕ} {r : ℝ} (hr : j * (1 / 25 : ℝ) ≤ r) (T : Finset (Fin n)) (hT : T.card ≤ j) : ∑ i ∈ T, v i ^ 2 ≤ r :=
  (sel_small (m := 1 / 25) (fun i => (h i).trans (by linarith)) T hT (by norm_num)).trans hr

theorem perturbO1 : Perturb rowO O1 := perturb_rows le_rfl (j2 := 3) (by norm_num) fun n v p hp hp0 hd hs => by
  have hB := B4_le_of hp hp0 (by norm_num [O1]) hs.2
  have r := row_O1 hd.unit (hB.trans (by norm_num [O1, rowO])) fun T hT =>
    (sel_small (m := 9 / 100) (fun i => (hd.small i).trans (by norm_num [rowO] at hp0 ⊢; linarith)) T hT (by norm_num)).trans (by norm_num)
  exact ⟨r, r⟩

theorem perturbO2 : Perturb rowO O2 := perturb_rows le_rfl (j2 := 3) (by norm_num) fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [O2]) hs.2).trans (show _ ≤ (0.02 : ℝ) by norm_num [O2, rowO])
  have r := row_O2 hd.unit hB fun T hT => sel_four hB T hT (by norm_num) (by norm_num)
  exact ⟨r, r⟩

theorem perturbO3 : Perturb rowO O3 := perturb_rows le_rfl (j2 := 3) (by norm_num) fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [O3]) hs.2).trans (show _ ≤ (0.009 : ℝ) by norm_num [O3, rowO])
  have r := row_O3 hd.unit hB fun T hT => sel_four hB T hT (by norm_num) (by norm_num)
  exact ⟨r, r⟩

theorem perturbB0 : Perturb rowB B0 := perturb_rows (by norm_num [rowB]) (j2 := 2) le_rfl fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [B0]) hs.2).trans (show _ ≤ (0.04 : ℝ) by norm_num [B0, rowB])
  exact ⟨row_B1a hd.unit hB (smallB hp0 hd.small (by norm_num)), row_B1b hd.unit hB (smallB hp0 hd.small (by norm_num))⟩

theorem perturbB1 : Perturb rowB B1 := perturb_rows (by norm_num [rowB]) (j2 := 2) le_rfl fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [B1]) hs.2).trans (show _ ≤ (0.04 : ℝ) by norm_num [B1, rowB])
  exact ⟨row_B1a hd.unit hB (smallB hp0 hd.small (by norm_num)), row_B1b hd.unit hB (smallB hp0 hd.small (by norm_num))⟩

theorem perturbB2 : Perturb rowB B2 := perturb_rows (by norm_num [rowB]) (j2 := 2) le_rfl fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [B2]) hs.2).trans (show _ ≤ (0.02 : ℝ) by norm_num [B2, rowB])
  exact ⟨row_B2a hd.unit hB (smallB hp0 hd.small (by norm_num)), row_B2b hd.unit hB (smallB hp0 hd.small (by norm_num))⟩

theorem perturbB3 : Perturb rowB B3 := perturb_rows (by norm_num [rowB]) (j2 := 2) le_rfl fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [B3]) hs.2).trans (show _ ≤ (0.01 : ℝ) by norm_num [B3, rowB])
  exact ⟨row_B3a hd.unit hB (smallB hp0 hd.small (by norm_num)), row_B3b hd.unit hB (smallB hp0 hd.small (by norm_num))⟩

theorem perturbB4' : Perturb rowB B4' := perturb_rows (by norm_num [rowB]) (j2 := 2) le_rfl fun n v p hp hp0 hd hs => by
  have hB := (B4_le_of hp hp0 (by norm_num [B4']) hs.2).trans (show _ ≤ (0.0036 : ℝ) by norm_num [B4', rowB])
  exact ⟨row_B4a hd.unit hB (smallB hp0 hd.small (by norm_num)), row_B4b hd.unit hB (smallB hp0 hd.small (by norm_num))⟩

end
end Halfspace.Erasure.Wide

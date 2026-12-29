import Wide.Interfaces

/-! # Products of vectors of the plane: the norm of the difference of two tensor products by telescoping -/
namespace Halfspace.Erasure.Wide
open Real Finset
noncomputable section
variable {n : ℕ}

/-- The coordinate `S` of the tensor product of the vectors `(u0 j, u1 j)`, `j ∈ J`. -/
def ten (J : Finset (Fin n)) (u0 u1 : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∏ j ∈ J, if j ∈ S then u1 j else u0 j

theorem ten_insert {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (u0 u1 : Fin n → ℝ) {S : Finset (Fin n)} (hS : S ⊆ J) :
    ten (insert i J) u0 u1 S = u0 i * ten J u0 u1 S ∧ ten (insert i J) u0 u1 (insert i S) = u1 i * ten J u0 u1 S := by
  have h : i ∉ S := fun h => hi (hS h)
  constructor
  · rw [ten, prod_insert hi, ite_eq_right h]; rfl
  · rw [ten, prod_insert hi, ite_eq_left (mem_insert_self _ _), ten]
    congr 1; refine prod_congr rfl fun j hj => ?_
    have : j ≠ i := fun h' => hi (h' ▸ hj)
    simp [this]

theorem ten_sq (J : Finset (Fin n)) {u0 u1 M : Fin n → ℝ} (h : ∀ j, u0 j ^ 2 + u1 j ^ 2 ≤ M j ^ 2) : ∑ S ∈ J.powerset, ten J u0 u1 S ^ 2 ≤ (∏ j ∈ J, M j) ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp [ten]
  | insert i J hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, prod_insert hi, mul_pow]
    calc _ = ∑ S ∈ J.powerset, (u0 i ^ 2 + u1 i ^ 2) * ten J u0 u1 S ^ 2 := sum_congr rfl fun S hS => by
          obtain ⟨a, b⟩ := ten_insert hi u0 u1 (mem_powerset.1 hS); rw [a, b]; ring
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul (h i) ih (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem ten_diff (J : Finset (Fin n)) {u0 u1 w0 w1 M δ : Fin n → ℝ} (hM : ∀ j, 0 ≤ M j) (hδ : ∀ j, 0 ≤ δ j) (hu : ∀ j, u0 j ^ 2 + u1 j ^ 2 ≤ M j ^ 2) (hw : ∀ j, w0 j ^ 2 + w1 j ^ 2 ≤ M j ^ 2)
    (hd : ∀ j, (u0 j - w0 j) ^ 2 + (u1 j - w1 j) ^ 2 ≤ (δ j * M j) ^ 2) :
    ∑ S ∈ J.powerset, (ten J u0 u1 S - ten J w0 w1 S) ^ 2 ≤ ((∑ j ∈ J, δ j) * ∏ j ∈ J, M j) ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp [ten]
  | insert i J hi ih =>
    set P := ∏ j ∈ J, M j
    set Δ := ∑ j ∈ J, δ j
    have P0 : 0 ≤ P := prod_nonneg fun j _ => hM j
    have Δ0 : 0 ≤ Δ := sum_nonneg fun j _ => hδ j
    set E : Finset (Fin n) → ℝ := fun S => ten J u0 u1 S - ten J w0 w1 S
    set V : Finset (Fin n) → ℝ := ten J w0 w1
    have hV : ∑ S ∈ J.powerset, V S ^ 2 ≤ P ^ 2 := ten_sq J hw
    have hEV : ∑ S ∈ J.powerset, |E S| * |V S| ≤ Δ * P * P := by
      refine (sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      simp only [sq_abs]
      exact mul_le_mul (sqrt_le_iff.2 ⟨by positivity, ih⟩) (sqrt_le_iff.2 ⟨P0, hV⟩) (sqrt_nonneg _) (by positivity)
    have hm : 0 ≤ M i * (δ i * M i) := mul_nonneg (hM i) (mul_nonneg (hδ i) (hM i))
    have cr : |u0 i * (u0 i - w0 i) + u1 i * (u1 i - w1 i)| ≤ M i * (δ i * M i) := by
      refine abs_le_of_sq_le_sq ?_ hm
      have h1 : (u0 i * (u0 i - w0 i) + u1 i * (u1 i - w1 i)) ^ 2 ≤ (u0 i ^ 2 + u1 i ^ 2) * ((u0 i - w0 i) ^ 2 + (u1 i - w1 i) ^ 2) := by
        nlinarith [sq_nonneg (u0 i * (u1 i - w1 i) - u1 i * (u0 i - w0 i))]
      rw [mul_pow (M i)]; exact h1.trans (mul_le_mul (hu i) (hd i) (by positivity) (sq_nonneg _))
    rw [sum_powerset_insert hi, ← sum_add_distrib, prod_insert hi, sum_insert hi]
    have pt : ∀ S ∈ J.powerset, (ten (insert i J) u0 u1 S - ten (insert i J) w0 w1 S) ^ 2 + (ten (insert i J) u0 u1 (insert i S) - ten (insert i J) w0 w1 (insert i S)) ^ 2 ≤
        M i ^ 2 * E S ^ 2 + 2 * (M i * (δ i * M i)) * (|E S| * |V S|) + (δ i * M i) ^ 2 * V S ^ 2 := fun S hS => by
      obtain ⟨a, b⟩ := ten_insert hi u0 u1 (mem_powerset.1 hS)
      obtain ⟨a', b'⟩ := ten_insert hi w0 w1 (mem_powerset.1 hS)
      rw [a, b, a', b']
      have e : (u0 i * ten J u0 u1 S - w0 i * ten J w0 w1 S) ^ 2 + (u1 i * ten J u0 u1 S - w1 i * ten J w0 w1 S) ^ 2 =
          (u0 i ^ 2 + u1 i ^ 2) * E S ^ 2 + 2 * ((u0 i * (u0 i - w0 i) + u1 i * (u1 i - w1 i)) * (E S * V S)) + ((u0 i - w0 i) ^ 2 + (u1 i - w1 i) ^ 2) * V S ^ 2 := by
        simp only [E, V]; ring
      have c1 := mul_le_mul_of_nonneg_right (hu i) (sq_nonneg (E S))
      have c2 := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (V S))
      have c3 : (u0 i * (u0 i - w0 i) + u1 i * (u1 i - w1 i)) * (E S * V S) ≤ M i * (δ i * M i) * (|E S| * |V S|) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right cr (by positivity)
      rw [e]; linarith
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have d1 := mul_le_mul_of_nonneg_left ih (sq_nonneg (M i))
    have d2 := mul_le_mul_of_nonneg_left hEV (by linarith : 0 ≤ 2 * (M i * (δ i * M i)))
    have d3 := mul_le_mul_of_nonneg_left hV (sq_nonneg (δ i * M i))
    refine (add_le_add (add_le_add d1 d2) d3).trans (le_of_eq ?_); ring

theorem ten_smul (β : ℝ) (u0 u1 : Fin n → ℝ) (S : Finset (Fin n)) : ten univ u0 (fun j => β * u1 j) S = β ^ S.card * ten univ u0 u1 S := by
  have h : ∀ j, (if j ∈ S then β * u1 j else u0 j) = (if j ∈ S then β else 1) * if j ∈ S then u1 j else u0 j := fun j => by split_ifs <;> ring
  rw [ten, prod_congr rfl fun j _ => h j, prod_mul_distrib, ten]; congr 1
  rw [prod_ite_mem, univ_inter, prod_const]

end
end Halfspace.Erasure.Wide

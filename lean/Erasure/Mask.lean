import Erasure.Defs

/-! # Means over random masks (Section 2) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem mu_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (I : Finset (Fin n)) : 0 ≤ mu p I :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- The weight in terms of the number of coordinates. -/
theorem mu_eq (p : ℝ) (I : Finset (Fin n)) : mu p I = p ^ I.card * (1 - p) ^ (n - I.card) := by
  rw [mu, prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext i; simp
  · have : univ.filter (fun i => i ∉ I) = Iᶜ := by ext i; simp
    rw [this, card_compl, Fintype.card_fin]

/-- The mean of a product over the coordinates. -/
theorem EI_prod (p : ℝ) (f g : Fin n → ℝ) :
    EI p (fun I => ∏ i, if i ∈ I then f i else g i) = ∏ i, (p * f i + (1 - p) * g i) := by
  rw [prod_add, powerset_univ, EI]
  refine sum_congr rfl fun I _ => ?_
  rw [mu, ← prod_mul_distrib, ← prod_mul_prod_compl I, compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [hi]
  · exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]

theorem mu_total (n : ℕ) (p : ℝ) : ∑ I : Finset (Fin n), mu p I = 1 := by
  have := EI_prod (n := n) p (fun _ => 1) (fun _ => 1)
  simpa [EI] using this

section linear
variable (U V : Finset (Fin n) → ℝ) (r : ℝ)

theorem EI_add : EI p (fun I => U I + V I) = EI p U + EI p V := by simp [EI, mul_add, sum_add_distrib]

theorem EI_sub : EI p (fun I => U I - V I) = EI p U - EI p V := by simp [EI, mul_sub, sum_sub_distrib]

theorem EI_mul_left : EI p (fun I => r * U I) = r * EI p U := by
  simp only [EI, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem EI_mul_right : EI p (fun I => U I * r) = EI p U * r := by
  simp only [EI, sum_mul]; exact sum_congr rfl fun _ _ => by ring

theorem EI_div : EI p (fun I => U I / r) = EI p U / r := by simp only [div_eq_mul_inv, EI_mul_right]

@[simp] theorem EI_const : EI p (fun _ : Finset (Fin n) => r) = r := by
  simp only [EI, ← sum_mul, mu_total, one_mul]

theorem EI_sum {ι : Type*} (s : Finset ι) (U : ι → Finset (Fin n) → ℝ) : EI p (fun I => ∑ i ∈ s, U i I) = ∑ i ∈ s, EI p (U i) := by
  simp only [EI, mul_sum]; rw [sum_comm]

variable {U V}

theorem EI_congr (h : ∀ I, U I = V I) : EI p U = EI p V := by rw [funext h]

theorem EI_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ I, U I ≤ V I) : EI p U ≤ EI p V :=
  sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h I) (mu_nonneg h0 h1 I)

theorem EI_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ I, 0 ≤ U I) : 0 ≤ EI p U :=
  sum_nonneg fun I _ => mul_nonneg (mu_nonneg h0 h1 I) (h I)

/-- Cauchy and Schwarz. -/
theorem EI_cs (h0 : 0 ≤ p) (h1 : p ≤ 1) (U V : Finset (Fin n) → ℝ) :
    EI p (fun I => U I * V I) ^ 2 ≤ EI p (fun I => U I ^ 2) * EI p (fun I => V I ^ 2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun I _ => mul_nonneg (mu_nonneg h0 h1 I) (sq_nonneg _))
    (fun I _ => mul_nonneg (mu_nonneg h0 h1 I) (sq_nonneg _)) fun I _ => le_of_eq (by ring)

theorem EI_Ex_swap (F : Finset (Fin n) → Cube n → ℝ) : EI p (fun I => Ex (F I)) = Ex fun x => EI p fun I => F I x := by
  simp only [EI, ← Ex_mul_left]; rw [Ex_sum]

end linear

/-- The mean, first over the coordinate `i`. -/
theorem EI_split (p : ℝ) (i : Fin n) (U : Finset (Fin n) → ℝ) :
    EI p U = ∑ t ∈ (univ.erase i).powerset, (∏ j ∈ univ.erase i, if j ∈ t then p else 1 - p) * (p * U (insert i t) + (1 - p) * U t) := by
  rw [EI, ← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i _), ← sum_add_distrib]
  simp only [erase_insert_eq_erase, erase_idem]
  refine sum_congr rfl fun t ht => ?_
  have hi : i ∉ t := fun h => notMem_erase i _ (mem_powerset.1 ht h)
  have e : ∏ j ∈ univ.erase i, (if j ∈ insert i t then p else 1 - p) = ∏ j ∈ univ.erase i, if j ∈ t then p else 1 - p :=
    prod_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]
  rw [mu, mu, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => if j ∈ insert i t then p else 1 - p) (mem_univ i), e]
  simp only [hi, mem_insert_self, ite_true, ite_false]; ring

/-- Conditioning on one coordinate. -/
theorem EI_mem (p : ℝ) (i : Fin n) (U : Finset (Fin n) → ℝ) :
    EI p (fun I => if i ∈ I then U I else 0) = p * EI p fun I => U (insert i I) := by
  rw [EI_split p i, EI_split p i, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hi : i ∉ t := fun h => notMem_erase i _ (mem_powerset.1 ht h)
  simp only [mem_insert_self, ite_true, hi, ite_false, insert_idem]; ring

/-- Conditioning on a set of coordinates. -/
theorem EI_subset (p : ℝ) (A : Finset (Fin n)) (U : Finset (Fin n) → ℝ) :
    EI p (fun I => if A ⊆ I then U I else 0) = p ^ A.card * EI p fun I => U (I ∪ A) := by
  induction A using Finset.induction_on generalizing U with
  | empty => simp
  | insert i A hi ih =>
    have e : ∀ I : Finset (Fin n), (if insert i A ⊆ I then U I else 0) = if i ∈ I then (if A ⊆ I then U I else 0) else 0 := fun I => by
      by_cases h : i ∈ I <;> by_cases h' : A ⊆ I <;> simp [insert_subset_iff, h, h']
    have e' : ∀ I : Finset (Fin n), (if A ⊆ insert i I then U (insert i I) else 0) = if A ⊆ I then U (insert i I) else 0 := fun I => by
      simp only [subset_insert_iff_of_notMem hi]
    rw [EI_congr e, EI_mem p i, EI_congr e', ih fun I => U (insert i I), card_insert_of_notMem hi, pow_succ]
    simp only [union_insert]; ring

theorem EI_ind (p : ℝ) (A : Finset (Fin n)) : EI p (fun I => if A ⊆ I then 1 else 0) = p ^ A.card := by
  rw [EI_subset p A fun _ => 1, EI_const, mul_one]

/-- The indicator of `i ∈ I` minus its mean. -/
def ctr (p : ℝ) (i : Fin n) (I : Finset (Fin n)) : ℝ := (if i ∈ I then 1 else 0) - p

theorem EI_ctr (p : ℝ) (i : Fin n) : EI p (ctr p i) = 0 := by
  have := EI_ind p {i}
  simp only [singleton_subset_iff, card_singleton, pow_one] at this
  change EI p (fun I => (if i ∈ I then (1:ℝ) else 0) - p) = 0
  rw [EI_sub, this, EI_const, sub_self]

theorem EI_ctr_mul (p : ℝ) (i j : Fin n) : EI p (fun I => ctr p i I * ctr p j I) = if i = j then p * (1 - p) else 0 := by
  have h1 := EI_ind p {i}
  have h2 := EI_ind p {j}
  have h3 := EI_ind p {i, j}
  simp only [insert_subset_iff, singleton_subset_iff, card_singleton, pow_one] at h1 h2 h3
  have e : ∀ I : Finset (Fin n), ctr p i I * ctr p j I =
      (if i ∈ I ∧ j ∈ I then 1 else 0) - p * (if i ∈ I then 1 else 0) - p * (if j ∈ I then 1 else 0) + p ^ 2 := fun I => by
    by_cases h : i ∈ I <;> by_cases h' : j ∈ I <;> simp [ctr, h, h'] <;> ring
  rw [EI_congr e, EI_add, EI_sub, EI_sub, EI_mul_left, EI_mul_left, h1, h2, h3, EI_const]
  split_ifs with h
  · subst h; simp; ring
  · rw [card_pair h]; ring

/-- The second moment of an affine function of the coordinates of the mask. -/
theorem EI_affine_sq (p α : ℝ) (c : Fin n → ℝ) :
    EI p (fun I => (α + ∑ i, c i * ctr p i I) ^ 2) = α ^ 2 + p * (1 - p) * ∑ i, c i ^ 2 := by
  have e : ∀ I : Finset (Fin n), (α + ∑ i, c i * ctr p i I) ^ 2 =
      α ^ 2 + 2 * α * ∑ i, c i * ctr p i I + ∑ i, ∑ j, c i * c j * (ctr p i I * ctr p j I) := fun I => by
    rw [add_sq, sq (∑ i, _), sum_mul_sum]; congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [EI_congr e, EI_add, EI_add, EI_const, EI_mul_left, EI_sum]
  simp only [EI_sum, EI_mul_left, EI_ctr, EI_ctr_mul]
  simp only [mul_zero, sum_const_zero, add_zero, mul_ite, sum_ite_eq, mem_univ, ite_true]
  congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

end
end Halfspace.Erasure

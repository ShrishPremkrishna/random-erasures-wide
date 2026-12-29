import Common.Assembly

/-! # The law of the masks and signs: products, orthogonality, averaging one coordinate -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The coordinates `Y i = X i / √p` on the mask, zero elsewhere. -/
def Yv (p : ℝ) (I : Finset (Fin n)) (x : Cube n) (i : Fin n) : ℝ := if i ∈ I then sg (x i) / √p else 0

/-- `Y_S`. -/
def YS (p : ℝ) (S I : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, Yv p I x i

theorem zq_eq (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : zq p v I x = ∑ i, v i * Yv p I x i := by
  rw [zq, lin, sum_div]; refine sum_congr rfl fun i _ => ?_
  rw [restr, Yv]; split_ifs <;> ring

section linear
variable (F G : Finset (Fin n) → Cube n → ℝ) (r : ℝ)

theorem EQ_add : (EQ p fun I x => F I x + G I x) = EQ p F + EQ p G := by
  simp only [EQ]; rw [← EI_add]; exact EI_congr fun I => Ex_add _ _

theorem EQ_mul_left : (EQ p fun I x => r * F I x) = r * EQ p F := by
  simp only [EQ]; rw [← EI_mul_left]; exact EI_congr fun I => Ex_mul_left _ _

theorem EQ_const : (EQ p fun (_ : Finset (Fin n)) _ => r) = r := by simp [EQ]

theorem EQ_sum {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin n) → Cube n → ℝ) : (EQ p fun I x => ∑ i ∈ s, F i I x) = ∑ i ∈ s, EQ p (F i) := by
  simp only [EQ]; rw [← EI_sum]; exact EI_congr fun I => Ex_sum _ _

theorem EQ_congr {F G : Finset (Fin n) → Cube n → ℝ} (h : ∀ I x, F I x = G I x) : EQ p F = EQ p G := by
  rw [show F = G from funext fun I => funext fun x => h I x]

theorem EQ_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {F : Finset (Fin n) → Cube n → ℝ} (h : ∀ I x, 0 ≤ F I x) : 0 ≤ EQ p F :=
  EI_nonneg h0 h1 fun I => Ex_nonneg fun x => h I x
end linear

/-- The coefficients as means. -/
theorem EQ_YS {g : Finset (Fin n) → Cube n → ℝ} (dep : ∀ I, Dep I (g I)) (S : Finset (Fin n)) : (EQ p fun I x => g I x * YS p S I x) = qc p g S := by
  have h : ∀ I, (Ex fun x => g I x * YS p S I x) = coeff (g I) S / √p ^ S.card := fun I => by
    by_cases hS : S ⊆ I
    · rw [coeff, ← Ex_div]; refine Ex_congr fun x => ?_
      rw [YS, prod_congr rfl fun i hi => by rw [Yv, ite_eq_left (hS hi)], prod_div_distrib, prod_const, walsh]; ring
    · rw [coeff_dep (dep I) hS, zero_div, ← Ex_const (n := n) 0]; refine Ex_congr fun x => ?_
      obtain ⟨i, hi, hi'⟩ := not_subset.1 hS
      rw [YS, prod_eq_zero hi (by rw [Yv, ite_eq_right hi']), mul_zero]
  rw [EQ, EI_congr h, EI_div, qc]

/-! ## One coordinate -/

theorem EI_free (p : ℝ) (i : Fin n) (a b : ℝ) (U : Finset (Fin n) → ℝ) (h : ∀ I, U (insert i I) = U I) :
    EI p (fun I => (if i ∈ I then a else b) * U I) = (p * a + (1 - p) * b) * EI p U := by
  rw [EI_split p i, EI_split p i, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hi : i ∉ t := fun h => notMem_erase i _ (mem_powerset.1 ht h)
  simp only [mem_insert_self, ite_true, hi, ite_false, h]; ring

theorem Yv_insert {i j : Fin n} (h : j ≠ i) (I : Finset (Fin n)) (x : Cube n) : Yv p (insert i I) x j = Yv p I x j := by
  simp [Yv, h]

theorem Yv_fl {i j : Fin n} (h : j ≠ i) (I : Finset (Fin n)) (x : Cube n) : Yv p I (fl i x) j = Yv p I x j := by
  simp [Yv, sg_fl, h]

theorem Yv_fl_self (i : Fin n) (I : Finset (Fin n)) (x : Cube n) : Yv p I (fl i x) i = -Yv p I x i := by
  simp only [Yv, sg_fl, ite_true]; split_ifs <;> ring

/-- A family that does not see the coordinate `i`. -/
def Free (i : Fin n) (W : Finset (Fin n) → Cube n → ℝ) : Prop := (∀ I x, W (insert i I) x = W I x) ∧ ∀ I x, W I (fl i x) = W I x

theorem free_Yv {i j : Fin n} (h : j ≠ i) : Free i fun I x => Yv p I x j := ⟨fun I x => Yv_insert h I x, fun I x => Yv_fl h I x⟩

theorem free_YS {i : Fin n} {S : Finset (Fin n)} (h : i ∉ S) : Free i (YS p S) :=
  ⟨fun I x => prod_congr rfl fun _ hj => Yv_insert (ne_of_mem_of_not_mem hj h) I x, fun I x => prod_congr rfl fun _ hj => Yv_fl (ne_of_mem_of_not_mem hj h) I x⟩

/-- The characteristic factor of one coordinate. -/
def ph (p : ℝ) (u : ℝ) : ℝ := 1 - p * (1 - cos (u / √p))

/-- Averaging one coordinate in a function that behaves like a cosine or a sine in it. -/
theorem EQ_coord (i : Fin n) (u : ℝ) (k : ℝ → ℝ → ℝ) (hk : ∀ β s w, k (β + s) w + k (β - s) w = 2 * cos s * k β w)
    {β W : Finset (Fin n) → Cube n → ℝ} (hβ : Free i β) (hW : Free i W) :
    (EQ p fun I x => k (β I x + u * Yv p I x i) (W I x)) = ph p u * EQ p fun I x => k (β I x) (W I x) := by
  have h1 : ∀ I, (Ex fun x => k (β I x + u * Yv p I x i) (W I x)) = (if i ∈ I then cos (u / √p) else 1) * Ex fun x => k (β I x) (W I x) := fun I => by
    have h2 := Ex_equiv (fl i) fun x => k (β I x + u * Yv p I x i) (W I x)
    have h3 : 2 * (Ex fun x => k (β I x + u * Yv p I x i) (W I x)) = 2 * ((if i ∈ I then cos (u / √p) else 1) * Ex fun x => k (β I x) (W I x)) := by
      rw [two_mul]; nth_rw 1 [← h2]
      rw [← Ex_add, ← mul_assoc, ← Ex_mul_left]
      refine Ex_congr fun x => ?_
      rw [hβ.2, hW.2, Yv_fl_self, mul_neg, ← sub_eq_add_neg, add_comm, hk]
      congr 2
      rw [Yv]; split_ifs with h
      · rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp only [sg, h, ite_true, Bool.false_eq_true, ite_false]
        · congr 1; ring
        · rw [← cos_neg]; congr 1; ring
      · simp
    linarith
  rw [EQ, EI_congr h1, EI_free p i _ _ _ fun I => Ex_congr fun x => by rw [hβ.1, hW.1], ph, EQ]; ring

/-- Averaging all the coordinates of `R`. -/
theorem EQ_coords (c : Fin n → ℝ) (k : ℝ → ℝ → ℝ) (hk : ∀ β s w, k (β + s) w + k (β - s) w = 2 * cos s * k β w)
    {W : Finset (Fin n) → Cube n → ℝ} (R : Finset (Fin n)) (hW : ∀ i ∈ R, Free i W) :
    (EQ p fun I x => k (∑ j, c j * Yv p I x j) (W I x)) = (∏ i ∈ R, ph p (c i)) * EQ p fun I x => k (∑ j ∈ univ \ R, c j * Yv p I x j) (W I x) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    rw [ih fun j hj => hW j (mem_insert_of_mem hj), prod_insert hi, mul_comm (ph p (c i)), mul_assoc]
    congr 1
    have hs : univ \ R = insert i (univ \ insert i R) := by
      ext j; simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      by_cases h : j = i
      · subst h; simp [hi]
      · simp [h]
    have hn : i ∉ univ \ insert i R := by simp
    rw [← EQ_coord i (c i) k hk (β := fun I x => ∑ j ∈ univ \ insert i R, c j * Yv p I x j)
      ⟨fun I x => sum_congr rfl fun j hj => by rw [Yv_insert (ne_of_mem_of_not_mem hj hn)], fun I x => sum_congr rfl fun j hj => by rw [Yv_fl (ne_of_mem_of_not_mem hj hn)]⟩
      (hW i (mem_insert_self i R))]
    exact EQ_congr fun I x => by rw [hs, sum_insert hn, add_comm]

/-! ## Orthogonality -/

theorem YS_orth (hp : 0 < p) (S S' : Finset (Fin n)) : (EQ p fun I x => YS p S I x * YS p S' I x) = if S = S' then 1 else 0 := by
  have h : ∀ I, (Ex fun x => YS p S I x * YS p S' I x) = if S ∪ S' ⊆ I then (if S = S' then (1 / p) ^ S.card else 0) else 0 := fun I => by
    split_ifs with hS e
    · subst e
      rw [union_self] at hS
      rw [← Ex_const (n := n) ((1 / p) ^ S.card)]
      refine Ex_congr fun x => ?_
      rw [YS, ← prod_mul_distrib, prod_congr rfl fun i hi => by
        rw [Yv, ite_eq_left (hS hi), div_mul_div_comm, mul_self_sqrt hp.le, show sg (x i) * sg (x i) = 1 by cases x i <;> simp [sg]], prod_const]
    · have h1 := coeff_walsh S S'
      rw [ite_eq_right e, coeff] at h1
      have h2 : ∀ x, YS p S I x * YS p S' I x = walsh S x * walsh S' x * (1 / √p ^ S.card * (1 / √p ^ S'.card)) := fun x => by
        rw [YS, YS, prod_congr rfl fun i hi => by rw [Yv, ite_eq_left (hS (mem_union_left _ hi))], prod_congr (s₁ := S') rfl fun i hi => by rw [Yv, ite_eq_left (hS (mem_union_right _ hi))],
          prod_div_distrib, prod_const, prod_div_distrib, prod_const, walsh, walsh]; ring
      rw [Ex_congr h2, Ex_mul_right, h1, zero_mul]
    · obtain ⟨i, hi, hi'⟩ := not_subset.1 hS
      rw [← Ex_const (n := n) 0]; refine Ex_congr fun x => ?_
      rcases mem_union.1 hi with hi | hi
      · rw [YS, prod_eq_zero hi (by rw [Yv, ite_eq_right hi']), zero_mul]
      · rw [YS, YS, prod_eq_zero (s := S') hi (by rw [Yv, ite_eq_right hi']), mul_zero]
  rw [EQ, EI_congr h]
  split_ifs with e
  · subst e
    have := EI_ind p (S ∪ S)
    have h2 : ∀ I : Finset (Fin n), (if S ∪ S ⊆ I then (1 / p) ^ S.card else 0) = (1 / p) ^ S.card * if S ∪ S ⊆ I then 1 else 0 := fun I => by split_ifs <;> ring
    rw [EI_congr h2, EI_mul_left, this, union_self, ← mul_pow, one_div_mul_cancel hp.ne', one_pow]
  · simp

/-- Orthogonality for polynomials. -/
theorem EQ_poly_sq (hp : 0 < p) (c : Finset (Fin n) → ℝ) : (EQ p fun I x => (∑ S, c S * YS p S I x) ^ 2) = ∑ S, c S ^ 2 := by
  have h : ∀ I x, (∑ S, c S * YS p S I x) ^ 2 = ∑ S, ∑ S', c S * c S' * (YS p S I x * YS p S' I x) := fun I x => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [EQ_congr h, EQ_sum]; simp only [EQ_sum, EQ_mul_left, YS_orth hp]
  refine sum_congr rfl fun S _ => ?_
  simp [sq]

end
end Halfspace.Erasure.OP

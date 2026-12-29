import Erasure.Walsh
import Erasure.Scalar

/-! # The levels of `H v` (Lemma 3.1)

The tuple bounds, by a double count in the place of the ordered tuples. -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ}

/-- The sets with `j` elements. -/
abbrev lev (n j : ℕ) : Finset (Finset (Fin n)) := powersetCard j univ

theorem mem_lev {j : ℕ} {A : Finset (Fin n)} : A ∈ lev n j ↔ A.card = j := mem_powersetCard_univ

theorem sum_levels (F : Finset (Fin n) → ℝ) : ∑ A, F A = ∑ j ∈ range (n + 1), ∑ A ∈ lev n j, F A := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]

/-- Mark an element of a set with `j + 1` elements, or add an element to a set with `j` elements. -/
theorem double_count (j : ℕ) (P : Fin n → Finset (Fin n) → ℝ) :
    ∑ A ∈ lev n (j + 1), ∑ i ∈ A, P i A = ∑ A ∈ lev n j, ∑ i ∈ Aᶜ, P i (insert i A) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_lev] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, by simp⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_lev, mem_compl] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], by simp⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_lev] at h
    simp [insert_erase h.2]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_lev, mem_compl] at h
    simp [erase_insert h.2]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_lev] at h
    simp [insert_erase h.2]

variable {w : Fin n → ℝ}

/-- The elementary symmetric sums. -/
def es (w : Fin n → ℝ) (j : ℕ) : ℝ := ∑ A ∈ lev n j, ∏ i ∈ A, w i

theorem es_nonneg (hw : ∀ i, 0 ≤ w i) (j : ℕ) : 0 ≤ es w j := sum_nonneg fun _ _ => prod_nonneg fun i _ => hw i

theorem es_zero (w : Fin n → ℝ) : es w 0 = 1 := by simp [es, lev]

theorem es_marked (w h : Fin n → ℝ) (j : ℕ) :
    ∑ A ∈ lev n (j + 1), (∏ i ∈ A, w i) * ∑ i ∈ A, h i = ∑ A ∈ lev n j, (∏ i ∈ A, w i) * ∑ i ∈ Aᶜ, w i * h i := by
  simp only [mul_sum]
  rw [double_count j fun i A => (∏ l ∈ A, w l) * h i]
  refine sum_congr rfl fun A _ => sum_congr rfl fun i hi => ?_
  rw [prod_insert (mem_compl.1 hi)]; ring

theorem es_marked_le (hw : ∀ i, 0 ≤ w i) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (j : ℕ) :
    ∑ A ∈ lev n (j + 1), (∏ i ∈ A, w i) * ∑ i ∈ A, h i ≤ (∑ i, w i * h i) * es w j := by
  rw [es_marked, es, mul_sum]
  refine sum_le_sum fun A _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hw i) (hh i)) (prod_nonneg fun i _ => hw i)

theorem es_succ (w : Fin n → ℝ) (j : ℕ) :
    (j + 1) * es w (j + 1) = (∑ i, w i) * es w j - ∑ A ∈ lev n j, (∏ i ∈ A, w i) * ∑ i ∈ A, w i := by
  have h1 : (j + 1) * es w (j + 1) = ∑ A ∈ lev n (j + 1), (∏ i ∈ A, w i) * ∑ i ∈ A, 1 := by
    rw [es, mul_sum]; refine sum_congr rfl fun A hA => ?_
    rw [sum_const, mem_lev.1 hA]; simp; ring
  rw [h1, es_marked w (fun _ => 1), es, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_add_sum_compl A w]; simp only [mul_one]; ring

theorem es_le (hw : ∀ i, 0 ≤ w i) (j : ℕ) : (j.factorial : ℝ) * es w j ≤ (∑ i, w i) ^ j := by
  have hS : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  induction j with
  | zero => simp [es_zero]
  | succ j ih =>
    have h := es_succ w j
    have h1 : 0 ≤ ∑ A ∈ lev n j, (∏ i ∈ A, w i) * ∑ i ∈ A, w i :=
      sum_nonneg fun A _ => mul_nonneg (prod_nonneg fun i _ => hw i) (sum_nonneg fun i _ => hw i)
    calc ((j + 1).factorial : ℝ) * es w (j + 1) = j.factorial * ((j + 1) * es w (j + 1)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ j.factorial * ((∑ i, w i) * es w j) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (∑ i, w i) * (j.factorial * es w j) := by ring
      _ ≤ (∑ i, w i) * (∑ i, w i) ^ j := by gcongr
      _ = _ := by ring

theorem marked_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i ≤ 1) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (j : ℕ) :
    (j.factorial : ℝ) * ∑ A ∈ lev n j, (∏ i ∈ A, w i) * ∑ i ∈ A, h i ≤ j * ∑ i, w i * h i := by
  have hB : 0 ≤ ∑ i, w i * h i := sum_nonneg fun i _ => mul_nonneg (hw i) (hh i)
  cases j with
  | zero => simp [lev]
  | succ j =>
    have h2 := es_le hw j
    have h3 : (∑ i, w i) ^ j ≤ 1 := pow_le_one₀ (sum_nonneg fun i _ => hw i) h1
    calc ((j + 1).factorial : ℝ) * ∑ A ∈ lev n (j + 1), (∏ i ∈ A, w i) * ∑ i ∈ A, h i
        ≤ (j + 1).factorial * ((∑ i, w i * h i) * es w j) := by gcongr; exact es_marked_le hw hh j
      _ = (j + 1) * (∑ i, w i * h i) * (j.factorial * es w j) := by rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (j + 1) * (∑ i, w i * h i) * 1 := by gcongr; linarith
      _ = _ := by push_cast; ring

theorem le_es (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (j : ℕ) :
    1 - (j : ℝ) * (j - 1) / 2 * ∑ i, w i ^ 2 ≤ (j.factorial : ℝ) * es w j := by
  induction j with
  | zero => simp [es_zero]
  | succ j ih =>
    have h := es_succ w j
    have h2 := marked_le hw h1.le hw j
    rw [h1, one_mul] at h
    have h3 : ((j + 1).factorial : ℝ) * es w (j + 1) = j.factorial * ((j + 1) * es w (j + 1)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h3, h, mul_sub]
    simp only [← sq] at h2
    push_cast; linarith

/-! ## The levels of `H v` -/

/-- The squared norm of `H v` on the level `j`. -/
def Hlev (v : Fin n → ℝ) (j : ℕ) : ℝ := ∑ A ∈ lev n j, Hc v A ^ 2

theorem Hc_sq (v : Fin n → ℝ) {j : ℕ} {A : Finset (Fin n)} (hA : A ∈ lev n j) :
    Hc v A ^ 2 = aj j * (j.factorial * ∏ i ∈ A, v i ^ 2) := by
  have h0 : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [Hc, mem_lev.1 hA, mul_pow, ← prod_pow, aj]; field_simp

theorem Hlev_eq (v : Fin n → ℝ) (j : ℕ) : Hlev v j = aj j * (j.factorial * es (fun i => v i ^ 2) j) := by
  rw [Hlev, sum_congr rfl fun A hA => Hc_sq v hA, es, mul_sum, mul_sum]

theorem Hlev_nonneg (v : Fin n → ℝ) (j : ℕ) : 0 ≤ Hlev v j := sum_nonneg fun _ _ => sq_nonneg _

/-- Lemma 3.1, the upper bound. -/
theorem Hlev_le (v : Fin n → ℝ) (j : ℕ) : Hlev v j ≤ aj j * (∑ i, v i ^ 2) ^ j := by
  rw [Hlev_eq]; exact mul_le_mul_of_nonneg_left (es_le (fun i => sq_nonneg _) j) (aj_nonneg j)

theorem Hlev_le_aj {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) (j : ℕ) : Hlev v j ≤ aj j := by
  refine (Hlev_le v j).trans (mul_le_of_le_one_right (aj_nonneg j) (pow_le_one₀ (sum_nonneg fun i _ => sq_nonneg _) hv))

/-- Lemma 3.1, the lower bound. -/
theorem le_Hlev {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (j : ℕ) : aj j * (1 - (j : ℝ) * (j - 1) / 2 * B4 v) ≤ Hlev v j := by
  rw [Hlev_eq]
  have := le_es (fun i => sq_nonneg (v i)) hv j
  simp only [← pow_mul] at this
  exact mul_le_mul_of_nonneg_left this (aj_nonneg j)

/-- Lemma 3.1, the weighted version. -/
theorem Hlev_weighted {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) (j : ℕ) :
    ∑ A ∈ lev n j, Hc v A ^ 2 * (∑ i ∈ A, v i ^ 2) ^ 2 ≤ aj j * (j ^ 2 * ∑ i, v i ^ 6) := by
  have h1 : ∀ A ∈ lev n j, Hc v A ^ 2 * (∑ i ∈ A, v i ^ 2) ^ 2 ≤ aj j * (j * (j.factorial * ((∏ i ∈ A, v i ^ 2) * ∑ i ∈ A, v i ^ 4))) := fun A hA => by
    have h2 : (∑ i ∈ A, v i ^ 2) ^ 2 ≤ j * ∑ i ∈ A, v i ^ 4 := by
      have := sq_sum_le_card_mul_sum_sq (s := A) (f := fun i => v i ^ 2)
      rw [mem_lev.1 hA] at this; simpa only [← pow_mul] using this
    rw [Hc_sq v hA]
    have h3 : 0 ≤ aj j * (j.factorial * ∏ i ∈ A, v i ^ 2) := mul_nonneg (aj_nonneg j) (mul_nonneg (by positivity) (prod_nonneg fun i _ => sq_nonneg _))
    calc _ ≤ aj j * (j.factorial * ∏ i ∈ A, v i ^ 2) * (j * ∑ i ∈ A, v i ^ 4) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  refine (sum_le_sum h1).trans ?_
  simp only [← mul_sum]
  have h4 := marked_le (fun i => sq_nonneg (v i)) hv (h := fun i => v i ^ 4) (fun i => by positivity) j
  have e : ∀ i, v i ^ 2 * v i ^ 4 = v i ^ 6 := fun i => by ring
  simp only [e] at h4
  refine mul_le_mul_of_nonneg_left ?_ (aj_nonneg j)
  calc _ ≤ (j : ℝ) * (j * ∑ i, v i ^ 6) := by gcongr
    _ = _ := by ring

end
end Halfspace.Erasure

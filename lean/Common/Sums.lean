import Common.Coef

/-! # Sums over the sets of coordinates, and the two common errors -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The sum over all levels from 3 in closed form. -/
theorem level_sum {F : Finset (Fin n) → ℝ} {K σ x : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hx : 0 ≤ x) (h : ∀ m : ℕ, ∑ S ∈ lev n (m + 3), F S ≤ K / m.factorial) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), σ ^ (S.card - 3) * x ^ S.card * F S ≤ K * x ^ 3 * exp (σ * x) := by
  set u : ℕ → ℝ := fun j => if 3 ≤ j then σ ^ (j - 3) * x ^ j * ∑ S ∈ lev n j, F S else 0 with hu
  have e1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), σ ^ (S.card - 3) * x ^ S.card * F S = ∑ j ∈ range (n + 1), u j := by
    rw [sum_filter, sum_levels]
    refine sum_congr rfl fun j _ => ?_
    simp only [hu]
    split_ifs with hj
    · rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
      have := mem_lev.1 hS
      rw [this]; simp [hj]
    · refine sum_eq_zero fun S hS => ?_
      have := mem_lev.1 hS
      rw [this]; simp [hj]
  have e2 : ∑ j ∈ range (n + 1), u j = ∑ m ∈ range (n + 1), if m + 3 < n + 1 then u (m + 3) else 0 := by
    have h1 : ∑ j ∈ range (n + 1), u j = ∑ j ∈ range (3 + (n + 1)), if j < n + 1 then u j else 0 := by
      rw [← sum_filter (fun j => j < n + 1)]; refine sum_congr ?_ fun _ _ => rfl
      ext j; simp; omega
    rw [h1, sum_range_add, sum_eq_zero fun j hj => ?_, zero_add]
    · exact sum_congr rfl fun m _ => by rw [add_comm]
    · have := mem_range.1 hj
      have h2 : u j = 0 := by simp only [hu]; rw [ite_eq_right (by omega)]
      rw [h2, ite_self]
  rw [e1, e2]
  have h3 : ∀ m ∈ range (n + 1), (if m + 3 < n + 1 then u (m + 3) else 0) ≤ K * x ^ 3 * ((σ * x) ^ m / m.factorial) := fun m _ => by
    have h0 : 0 ≤ K * x ^ 3 * ((σ * x) ^ m / m.factorial) := by positivity
    split_ifs
    · simp only [hu, show 3 ≤ m + 3 by omega, ite_true, Nat.add_sub_cancel]
      calc _ ≤ σ ^ m * x ^ (m + 3) * (K / m.factorial) := by gcongr; exact h m
        _ = _ := by rw [mul_pow, pow_add]; ring
    · exact h0
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) _) (by positivity)

/-- The weighted norm at one frequency. -/
def NN (v : Fin n → ℝ) (t : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  √(∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), ((1 / 10 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2) * F S ^ 2)

theorem NN_mono (v : Fin n → ℝ) (t : ℝ) {F G : Finset (Fin n) → ℝ} (h : ∀ S : Finset (Fin n), 3 ≤ S.card → |F S| ≤ G S) : NN v t F ≤ NN v t G := by
  refine sqrt_le_sqrt (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h S (mem_filter.1 hS).2) 2

theorem NN_add (v : Fin n → ℝ) (t : ℝ) (F G : Finset (Fin n) → ℝ) : NN v t (fun S => F S + G S) ≤ NN v t F + NN v t G := by
  set s := univ.filter fun S : Finset (Fin n) => 3 ≤ S.card
  set w : Finset (Fin n) → ℝ := fun S => (1 / 10 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2
  have hw : ∀ S, 0 ≤ w S := fun S => by positivity
  have a0 : 0 ≤ ∑ S ∈ s, w S * F S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have b0 : 0 ≤ ∑ S ∈ s, w S * G S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have h1 : ∑ S ∈ s, w S * (F S * G S) ≤ √(∑ S ∈ s, w S * F S ^ 2) * √(∑ S ∈ s, w S * G S ^ 2) := by
    rw [← sqrt_mul a0]
    exact le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) fun S _ => le_of_eq (by ring))
  refine sqrt_le_iff.2 ⟨by unfold NN; positivity, ?_⟩
  have e : ∑ S ∈ s, w S * (F S + G S) ^ 2 = ∑ S ∈ s, w S * F S ^ 2 + 2 * ∑ S ∈ s, w S * (F S * G S) + ∑ S ∈ s, w S * G S ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring
  have s1 := sq_sqrt a0
  have s2 := sq_sqrt b0
  change ∑ S ∈ s, w S * (F S + G S) ^ 2 ≤ (√(∑ S ∈ s, w S * F S ^ 2) + √(∑ S ∈ s, w S * G S ^ 2)) ^ 2
  rw [e, add_sq, s1, s2]; linarith

/-- The norm of a family with a bound that is geometric in the level. -/
theorem NN_le (v : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) {F G : Finset (Fin n) → ℝ} {D ρ K : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (h : ∀ S : Finset (Fin n), 3 ≤ S.card → F S ^ 2 ≤ D * ρ ^ S.card * G S) (hG : ∀ m : ℕ, ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * G S ≤ K / m.factorial) :
    NN v t F ≤ √(D * K * ρ ^ 3) * (t ^ 3 * exp (ρ * t ^ 2 / 20)) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := level_sum hK (by positivity : 0 ≤ ρ / 10) (sq_nonneg t) hG
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D * ρ ^ 3)
  rw [mul_pow, sq_sqrt (by positivity), mul_pow, ← exp_natCast_mul]
  refine le_trans ?_ (h2.trans (le_of_eq ?_))
  · rw [mul_sum]; refine sum_le_sum fun S hS => ?_
    have hS := (mem_filter.1 hS).2
    have e : ρ ^ S.card = ρ ^ 3 * ρ ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
    calc _ ≤ ((1 / 10 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2) * (D * ρ ^ S.card * G S) := by gcongr; exact h S hS
      _ = _ := by rw [e, div_eq_mul_one_div ρ 10, mul_pow ρ, mul_pow (t ^ S.card), prod_pow, ← pow_mul, ← pow_mul, mul_comm 2 S.card]; ring
  · rw [show ρ / 10 * t ^ 2 = (2 : ℕ) * (ρ * t ^ 2 / 20) by push_cast; ring]; ring

/-! ## The three weights -/

theorem fact3 (m : ℕ) : ((m + 3).factorial : ℝ) = (m + 3) * ((m + 2) * ((m + 1) * m.factorial)) := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

variable {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1)
include hv

theorem wt_one (m : ℕ) : ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * 1 ≤ 1 / 6 / m.factorial := by
  have h := es_le (w := fun i => v i ^ 2) (fun i => sq_nonneg _) (m + 3)
  rw [hv, one_pow, fact3] at h
  have hm : (0 : ℝ) < m.factorial := by positivity
  have e0 := es_nonneg (w := fun i => v i ^ 2) (fun i => sq_nonneg _) (m + 3)
  simp only [mul_one]; change es (fun i => v i ^ 2) (m + 3) ≤ _
  rw [le_div_iff₀ hm]
  have h6 : (6 : ℝ) ≤ (m + 3) * ((m + 2) * (m + 1)) := by
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith [mul_nonneg this this]
  have := mul_le_mul_of_nonneg_right h6 (mul_nonneg hm.le e0)
  linarith

theorem wt_mark {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (m : ℕ) : ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * ∑ i ∈ S, h i ≤ (∑ i, v i ^ 2 * h i) / 2 / m.factorial := by
  have h1 := marked_le (w := fun i => v i ^ 2) (fun i => sq_nonneg _) hv.le hh (m + 3)
  rw [fact3] at h1
  have hm : (0 : ℝ) < m.factorial := by positivity
  set X := ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * ∑ i ∈ S, h i with hX
  have hX0 : 0 ≤ X := sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun i _ => hh i)
  have hm3 : (0 : ℝ) < m + 3 := by positivity
  push_cast at h1
  have h2 : (m + 2 : ℝ) * ((m + 1) * m.factorial) * X ≤ ∑ i, v i ^ 2 * h i := le_of_mul_le_mul_left (by linarith) hm3
  have h3 : (2 : ℝ) ≤ (m + 2) * (m + 1) := by
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_right h3 (mul_nonneg hm.le hX0)
  rw [le_div_iff₀ hm]; linarith

theorem wt_mark2 {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (m : ℕ) : ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * (S.card * ∑ i ∈ S, h i) ≤ 3 / 2 * (∑ i, v i ^ 2 * h i) / m.factorial := by
  have h1 := marked_le (w := fun i => v i ^ 2) (fun i => sq_nonneg _) hv.le hh (m + 3)
  rw [fact3] at h1
  have hm : (0 : ℝ) < m.factorial := by positivity
  have e : ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * (S.card * ∑ i ∈ S, h i) = (m + 3) * ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * ∑ i ∈ S, h i := by
    rw [mul_sum]; exact sum_congr rfl fun S hS => by rw [mem_lev.1 hS]; push_cast; ring
  rw [e]
  set X := ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * ∑ i ∈ S, h i with hX
  have hX0 : 0 ≤ X := sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun i _ => hh i)
  have hY : 0 ≤ ∑ i, v i ^ 2 * h i := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hh i)
  have hm3 : (0 : ℝ) < m + 3 := by positivity
  push_cast at h1
  have h2 : (m + 2 : ℝ) * ((m + 1) * m.factorial) * X ≤ ∑ i, v i ^ 2 * h i := le_of_mul_le_mul_left (by linarith) hm3
  have h3 : 2 * (m + 3 : ℝ) ≤ 3 * ((m + 2) * (m + 1)) := by
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_right h3 (mul_nonneg hm.le hX0)
  rw [le_div_iff₀ hm]; linarith

omit hv in
/-- The square of a sum over a set. -/
theorem sum_sq_le (S : Finset (Fin n)) (h : Fin n → ℝ) : (∑ i ∈ S, h i) ^ 2 ≤ S.card * ∑ i ∈ S, h i ^ 2 := sq_sum_le_card_mul_sum_sq

end
end Halfspace.Erasure.OP

import Common.Sums

/-! # The two common errors: the majorant and the selected factors -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem sin_eq_sinc (x : ℝ) : sin x = x * sinc x := by
  by_cases h : x = 0
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

theorem one_sub_sinc (x : ℝ) : 1 - sinc x ≤ x ^ 2 / 6 := by
  have key : ∀ x : ℝ, 0 < x → 1 - sinc x ≤ x ^ 2 / 6 := fun x hx => by
    have h := sin_gt_sub_cube hx
    rw [sinc_of_ne_zero hx.ne', sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hx]
    exact (le_of_eq (by ring)).trans h.le
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (-x) (by linarith); rwa [sinc_neg, neg_sq] at this
  · simp [h]
  · exact key x h

theorem prod_bounds (S : Finset (Fin n)) {a : Fin n → ℝ} (h : ∀ i, |a i| ≤ 1) : |∏ i ∈ S, a i| ≤ 1 ∧ 1 - ∏ i ∈ S, a i ≤ ∑ i ∈ S, (1 - a i) := by
  have h1 : ∀ S : Finset (Fin n), |∏ i ∈ S, a i| ≤ 1 := fun S => by rw [abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => h i
  refine ⟨h1 S, ?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h2 := (abs_le.1 (h i)).2
    have h3 := (abs_le.1 (h1 S)).2
    have h4 : a i * (1 - ∏ i ∈ S, a i) ≤ 1 * (1 - ∏ i ∈ S, a i) := mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith

theorem hh_eq (hp : 0 < p) (u : ℝ) : hh p u = u * sinc (u / √p) := by
  have := (sqrt_pos.2 hp).ne'
  rw [hh, sin_eq_sinc]; field_simp

theorem pr_eq (hp : 0 < p) (v : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    pr p v S t = t ^ S.card * (∏ i ∈ S, v i) * ((∏ i ∈ S, sinc (t * v i / √p)) * ∏ i ∈ univ \ S, ph p (t * v i)) := by
  rw [pr, prod_congr rfl fun i _ => hh_eq hp (t * v i), prod_mul_distrib, prod_mul_distrib, prod_const]; ring

theorem NN_abs (v : Fin n → ℝ) (t : ℝ) (F : Finset (Fin n) → ℝ) : (NN v t fun S => |F S|) = NN v t F := by simp only [NN, sq_abs]

/-- The first two errors, and the third as a norm. -/
theorem err_split (hp : 0 < p) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    √(Er p v T t) ≤ (π ^ 2 * t ^ 2 / (2 * T ^ 2) / √6 + t * √(B4 v / p / 6)) * (t ^ 3 * exp (-(9 / 20 * t ^ 2)))
      + NN v t fun S => (∏ i ∈ univ \ S, ph p (t * v i)) - exp (-t ^ 2 / 2) := by
  set e := exp (-t ^ 2 / 2) with he
  have he0 : 0 < e := exp_pos _
  set ψ := psi (t / T)
  have p0 : 0 ≤ ψ := psi_nonneg _
  have p1 : ψ ≤ 1 := psi_le_one _
  have p2 : 1 - ψ ≤ π ^ 2 * t ^ 2 / (2 * T ^ 2) := (one_sub_psi _).trans (le_of_eq (by field_simp))
  set s : Finset (Fin n) → ℝ := fun S => ∏ i ∈ S, sinc (t * v i / √p)
  have hs := fun S : Finset (Fin n) => prod_bounds S (a := fun i => sinc (t * v i / √p)) fun i => abs_sinc_le_one _
  have hs' : ∀ S, 0 ≤ 1 - s S := fun S => by linarith [(abs_le.1 (hs S).1).2]
  have h0 : √(Er p v T t) = NN v t fun S => ψ * (s S * ∏ i ∈ univ \ S, ph p (t * v i)) - e := by
    rw [Er, NN]; congr 1; refine sum_congr rfl fun S _ => ?_
    rw [pr_eq hp]; simp only [s, ψ, he]; ring
  rw [h0]
  have h1 : (NN v t fun S => ψ * (s S * ∏ i ∈ univ \ S, ph p (t * v i)) - e) ≤
      NN v t fun S => ((1 - ψ) * e + (1 - s S) * e) + |(∏ i ∈ univ \ S, ph p (t * v i)) - e| := by
    refine NN_mono v t fun S _ => ?_
    set q := ∏ i ∈ univ \ S, ph p (t * v i)
    have h2 : ψ * (s S * q) - e = ψ * s S * (q - e) - (ψ * (1 - s S) * e + (1 - ψ) * e) := by ring
    have h3 : |ψ * s S| ≤ 1 := by rw [abs_mul, abs_of_nonneg p0]; exact (mul_le_of_le_one_right p0 (hs S).1).trans p1
    have h4 : |ψ * s S * (q - e)| ≤ |q - e| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h3
    have h5 : 0 ≤ ψ * (1 - s S) * e + (1 - ψ) * e := by
      have := hs' S
      have : 0 ≤ 1 - ψ := by linarith
      positivity
    have h6 : ψ * (1 - s S) * e ≤ 1 * (1 - s S) * e := by have := hs' S; gcongr
    rw [h2]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h5]; linarith
  refine h1.trans ((NN_add _ _ _ _).trans (add_le_add ((NN_add _ _ _ _).trans ?_) (NN_abs v t _).le))
  · have hB := B4_nonneg v
    have k1 := NN_le v ht.le (F := fun _ => (1 - ψ) * e) (G := fun _ => 1) (D := ((1 - ψ) * e) ^ 2) (ρ := 1) (by positivity) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 6) (fun S _ => by simp) (wt_one hv)
    have k2 := NN_le v ht.le (F := fun S => (1 - s S) * e) (G := fun S => ∑ i ∈ S, v i ^ 2) (D := t ^ 2 / (3 * p) * e ^ 2) (ρ := 1) (K := B4 v / 2) (by positivity) zero_le_one (by positivity)
      (fun S _ => by
        have a1 := (hs S).2
        have a2 : ∑ i ∈ S, (1 - sinc (t * v i / √p)) ≤ t ^ 2 / (6 * p) * ∑ i ∈ S, v i ^ 2 := by
          rw [mul_sum]; refine sum_le_sum fun i _ => (one_sub_sinc _).trans (le_of_eq ?_)
          rw [div_pow, sq_sqrt hp.le]; field_simp
        have a3 : 1 - s S ≤ 2 := by linarith [(abs_le.1 (hs S).1).1]
        have a4 : (1 - s S) ^ 2 ≤ 2 * (t ^ 2 / (6 * p) * ∑ i ∈ S, v i ^ 2) := by
          rw [sq]; exact mul_le_mul a3 (a1.trans a2) (hs' S) zero_le_two
        rw [one_pow, mul_one, mul_pow]
        calc _ ≤ 2 * (t ^ 2 / (6 * p) * ∑ i ∈ S, v i ^ 2) * e ^ 2 := by gcongr
          _ = _ := by ring)
      (fun m => (wt_mark hv (fun i => sq_nonneg (v i)) m).trans (le_of_eq (by rw [B4]; congr 2; exact sum_congr rfl fun i _ => by ring)))
    have q1 : √(((1 - ψ) * e) ^ 2 * (1 / 6) * 1 ^ 3) = (1 - ψ) * e / √6 := by
      rw [one_pow, mul_one, sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg (by linarith) he0.le), sqrt_div zero_le_one, sqrt_one]; ring
    have q2 : √(t ^ 2 / (3 * p) * e ^ 2 * (B4 v / 2) * 1 ^ 3) = t * e * √(B4 v / p / 6) := by
      rw [show t ^ 2 / (3 * p) * e ^ 2 * (B4 v / 2) * 1 ^ 3 = (t * e) ^ 2 * (B4 v / p / 6) by field_simp; ring, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    have q3 : e * exp (1 * t ^ 2 / 20) = exp (-(9 / 20 * t ^ 2)) := by rw [he, ← exp_add]; congr 1; ring
    rw [q1] at k1; rw [q2] at k2
    refine (add_le_add k1 k2).trans ?_
    calc _ = ((1 - ψ) / √6 + t * √(B4 v / p / 6)) * (t ^ 3 * (e * exp (1 * t ^ 2 / 20))) := by ring
      _ ≤ _ := by rw [q3]; gcongr

end
end Halfspace.Erasure.OP

import Common.Err

/-! # The error at large frequencies, for every `p`: the majorant part and the Gaussian part separately -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem NN_gauss (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) : (NN v t fun _ => exp (-t ^ 2 / 2)) ≤ √(1 / 6) * (t ^ 3 * exp (-(9 / 20 * t ^ 2))) := by
  have k1 := NN_le v ht (F := fun _ => exp (-t ^ 2 / 2)) (G := fun _ => 1) (D := exp (-t ^ 2 / 2) ^ 2) (ρ := 1) (by positivity) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 6) (fun S _ => by simp) (wt_one hv)
  rw [one_pow, mul_one, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le] at k1
  refine k1.trans (le_of_eq ?_)
  rw [show exp (-(9 / 20 * t ^ 2)) = exp (-t ^ 2 / 2) * exp (1 * t ^ 2 / 20) by rw [← exp_add]; congr 1; ring]; ring

/-- The two parts of the error by their sizes. -/
theorem er_two (hv : ∑ i, v i ^ 2 = 1) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    √(Er p v T t) ≤ psi (t / T) * √(∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (1 / 10 : ℝ) ^ (S.card - 3) * pr p v S t ^ 2)
      + √(1 / 6) * (t ^ 3 * exp (-(9 / 20 * t ^ 2))) := by
  set s := univ.filter fun S : Finset (Fin n) => 3 ≤ S.card
  set w : Finset (Fin n) → ℝ := fun S => (1 / 10 : ℝ) ^ (S.card - 3)
  set x : Finset (Fin n) → ℝ := fun S => psi (t / T) * pr p v S t
  set y : Finset (Fin n) → ℝ := fun S => t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)
  have hw : ∀ S, 0 ≤ w S := fun S => by positivity
  have a0 : 0 ≤ ∑ S ∈ s, w S * x S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have b0 : 0 ≤ ∑ S ∈ s, w S * y S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have h1 : (∑ S ∈ s, w S * (x S * y S)) ^ 2 ≤ (∑ S ∈ s, w S * x S ^ 2) * ∑ S ∈ s, w S * y S ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) fun S _ => le_of_eq (by ring)
  rw [← sq_abs] at h1
  have h2 := le_sqrt_of_sq_le h1
  rw [sqrt_mul a0] at h2
  have h3 : √(Er p v T t) ≤ √(∑ S ∈ s, w S * x S ^ 2) + √(∑ S ∈ s, w S * y S ^ 2) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : Er p v T t = ∑ S ∈ s, w S * x S ^ 2 - 2 * ∑ S ∈ s, w S * (x S * y S) + ∑ S ∈ s, w S * y S ^ 2 := by
      rw [Er, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by simp only [w, x, y]; ring
    rw [e, add_sq, sq_sqrt a0, sq_sqrt b0]; linarith [neg_abs_le (∑ S ∈ s, w S * (x S * y S))]
  refine h3.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [show ∑ S ∈ s, w S * x S ^ 2 = psi (t / T) ^ 2 * ∑ S ∈ s, w S * pr p v S t ^ 2 by rw [mul_sum]; exact sum_congr rfl fun S _ => by simp only [x]; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (psi_nonneg _)]
  · refine le_trans (le_of_eq ?_) (NN_gauss hv ht)
    rw [NN]; congr 1; exact sum_congr rfl fun S _ => by simp only [w, y]; ring

/-- Outside the band only the Gaussian part is left. -/
theorem er_out (hv : ∑ i, v i ^ 2 = 1) {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) : √(Er p v T t) ≤ √(1 / 6) * (t ^ 3 * exp (-(9 / 20 * t ^ 2))) := by
  have h := er_two (p := p) hv T (hT.le.trans ht)
  rwa [psi_out (by rw [abs_of_nonneg (div_nonneg (hT.le.trans ht) hT.le)]; exact (one_le_div hT).2 ht), zero_mul, zero_add] at h

end
end Halfspace.Erasure.OP

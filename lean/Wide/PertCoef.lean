import Wide.PertMain
import Common.NormF.Int

/-! # The coefficient of `‖P‖²` in Lemma 3.1 with few Gaussian pieces (Section 5) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem abs_cos_le' (x : ℝ) : |cos x| ≤ 1 - x ^ 2 / 2 + 0.09 * x ^ 4 := by
  have key : ∀ x : ℝ, 0 ≤ x → |cos x| ≤ 1 - x ^ 2 / 2 + 0.09 * x ^ 4 := fun x hx => by
    refine abs_le'.2 ⟨(cos_upper4 x).trans (by have : 0 ≤ x ^ 4 := by positivity
                                               linarith), ?_⟩
    rcases le_total x (π / 2) with h | h
    · have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
      nlinarith [sq_nonneg (x ^ 2 - 2.78)]
    · have h1 := sin_le (x := x - π / 2) (by linarith)
      rw [sin_sub_pi_div_two] at h1
      nlinarith [sq_nonneg (x ^ 2 - 4.146), sq_nonneg (x - 2.03), pi_gt_d2]
  have := key |x| (abs_nonneg x)
  rwa [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring] at this

/-- One set of coefficients: the variance outside of at most `j` indices is kept. -/
theorem coef_term (hv : ∑ i, v i ^ 2 = 1) {j : ℕ} (hj : 0 < j) (S : Finset (Fin n)) (t : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ (∃ T : Finset (Fin n), T.card ≤ j ∧ s = ∑ i ∈ T, v i ^ 2) ∧
      1 / (4 / 5 : ℝ) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - |cos (t * v i)|) * (1 / 5)) ≤
        (5 / 4) ^ j * (25 / 16) ^ (S.card - j) * exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B4 v - s ^ 2 / j) * t ^ 4) := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.min_le_right j S.card)
  have hcj : T.card ≤ j := hc.le.trans (Nat.min_le_left _ _)
  refine ⟨∑ i ∈ T, v i ^ 2, sum_nonneg fun _ _ => sq_nonneg _, ⟨T, hcj, rfl⟩, ?_⟩
  set s := ∑ i ∈ T, v i ^ 2
  set f : Fin n → ℝ := fun i => 1 - (1 - |cos (t * v i)|) * (1 / 5) with hf
  have f0 : ∀ i, 4 / 5 ≤ f i := fun i => by simp only [hf]; linarith [abs_nonneg (cos (t * v i))]
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have cs : s ^ 2 / j ≤ ∑ i ∈ T, v i ^ 4 := by
    rw [div_le_iff₀ j0]
    have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => v i ^ 2)
    have h2 : (T.card : ℝ) * ∑ i ∈ T, (v i ^ 2) ^ 2 ≤ j * ∑ i ∈ T, (v i ^ 2) ^ 2 := by gcongr
    refine h.trans (h2.trans (le_of_eq ?_)); rw [mul_comm]; congr 1; exact sum_congr rfl fun i _ => by ring
  -- the product outside of `T`
  have h1 : ∏ i ∈ univ \ T, f i ≤ exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B4 v - s ^ 2 / j) * t ^ 4) := by
    calc _ ≤ ∏ i ∈ univ \ T, exp (-(1 / 10 * t ^ 2) * v i ^ 2 + 0.018 * t ^ 4 * v i ^ 4) :=
          prod_le_prod₀ (fun i _ => by linarith [f0 i]) fun i _ => by
            have h := abs_cos_le' (t * v i)
            have h2 := add_one_le_exp (-(1 / 10 * t ^ 2) * v i ^ 2 + 0.018 * t ^ 4 * v i ^ 4)
            refine le_trans ?_ h2
            simp only [hf]; rw [mul_pow, mul_pow] at h; linarith
      _ = exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B4 v - ∑ i ∈ T, v i ^ 4) * t ^ 4) := by
          rw [← exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
          have a := sum_sdiff (subset_univ T) (f := fun i => v i ^ 2)
          have b := sum_sdiff (subset_univ T) (f := fun i => v i ^ 4)
          rw [hv] at a; rw [B4, ← b]; congr 1
          rw [show 1 - s = ∑ i ∈ univ \ T, v i ^ 2 by linarith]; ring
      _ ≤ _ := by gcongr
  -- the factors of `S` outside of `T`
  have h2 : (4 / 5 : ℝ) ^ (S.card - T.card) * ∏ i ∈ univ \ S, f i ≤ ∏ i ∈ univ \ T, f i := by
    have e : univ \ T = (univ \ S) ∪ (S \ T) := by ext i; simp only [mem_sdiff, mem_univ, true_and, mem_union]; have := @hT i; tauto
    rw [e, prod_union (disjoint_left.2 fun i h h' => (mem_sdiff.1 h).2 (mem_sdiff.1 h').1), mul_comm, ← card_sdiff_of_subset hT, ← prod_const]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => f0 i) (prod_nonneg fun i _ => by linarith [f0 i])
  have hd : S.card - T.card = S.card - j := by omega
  have hle : T.card ≤ S.card := card_le_card hT
  rw [hd] at h2
  have e1 : (4 / 5 : ℝ) ^ S.card = (4 / 5) ^ T.card * (4 / 5) ^ (S.card - j) := by rw [← pow_add]; congr 1; omega
  have e2 : (5 / 4 : ℝ) ^ T.card ≤ (5 / 4) ^ j := pow_le_pow_right₀ (by norm_num) hcj
  have e3 : ∀ m : ℕ, 1 / (4 / 5 : ℝ) ^ m = (5 / 4) ^ m := fun m => by rw [one_div, ← inv_pow]; norm_num
  have e4 : (25 / 16 : ℝ) ^ (S.card - j) = (5 / 4) ^ (S.card - j) * (5 / 4) ^ (S.card - j) := by rw [← mul_pow]; norm_num
  have h3 : ∏ i ∈ univ \ S, f i ≤ (5 / 4) ^ (S.card - j) * ∏ i ∈ univ \ T, f i := by
    rw [← e3, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact h2
  have P0 : 0 ≤ ∏ i ∈ univ \ T, f i := prod_nonneg fun i _ => by linarith [f0 i]
  calc _ = (5 / 4) ^ T.card * (5 / 4) ^ (S.card - j) * ∏ i ∈ univ \ S, f i := by rw [e3, ← pow_add]; congr 2; omega
    _ ≤ (5 / 4) ^ j * (5 / 4) ^ (S.card - j) * ((5 / 4) ^ (S.card - j) * ∏ i ∈ univ \ T, f i) := by
        refine mul_le_mul (by gcongr) h3 (prod_nonneg fun i _ => by linarith [f0 i]) (by positivity)
    _ = (5 / 4) ^ j * (25 / 16) ^ (S.card - j) * ∏ i ∈ univ \ T, f i := by rw [e4]; ring
    _ ≤ _ := by gcongr

end
end Halfspace.Erasure.Wide

import Common.Err
import Wide.StarK
import Wide.StarPoly

/-! # The selected factors: `(1 - ∏_S a_i)² ≤ Σ_S x_i² / 8` for `a_i = sinc x_i / φ_i`, `φ_i = 1 - p (1 - cos x_i)`, `p ≤ 1/20` -/
namespace Halfspace.Erasure.Wide
open Real Finset OP
noncomputable section

/-- `(1 - e^(-s))² ≤ 5 s / 12`. -/
theorem sq_exp_le {s : ℝ} (hs : 0 ≤ s) : (1 - exp (-s)) ^ 2 ≤ 5 / 12 * s := by
  have h0 : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h1 : 0 < exp (-s) := exp_pos _
  rcases le_or_gt (12 / 5) s with h | h
  · nlinarith
  rcases le_or_gt (39 / 25) s with h' | h'
  · -- `e^(-s) ≥ e^(-2) (3 - s)`
    have h2 : exp (-2) * (3 - s) ≤ exp (-s) := by
      have := add_one_le_exp (2 - s)
      calc _ ≤ exp (-2) * exp (2 - s) := by gcongr; linarith
        _ = _ := by rw [← exp_add]; congr 1; ring
    have h3 : (0.1353 : ℝ) ≤ exp (-2) := by
      have a1 : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
      have a2 : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := by have := exp_pos 1; gcongr; exact exp_one_lt_d9.le
      rw [exp_neg, a1, le_inv_comm₀ (by norm_num) (by positivity)]; refine a2.trans ?_; norm_num
    have h4 : 0.1353 * (3 - s) ≤ exp (-s) := (mul_le_mul_of_nonneg_right h3 (by linarith)).trans h2
    have h5 : (1 - exp (-s)) ^ 2 ≤ (1 - 0.1353 * (3 - s)) ^ 2 := by gcongr
    refine h5.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h.le)]
  · -- the polynomial of degree 5
    have h3 : 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120 ≤ exp (-s) := by
      have k := mono0 (f := fun s => 1 - exp s * (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)) (f' := fun s => s ^ 5 * exp s / 120) (fun x => by
        refine ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_exp x).mul ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)))).congr_deriv ?_
        simp only [id, Pi.add_apply, Pi.sub_apply]; push_cast; ring) (by simp) (fun x hx => by positivity) hs
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos s)]; linarith
    have h5 : 0 ≤ s - s ^ 2 / 2 + s ^ 3 / 6 - s ^ 4 / 24 + s ^ 5 / 120 := by
      have : 0 ≤ s * (1 - s / 2) := mul_nonneg hs (by linarith)
      have : 0 ≤ s ^ 3 * (1 / 6 - s / 24) := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ s ^ 5 := by positivity
      linarith
    have h6 : (1 - exp (-s)) ^ 2 ≤ (s - s ^ 2 / 2 + s ^ 3 / 6 - s ^ 4 / 24 + s ^ 5 / 120) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    refine h6.trans ?_
    have := mul_nonneg hs (pS1 hs h'.le)
    nlinarith only [this]

/-- The even estimates follow from those for positive arguments. -/
theorem even_of {P : ℝ → Prop} (h0 : P 0) (h : ∀ x, 0 < x → P x) (hn : ∀ x, P x → P (-x)) (x : ℝ) : P x := by
  rcases lt_trichotomy x 0 with h1 | h1 | h1
  · have := hn _ (h (-x) (by linarith)); rwa [neg_neg] at this
  · rwa [h1]
  · exact h x h1

theorem sinc_le_inv {x : ℝ} (hx : 0 < x) : |sinc x| ≤ 1 / x := by
  rw [sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]; gcongr; exact abs_sin_le_one x

/-- `sinc x ≥ e^(-3 x² / 10)` for `x² ≤ 8`. -/
theorem sinc_ge {x : ℝ} (hx : x ^ 2 ≤ 8) : exp (-(3 / 10 * x ^ 2)) ≤ sinc x := by
  revert hx
  refine even_of (P := fun x => x ^ 2 ≤ 8 → exp (-(3 / 10 * x ^ 2)) ≤ sinc x) (by simp) (fun x h0 hx => ?_) (fun x h hx => by rw [neg_sq] at hx ⊢; rw [sinc_neg]; exact h hx) x
  rw [sinc_of_ne_zero h0.ne', le_div_iff₀ h0]
  have h1 := sin_lo7 h0.le
  set y := x ^ 2 with hy
  have y0 : 0 < y := by positivity
  have h2 : exp (-(3 / 10 * y)) ≤ 1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 := by
    have k := sum_le_exp_of_nonneg (x := 3 / 10 * y) (by positivity) 6
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at k
    push_cast at k
    have h3 := mul_nonneg y0.le (pS2 y0.le hx)
    have h4 : 0 ≤ 1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 := by
      nlinarith [mul_nonneg y0.le (sub_nonneg.2 hx), mul_nonneg (mul_nonneg y0.le (sub_nonneg.2 hx)) (sub_nonneg.2 hx), sq_nonneg (y - 8), sq_nonneg y]
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h5 := mul_le_mul_of_nonneg_left k h4
    nlinarith only [h3, h5]
  calc _ ≤ (1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040) * x := by gcongr
    _ = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by rw [hy]; ring
    _ ≤ _ := h1

variable {p : ℝ}

/-- One factor of the characteristic function in the variable `x`. -/
def fc (p x : ℝ) : ℝ := 1 - p * (1 - cos x)

theorem fc_range (hp : 0 < p) (hp1 : p ≤ 1 / 20) (x : ℝ) : 9 / 10 ≤ fc p x ∧ fc p x ≤ 1 := by
  have h1 := neg_one_le_cos x
  have h2 := cos_le_one x
  have h3 : p * (1 - cos x) ≤ 1 / 20 * 2 := mul_le_mul hp1 (by linarith) (by linarith) (by norm_num)
  have h4 : 0 ≤ p * (1 - cos x) := mul_nonneg hp.le (by linarith)
  unfold fc; constructor <;> linarith

theorem fc_low (hp1 : p ≤ 1 / 20) (x : ℝ) : 1 - x ^ 2 / 40 ≤ fc p x := by
  have h2 := one_sub_sq_div_two_le_cos (x := x)
  have h3 : p * (1 - cos x) ≤ 1 / 20 * (x ^ 2 / 2) := mul_le_mul hp1 (by linarith) (by linarith [cos_le_one x]) (by norm_num)
  unfold fc; linarith

theorem ratio_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (x : ℝ) : |sinc x / fc p x| ≤ 1 := by
  have h0 := fc_range hp hp1 x
  have hf : 0 < fc p x := by linarith
  rw [abs_div, abs_of_pos hf, div_le_one hf]
  have h1 := fc_low hp1 x
  revert h0 h1
  generalize hf' : fc p x = f
  intro h0 h1
  clear hf hf' 
  revert h1
  refine even_of (P := fun x => 1 - x ^ 2 / 40 ≤ f → |sinc x| ≤ f) (by simp) (fun x hx h1 => ?_) (fun x h h1 => by rw [neg_sq] at h1; rw [sinc_neg]; exact h h1) x
  rcases le_or_gt x (10 / 9) with h | h
  · have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [pi_gt_three])
    rw [sinc_of_ne_zero hx.ne', abs_of_nonneg (by positivity)]
    have h2 : sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by rw [div_le_iff₀ hx]; exact (sin_up5 hx.le).trans (le_of_eq (by ring))
    refine h2.trans (le_trans ?_ h1)
    have : x ^ 2 ≤ (10 / 9) ^ 2 := by gcongr
    nlinarith [sq_nonneg x]
  · refine (sinc_le_inv hx).trans (le_trans ?_ h0.1)
    rw [div_le_iff₀ hx]; linarith

/-- A negative factor. -/
theorem ratio_neg (hp : 0 < p) (hp1 : p ≤ 1 / 20) {x : ℝ} (h : sinc x < 0) : (1 - sinc x / fc p x) ^ 2 ≤ x ^ 2 / 8 := by
  have h0 := fc_range hp hp1 x
  revert h h0
  generalize fc p x = f
  intro h h0
  have hf : 0 < f := by linarith [h0.1]
  revert h
  refine even_of (P := fun x => sinc x < 0 → (1 - sinc x / f) ^ 2 ≤ x ^ 2 / 8) (fun h => by simp at h; linarith) (fun x hx h => ?_) (fun x h h1 => by rw [sinc_neg] at h1 ⊢; rw [neg_sq]; exact h h1) x
  have hpi : π < x := by
    by_contra hc; push Not at hc
    have := sin_nonneg_of_nonneg_of_le_pi hx.le hc
    rw [sinc_of_ne_zero hx.ne'] at h
    exact absurd h (not_lt.2 (by positivity))
  have h2 : -(sinc x) / f ≤ -(sinc x) * (10 / 9) := by
    rw [div_le_iff₀ hf]; have := mul_le_mul_of_nonneg_left h0.1 (by linarith : 0 ≤ -(sinc x) * (10 / 9)); linarith
  have h3 : 0 ≤ -(sinc x) / f := div_nonneg (by linarith) hf.le
  have key : ∀ q : ℝ, -(sinc x) ≤ q → (1 + q * (10 / 9)) ^ 2 ≤ x ^ 2 / 8 → (1 - sinc x / f) ^ 2 ≤ x ^ 2 / 8 := fun q h4 h5 => by
    refine le_trans (pow_le_pow_left₀ ?_ ?_ 2) h5
    · linarith [neg_div f (sinc x)]
    · linarith [neg_div f (sinc x)]
  have p1 := pi_gt_d4
  rcases le_or_gt x 3.7 with h4 | h4
  · refine key ((x - π) / x) ?_ ?_
    · rw [sinc_of_ne_zero hx.ne', ← neg_div]; gcongr
      have := sin_le (x := x - π) (by linarith); rw [sin_sub_pi] at this; exact this
    · have h5 : (x - π) / x ≤ (x - 3.1415) / 3.1415 := by
        rw [div_le_div_iff₀ hx (by norm_num)]; nlinarith
      have h6 : 0 ≤ (x - π) / x := div_nonneg (by linarith) hx.le
      calc _ ≤ (1 + (x - 3.1415) / 3.1415 * (10 / 9)) ^ 2 := by gcongr
        _ ≤ (0.3535 * x) ^ 2 := by
          refine pow_le_pow_left₀ ?_ ?_ 2
          · have : 0 ≤ (x - 3.1415) / 3.1415 := div_nonneg (by linarith) (by norm_num)
            positivity
          · norm_num at h4 p1 ⊢; linarith
        _ ≤ _ := by nlinarith [sq_nonneg x]
  · refine key (1 / x) (by linarith [sinc_le_inv hx, neg_abs_le (sinc x)]) ?_
    have h5 : 1 / x ≤ 1 / 3.7 := by gcongr
    have h6 : 0 < 1 / x := by positivity
    have h7 : (1 + 1 / x * (10 / 9)) ^ 2 ≤ (1 + 1 / 3.7 * (10 / 9)) ^ 2 := by gcongr
    have h8 : (3.7 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    norm_num at h7 h8 ⊢; linarith

variable {ι : Type*} [DecidableEq ι]

theorem sel_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (S : Finset ι) (x : ι → ℝ) : (1 - ∏ i ∈ S, sinc (x i) / fc p (x i)) ^ 2 ≤ (∑ i ∈ S, x i ^ 2) / 8 := by
  set a : ι → ℝ := fun i => sinc (x i) / fc p (x i) with ha
  have a1 : ∀ i, |a i| ≤ 1 := fun i => ratio_le hp hp1 (x i)
  have hA : |∏ i ∈ S, a i| ≤ 1 := by rw [abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => a1 i
  have hA' := abs_le.1 hA
  have single : ∀ i ∈ S, x i ^ 2 ≤ ∑ i ∈ S, x i ^ 2 := fun i hi => single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) hi
  rcases lt_or_ge (∏ i ∈ S, a i) 0 with h | h
  · obtain ⟨i, hi, hn⟩ : ∃ i ∈ S, a i < 0 := by
      by_contra hc; push Not at hc
      exact absurd (prod_nonneg hc) (not_le.2 h)
    have h1 : |∏ i ∈ S, a i| ≤ |a i| := by
      rw [← mul_prod_erase S a hi, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => a1 i
    rw [abs_of_neg h, abs_of_neg hn] at h1
    have h2 : sinc (x i) < 0 := by
      have := fc_range hp hp1 (x i)
      by_contra hc; push Not at hc
      exact absurd (div_nonneg hc (by linarith)) (not_le.2 hn)
    have h3 := ratio_neg hp hp1 h2
    have h4 := single i hi
    refine le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) (h3.trans (by linarith))
  · rcases le_or_gt 8 (∑ i ∈ S, x i ^ 2) with h8 | h8
    · refine le_trans (pow_le_one₀ (by linarith) (by linarith)) (by linarith)
    · have h1 : exp (-(3 / 10 * ∑ i ∈ S, x i ^ 2)) ≤ ∏ i ∈ S, a i := by
        rw [mul_sum, ← sum_neg_distrib, exp_sum]
        refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i hi => ?_
        have h2 := sinc_ge (x := x i) ((single i hi).trans h8.le)
        have h3 := fc_range hp hp1 (x i)
        have h4 : 0 ≤ sinc (x i) := (exp_pos _).le.trans h2
        refine h2.trans ((le_div_iff₀ (by linarith)).2 (mul_le_of_le_one_right h4 h3.2))
      have h5 : 0 ≤ ∑ i ∈ S, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have h6 := sq_exp_le (s := 3 / 10 * ∑ i ∈ S, x i ^ 2) (by positivity)
      refine le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) (h6.trans (by linarith))

end
end Halfspace.Erasure.Wide

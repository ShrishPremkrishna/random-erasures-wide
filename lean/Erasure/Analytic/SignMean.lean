import Erasure.Analytic.Bias
import Erasure.Analytic.Edge

/-!
# The distribution estimate for biased bits (Lemma 6.3)

For every shift the mean of the sign differs from the normal value by at most `3.3 r`, `r = 2 √B / √(1 - θ)`.
-/
namespace Halfspace.Analytic
open Real Finset Halfspace.Noise
noncomputable section
variable {n : ℕ} {a τ : Fin n → ℝ} {θ r : ℝ}

lemma Unit.sum_abs (h : Unit a τ θ) (hr : 0 < r) (hB : 4 * ∑ i, a i ^ 2 * (1 - θ) * a i ^ 2 ≤ r ^ 2) :
    ∑ i, a i ^ 2 * (1 - θ) * |a i| ≤ r / 2 := by
  have hθ : 0 < 1 - θ := sub_pos.2 h.lt
  have h1 : ∑ i, a i ^ 2 * (1 - θ) * |a i| ≤
      ∑ i, (1 / r * (a i ^ 2 * (1 - θ) * a i ^ 2) + r / 4 * (a i ^ 2 * (1 - θ))) :=
    sum_le_sum fun i _ => by
      have h2 : |a i| ≤ 1 / r * a i ^ 2 + r / 4 := by
        have h3 := sq_nonneg (|a i| - r / 2)
        rw [sub_sq, sq_abs] at h3
        rw [← sub_nonneg, show 1 / r * a i ^ 2 + r / 4 - |a i| = (a i ^ 2 - 2 * |a i| * (r / 2) + (r / 2) ^ 2) / r by
          field_simp; ring]
        positivity
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a i ^ 2 * (1 - θ) by positivity)
      linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.one] at h1
  have h4 : 1 / r * ∑ i, a i ^ 2 * (1 - θ) * a i ^ 2 ≤ 1 / r * (r ^ 2 / 4) := by gcongr; linarith
  have h5 : 1 / r * (r ^ 2 / 4) = r / 4 := by field_simp
  linarith

theorem Unit.sign_mean (h : Unit a τ θ) (hr : 0 < r)
    (hB : 4 * ∑ i, a i ^ 2 * (1 - θ) * a i ^ 2 ≤ r ^ 2) (z : ℝ) :
    |Eb τ (fun y => Real.sign (cen a τ y - z)) + Q1 z| ≤ 3.3 * r := by
  have hθ : 0 < 1 - θ := sub_pos.2 h.lt
  set c := fun i => a i ^ 2 * (1 - θ) with hc
  have hc0 (i : Fin n) : 0 ≤ c i := by unfold c; positivity
  let S := fun y => cen a τ y * sol z (cen a τ y) - Real.sign (cen a τ y - z) - Q1 z
  let D := fun (i : Fin n) (y : Cube n) => a i * (1 - τ i ^ 2) *
    (sg (y i) * (sol z (cen a τ y) - sol z (cen a τ y - 2 * a i * sg (y i))) / 2)
  have hi (i : Fin n) : Eb τ (fun y => |D i y - c i * S y|) ≤
      4.6 * (c i * |a i|) + c i * Eb τ (jump a τ z i) := by
    have h1 := Eb_mono (F := fun y => |D i y - c i * S y|) (G := fun y => 2 * c i * |a i| * |cen a τ y| +
      (2.6 * c i * |a i| + c i * jump a τ z i y)) h.le fun y => by
        have h2 := sol_step z (cen a τ y) (2 * a i * sg (y i))
        have hs := sg_sq (y i)
        have ha : |2 * a i * sg (y i)| = 2 * |a i| := by rw [abs_mul, abs_mul, abs_sg, abs_two, mul_one]
        have h3 : D i y - c i * S y = a i * (1 - θ) * sg (y i) / 2 *
            (sol z (cen a τ y) - sol z (cen a τ y - 2 * a i * sg (y i)) -
            2 * a i * sg (y i) * (cen a τ y * sol z (cen a τ y) - Real.sign (cen a τ y - z) - Q1 z)) := by
          simp only [D, S, c, h.sq]
          linear_combination (a i ^ 2 * (1 - θ) *
            (cen a τ y * sol z (cen a τ y) - Real.sign (cen a τ y - z) - Q1 z)) * hs
        have h4 : |a i * (1 - θ) * sg (y i) / 2| = |a i| * (1 - θ) / 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_sg, abs_of_pos hθ, abs_two, mul_one]
        rw [ha, ← jump] at h2
        rw [h3, abs_mul, h4]
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        rw [show (2 * a i * sg (y i)) ^ 2 = 4 * |a i| ^ 2 by rw [sq_abs]; linear_combination 4 * a i ^ 2 * hs]
        simp only [c, ← sq_abs (a i)]
        ring
    rw [Eb_add τ (fun y => 2 * c i * |a i| * |cen a τ y|), Eb_mul,
      Eb_add τ (fun _ => 2.6 * c i * |a i|), Eb_const, Eb_mul] at h1
    have h7 := mul_le_mul_of_nonneg_left h.first (show 0 ≤ 2 * c i * |a i| by have := hc0 i; positivity)
    linarith
  have hsum : Eb τ (fun y => Real.sign (cen a τ y - z)) + Q1 z = ∑ i, Eb τ (fun y => D i y - c i * S y) := by
    have h1 := stein_id a a τ (sol z)
    have h2 : ∑ i, Eb τ (fun y => D i y - c i * S y) = ∑ i, (Eb τ (D i) - c i * Eb τ S) :=
      sum_congr rfl fun i _ => by rw [Eb_sub τ (D i) (fun y => c i * S y), Eb_mul τ S]
    rw [h2, sum_sub_distrib, ← sum_mul, h.one, one_mul, ← h1]
    simp only [S]
    rw [Eb_sub τ (fun y => cen a τ y * sol z (cen a τ y) - Real.sign (cen a τ y - z)),
      Eb_sub τ (fun y => cen a τ y * sol z (cen a τ y)), Eb_const]
    ring
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (abs_Eb_le h.le _).trans (hi i)).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  have h1 := h.sum_abs hr hB
  have h2 := h.jump_sum (half_pos hr) (fun _ => 1) z
  have h3 : (∑ i, a i ^ 2 * (1 - θ) * a i ^ 2) / (r / 2) ≤ r / 2 := by
    rw [div_le_iff₀ (half_pos hr)]; nlinarith
  simp only [one_mul, one_pow] at h2
  linarith

end
end Halfspace.Analytic

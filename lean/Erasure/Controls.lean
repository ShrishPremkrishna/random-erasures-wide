import Erasure.Statement

/-! The bound fails for constants, for every range of `p`, and it fails for a single coordinate at `p = 99/100`. -/
namespace ErasureStatement
open Real Finset
noncomputable section

theorem not_unbalancedMean {p₀ : ℝ} (h0 : 0 < p₀) : ¬ unbalancedMean p₀ := by
  intro h
  have h1 := h 0 (min p₀ 1) (by positivity) (min_le_left _ _) (fun _ => 1) (by simp)
  have e : ∀ (I : Finset (Fin 0)) (x : Fin 0 → Bool), condMean (fun _ => (1 : ℝ)) I x = 1 := fun I x => by
    simp [condMean, filter_true_of_mem]
  simp only [Phi, e] at h1
  rw [Fintype.sum_eq_single ∅ fun I hI => absurd (Subsingleton.elim I ∅) hI] at h1
  simp only [mean, prob] at h1
  norm_num at h1
  have h2 : arcsin √(min p₀ 1) ≤ π / 2 := arcsin_le_pi_div_two _
  have h3 : 2 / π * arcsin √(min p₀ 1) ≤ 2 / π * (π / 2) := by gcongr
  rw [show 2 / π * (π / 2) = 1 by field_simp] at h3
  linarith

theorem not_oddMean_large : ¬ oddMean (99 / 100) := by
  intro h
  have h1 := h 1 (99 / 100) (by norm_num) le_rfl (fun x => if x 0 then 1 else -1) (fun x => by cases h : x 0 <;> simp [h])
    (fun x => by cases x 0 <;> simp)
  have h2 : 99 / 100 ≤ Phi (99 / 100) (fun x : Fin 1 → Bool => if x 0 then 1 else -1) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (fun I _ => ?_) (mem_univ {0}))
    · have e : ∀ x : Fin 1 → Bool, |condMean (fun x => if x 0 then (1 : ℝ) else -1) {0} x| = 1 := fun x => by
        have : (univ.filter fun y : Fin 1 → Bool => ∀ i ∈ ({0} : Finset (Fin 1)), y i = x i) = {x} := by
          ext y; simp [funext_iff]
        rw [condMean, this]; cases h : x 0 <;> simp [h]
      simp only [e]; simp [mean, prob]
    · exact mul_nonneg (by unfold prob; positivity) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have h3 : √(99 / 100 : ℝ) ≤ sin (99 / 100 * (π / 2)) := by
    rw [show 99 / 100 * (π / 2) = π / 2 - π / 200 by ring, sin_pi_div_two_sub]
    have h4 := one_sub_sq_div_two_le_cos (x := π / 200)
    have h5 : √(99 / 100 : ℝ) ≤ 0.995 := by rw [sqrt_le_left (by norm_num)]; norm_num
    nlinarith [pi_pos, pi_lt_d2]
  have h4 : arcsin √(99 / 100) ≤ 99 / 100 * (π / 2) :=
    (monotone_arcsin h3).trans (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])).le
  have h5 : 2 / π * arcsin √(99 / 100) ≤ 2 / π * (99 / 100 * (π / 2)) := by gcongr
  rw [show 2 / π * (99 / 100 * (π / 2)) = 99 / 100 by field_simp] at h5
  linarith

end
end ErasureStatement

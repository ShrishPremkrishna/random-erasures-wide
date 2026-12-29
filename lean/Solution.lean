import Challenge
import Wide.Join

/-! # The statements of `Challenge.lean`

The proof is in `Wide/`, `Common/` and `Erasure/`, for the statements of `Erasure/Statement.lean`. Both files use mathlib alone and define the mean, the conditional mean and `V_p` in the same way. Here the first follow from
the second. The altered statement of `Challenge.lean`, without the mean zero, is refuted. -/
namespace RandomErasures
open Finset Real Halfspace

theorem verifiedMain : main :=
  ⟨fun n p h0 h1 f hf hm => ErasureStatement.balancedMean_fiftieth n p h0 h1 f hm hf,
    fun n p h0 h1 f hf ho => ErasureStatement.oddMean_twentieth n p h0 h1 f ho hf⟩

theorem verifiedPredictions : mainPredictions :=
  fun n p h0 h1 f hf hm g hg hd => ErasureStatement.balancedFamily_fiftieth n p h0 h1 f hm hf g hg hd

theorem verifiedConjecture : conjecture := fun p h0 _ h1 n _ f hf hm =>
  ErasureStatement.refinedNICD_fiftieth n p h0 h1 f hf hm

theorem verifiedCorollary : corollary := fun r h0 h1 n a t b hb => ErasureStatement.halfspaces_ninetenths r h0 h1 n a t b hb

theorem half_sign {n : ℕ} (a : Fin n → ℝ) (t : ℝ) {b : ℝ} (hb : b = 1 ∨ b = -1) (x : Fin n → Bool) : half a t b x = 1 ∨ half a t b x = -1 := by
  unfold half
  split_ifs with h
  · exact hb
  · rcases lt_or_gt_of_ne (sub_ne_zero.2 h) with h | h
    · exact Or.inr (Real.sign_of_neg h)
    · exact Or.inl (Real.sign_of_pos h)

/-- For values `1` and `-1` the probability of a change is `(1 - S_{1-2ε}(f)) / 2`. -/
theorem change_eq {n : ℕ} (ε : ℝ) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    change ε f = (1 - stability (1 - 2 * ε) f) / 2 := by
  have h1 : stability (1 - 2 * ε) f = Erasure.EI ε fun I => Ex fun x => f x * f (Erasure.flip I x) := (Erasure.stab_flip ε f).symm
  have h2 (I : Finset (Fin n)) : (Ex fun x => if f x = f (Erasure.flip I x) then (0 : ℝ) else 1) = (1 - Ex fun x => f x * f (Erasure.flip I x)) / 2 := by
    rw [← Ex_const (n := n) 1, ← Ex_sub, ← Ex_div]
    refine Ex_congr fun x => ?_
    rcases hf x with h | h <;> rcases hf (Erasure.flip I x) with h' | h' <;> rw [h, h'] <;> norm_num
  have h3 : change ε f = Erasure.EI ε fun I => Ex fun x => if f x = f (Erasure.flip I x) then (0 : ℝ) else 1 :=
    sum_congr rfl fun I _ => congrArg₂ (· * ·) (Erasure.prob_eq ε I) (Erasure.mean_eq _)
  rw [h3, h1, Erasure.EI_congr h2, Erasure.EI_div, Erasure.EI_sub, Erasure.EI_const]

theorem verifiedFlips : corollaryFlips := fun ε h0 h1 n a t b hb => by
  have h2 := verifiedCorollary (1 - 2 * ε) (by linarith) (by linarith) n a t b hb
  have h3 := Erasure.G_double h0.le (by linarith : ε ≤ 1)
  unfold Erasure.G at h3
  rw [change_eq ε (half_sign a t hb)]
  linarith

theorem not_withoutBalance : ¬ withoutBalance := fun g =>
  ErasureStatement.not_unbalancedMean (p₀ := 1 / 50) (by norm_num) fun n p h0 h1 f hf => g n p h0 h1 f hf

end RandomErasures

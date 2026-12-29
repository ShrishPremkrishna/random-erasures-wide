import Erasure.Analytic.Bias

/-!
# Concentration of a sum of biased bits (Lemma 6.2, the second bound)

`Pr (|W - z| ≤ w) ≤ w + R` with `R ^ 2 = (1 + θ) ∑ c i a i ^ 2`, that is `w + √((1+θ)/(1-θ)) √B`.
-/
namespace Halfspace.Analytic
open Real Finset
noncomputable section
variable {n : ℕ} {a τ : Fin n → ℝ} {θ r : ℝ}

/-- The clipped line. -/
def clip (z w y : ℝ) : ℝ := max (-w) (min w (y - z))

lemma clip_mono (z w : ℝ) : Monotone (clip z w) := fun x y h =>
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma clip_abs {z w : ℝ} (hw : 0 ≤ w) (y : ℝ) : |clip z w y| ≤ w :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_in {z w y : ℝ} (h : |y - z| ≤ w) : clip z w y = y - z := by
  rw [abs_le] at h; rw [clip, min_eq_right h.2, max_eq_right h.1]

def ind (z w y : ℝ) : ℝ := if |y - z| ≤ w then 1 else 0

lemma ind_nonneg (z w y : ℝ) : 0 ≤ ind z w y := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (z w y : ℝ) : ind z w y ≤ 1 := by unfold ind; split_ifs <;> norm_num

/-- One pair of endpoints `x ≤ y`, with the probability `p` of the lower one. -/
lemma pair_low {z w w' x y p : ℝ} (hw : w < w') (hxy : x ≤ y) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (y - x) * (p * ind z w x + (1 - p) * ind z w y) - (clip z w' y - clip z w' x) ≤
      (y - x) * (p * (|Real.sign (x - (z + w')) - Real.sign (y - (z + w'))| / 2) +
        (1 - p) * (|Real.sign (x - (z - w')) - Real.sign (y - (z - w'))| / 2)) := by
  have hm := clip_mono z w' hxy
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  have hp : 0 ≤ 1 - p := by linarith
  set J := |Real.sign (x - (z + w')) - Real.sign (y - (z + w'))| / 2
  set J' := |Real.sign (x - (z - w')) - Real.sign (y - (z - w'))| / 2
  have hJ : 0 ≤ J := by positivity
  have hJ' : 0 ≤ J' := by positivity
  have hq : 0 ≤ (y - x) * (p * J + (1 - p) * J') := by positivity
  by_cases hx : |x - z| ≤ w <;> by_cases hy : |y - z| ≤ w
  · rw [clip_in (hx.trans hw.le), clip_in (hy.trans hw.le)]
    have := mul_le_mul_of_nonneg_left (show p * ind z w x + (1 - p) * ind z w y ≤ 1 by
      nlinarith [ind_le_one z w x, ind_le_one z w y]) hd
    linarith
  · have e1 : ind z w x = 1 := ite_eq_left hx
    have e2 : ind z w y = 0 := ite_eq_right hy
    rw [e1, e2]
    by_cases hy' : |y - z| ≤ w'
    · rw [clip_in (hx.trans hw.le), clip_in hy']
      nlinarith
    · have hx2 := abs_le.1 hx
      have h3 : z + w' < y := by
        by_contra h; exact hy' (abs_le.2 ⟨by linarith, by linarith [not_lt.1 h]⟩)
      have : J = 1 := by
        simp only [J]
        rw [Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith)]; norm_num
      rw [this]
      nlinarith [mul_nonneg hd (mul_nonneg hp hJ')]
  · have e1 : ind z w y = 1 := ite_eq_left hy
    have e2 : ind z w x = 0 := ite_eq_right hx
    rw [e1, e2]
    by_cases hx' : |x - z| ≤ w'
    · rw [clip_in (hy.trans hw.le), clip_in hx']
      nlinarith
    · have hy2 := abs_le.1 hy
      have h3 : x < z - w' := by
        by_contra h; exact hx' (abs_le.2 ⟨by linarith [not_lt.1 h], by linarith⟩)
      have : J' = 1 := by
        simp only [J']
        rw [Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith)]; norm_num
      rw [this]
      nlinarith [mul_nonneg hd (mul_nonneg h0 hJ)]
  · have e1 : ind z w x = 0 := ite_eq_right hx
    have e2 : ind z w y = 0 := ite_eq_right hy
    rw [e1, e2]; linarith

/-- The probability of the lower endpoint. -/
def lowp (a τ : Fin n → ℝ) (i : Fin n) : ℝ := if 0 ≤ a i then (1 - τ i) / 2 else (1 + τ i) / 2

/-- The same for the two values of one bit. -/
lemma pair_bit (hτ : ∀ i, |τ i| ≤ 1) {z w w' : ℝ} (hw : w < w') (i : Fin n) (y : Cube n) :
    |a i| * ((1 + τ i * sg (y i)) / 2 * ind z w (cen a τ y) +
        (1 - τ i * sg (y i)) / 2 * ind z w (cen a τ (fl i y))) -
      sg (y i) * (clip z w' (cen a τ y) - clip z w' (cen a τ y - 2 * a i * sg (y i))) / 2 *
        (if 0 ≤ a i then 1 else -1) ≤
      |a i| * (lowp a τ i * (jump a τ (z + w') i y / 2) + (1 - lowp a τ i) * (jump a τ (z - w') i y / 2)) := by
  have ht := abs_le.1 (hτ i)
  rw [cen_fl]
  unfold lowp jump
  rcases (by cases y i <;> simp [sg] : sg (y i) = 1 ∨ sg (y i) = -1) with hs | hs <;> rw [hs] <;>
    rcases le_or_gt 0 (a i) with ha | ha
  · have h := pair_low (z := z) (p := (1 - τ i) / 2) hw (show cen a τ y - 2 * a i * 1 ≤ cen a τ y by linarith)
      (by linarith) (by linarith)
    rw [abs_of_nonneg ha, ite_eq_left ha, ite_eq_left ha, abs_sub_comm (Real.sign (cen a τ y - (z + w'))),
      abs_sub_comm (Real.sign (cen a τ y - (z - w')))]
    linarith
  · have h := pair_low (z := z) (p := (1 + τ i) / 2) hw (show cen a τ y ≤ cen a τ y - 2 * a i * 1 by linarith)
      (by linarith) (by linarith)
    rw [abs_of_neg ha, ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 ha)]
    linarith
  · have h := pair_low (z := z) (p := (1 - τ i) / 2) hw (show cen a τ y ≤ cen a τ y - 2 * a i * -1 by linarith)
      (by linarith) (by linarith)
    rw [abs_of_nonneg ha, ite_eq_left ha, ite_eq_left ha]
    linarith
  · have h := pair_low (z := z) (p := (1 + τ i) / 2) hw (show cen a τ y - 2 * a i * -1 ≤ cen a τ y by linarith)
      (by linarith) (by linarith)
    rw [abs_of_neg ha, ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 ha),
      abs_sub_comm (Real.sign (cen a τ y - (z + w'))), abs_sub_comm (Real.sign (cen a τ y - (z - w')))]
    linarith

/-- Concentration. -/
theorem Unit.conc (h : Unit a τ θ) (hr : 0 < r) (hB : (1 + θ) * ∑ i, a i ^ 2 * (1 - θ) * a i ^ 2 ≤ r ^ 2)
    (z : ℝ) {w : ℝ} (hw : 0 ≤ w) : Eb τ (fun y => ind z w (cen a τ y)) ≤ w + r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set w' := w + ε
  have hww : w < w' := by linarith
  have hθ : 0 < 1 - θ := sub_pos.2 h.lt
  set p := lowp a τ
  have hi (i : Fin n) : a i ^ 2 * (1 - θ) * Eb τ (fun y => ind z w (cen a τ y)) -
      Eb τ (fun y => a i * (1 - τ i ^ 2) *
        (sg (y i) * (clip z w' (cen a τ y) - clip z w' (cen a τ y - 2 * a i * sg (y i))) / 2)) ≤
      p i * (a i ^ 2 * (1 - θ)) * Eb τ (jump a τ (z + w') i) / 2 +
        (1 - p i) * (a i ^ 2 * (1 - θ)) * Eb τ (jump a τ (z - w') i) / 2 := by
    rw [Eb_cond τ (fun y => ind z w (cen a τ y)) i (by rw [h.sq]; exact h.lt), ← Eb_mul, ← Eb_sub]
    have h1 := Eb_mono (τ := τ) (F := fun y => a i ^ 2 * (1 - θ) *
        ((1 + τ i * sg (y i)) / 2 * ind z w (cen a τ y) + (1 - τ i * sg (y i)) / 2 * ind z w (cen a τ (fl i y))) -
        a i * (1 - τ i ^ 2) * (sg (y i) * (clip z w' (cen a τ y) - clip z w' (cen a τ y - 2 * a i * sg (y i))) / 2))
      (G := fun y => p i * (a i ^ 2 * (1 - θ)) / 2 * jump a τ (z + w') i y +
        (1 - p i) * (a i ^ 2 * (1 - θ)) / 2 * jump a τ (z - w') i y) h.le fun y => by
          have h2 := mul_le_mul_of_nonneg_left (pair_bit (a := a) h.le (z := z) hww i y)
            (show 0 ≤ |a i| * (1 - θ) by positivity)
          have h3 : |a i| * (if 0 ≤ a i then (1 : ℝ) else -1) = a i := by
            split_ifs with h0
            · rw [abs_of_nonneg h0, mul_one]
            · rw [abs_of_neg (not_le.1 h0)]; ring
          rw [h.sq, ← sq_abs (a i)]
          linear_combination h2 + (1 - θ) * (sg (y i) * (clip z w' (cen a τ y) -
            clip z w' (cen a τ y - 2 * a i * sg (y i))) / 2) * h3
    rw [Eb_add τ (fun y => p i * (a i ^ 2 * (1 - θ)) / 2 * jump a τ (z + w') i y), Eb_mul, Eb_mul] at h1
    linarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hi i
  rw [sum_sub_distrib, ← sum_mul, h.one, one_mul, ← stein_id, sum_add_distrib, ← sum_div, ← sum_div] at hsum
  have j1 := h.jump_sum (half_pos hr) p (z + w')
  have j2 := h.jump_sum (half_pos hr) (fun i => 1 - p i) (z - w')
  have hq : (∑ i, p i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2)) + ∑ i, (1 - p i) ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2) =
      (1 + θ) / 2 * ∑ i, a i ^ 2 * (1 - θ) * a i ^ 2 := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : p i ^ 2 + (1 - p i) ^ 2 = (1 + θ) / 2 := by
      simp only [p, lowp, ← h.sq i]; split_ifs <;> ring
    rw [← add_mul, this]
  have hup : Eb τ (fun y => cen a τ y * clip z w' (cen a τ y)) ≤ w' := by
    have h1 := Eb_mono (G := fun y => w' * |cen a τ y|) h.le (fun y => (le_abs_self _).trans
      ((abs_mul _ _).trans_le (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (clip_abs (z := z) (by linarith : 0 ≤ w') (cen a τ y)) (abs_nonneg _))))
    rw [Eb_mul] at h1
    linarith [mul_le_mul_of_nonneg_left h.first (show 0 ≤ w' by linarith)]
  have h9 : (∑ i, p i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2)) / (r / 2) +
      (∑ i, (1 - p i) ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2)) / (r / 2) ≤ r := by
    rw [← add_div, hq, div_le_iff₀ (half_pos hr)]; nlinarith
  linarith

end
end Halfspace.Analytic

import Erasure.Scalar

/-! # The tangent of the arcsine in the squared variable (Lemma 5.3)

The variable is `m = √z`, and `d = √p`. -/
namespace Halfspace.Erasure
open Real Finset
noncomputable section

/-- `(1 / √(1 - m²) - 1) / m`. -/
def rr (m : ℝ) : ℝ := m / (√(1 - m ^ 2) * (1 + √(1 - m ^ 2)))

/-- The slope of the tangent, `F₀'(d²)`. -/
def slope (d : ℝ) : ℝ := 2 / π / 2 * rr d

theorem rr_eq {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) : 1 / √(1 - m ^ 2) - 1 = m * rr m := by
  have hp : 0 < 1 - m ^ 2 := by nlinarith
  have hs := sqrt_pos.2 hp
  have h2 := sq_sqrt hp.le
  set s := √(1 - m ^ 2)
  rw [rr]; change 1 / s - 1 = m * (m / (s * (1 + s)))
  field_simp; linarith

theorem rr_nonneg {m : ℝ} (h0 : 0 ≤ m) : 0 ≤ rr m := by unfold rr; positivity

theorem slope_nonneg {d : ℝ} (h0 : 0 ≤ d) : 0 ≤ slope d := by have := rr_nonneg h0; unfold slope; positivity

/-- `rr` increases, with slope at most `1` up to `1 / 2`. -/
theorem rr_bounds {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) : rr a ≤ rr b ∧ rr b - rr a ≤ b - a := by
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
  have ha2 : a ^ 2 ≤ b ^ 2 := by gcongr
  have e1 := sq_sqrt (show (0 : ℝ) ≤ 1 - a ^ 2 by linarith)
  have e2 := sq_sqrt (show (0 : ℝ) ≤ 1 - b ^ 2 by linarith)
  have h1 : √(1 - b ^ 2) ≤ √(1 - a ^ 2) := sqrt_le_sqrt (by linarith)
  have h2 : 0.86 ≤ √(1 - b ^ 2) := le_sqrt_of_sq_le (by norm_num; linarith)
  have h3 : √(1 - a ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith)
  unfold rr
  set s := √(1 - a ^ 2)
  set t := √(1 - b ^ 2)
  have hs0 : 0.86 ≤ s := h2.trans h1
  have p1 : 1.59 ≤ s * (1 + s) := by nlinarith
  have p2 : 1.59 ≤ t * (1 + t) := by nlinarith
  have h4 : t * (1 + t) ≤ s * (1 + s) := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    calc _ ≤ b * (t * (1 + t)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
  · have h5 : (s - t) * 1.72 ≤ (b - a) * 1 := by
      have : (s - t) * (s + t) = (b - a) * (b + a) := by linear_combination e1 - e2
      have h6 : (b - a) * (b + a) ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h7 : (s - t) * 1.72 ≤ (s - t) * (s + t) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h6 : s * (1 + s) - t * (1 + t) ≤ 3 * (s - t) := by nlinarith
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have h7 : b * (s * (1 + s)) - t * (1 + t) * a = (b - a) * (s * (1 + s)) + a * (s * (1 + s) - t * (1 + t)) := by ring
    have h8 : a * (s * (1 + s) - t * (1 + t)) ≤ 1 / 2 * (3 * (s - t)) := by
      have h9 : 0 ≤ s * (1 + s) - t * (1 + t) := by linarith
      exact mul_le_mul (by linarith) h6 h9 (by norm_num)
    have h10 : (b - a) * (s * (1 + s)) * 1.59 ≤ (b - a) * (s * (1 + s)) * (t * (1 + t)) :=
      mul_le_mul_of_nonneg_left p2 (mul_nonneg (by linarith) (by linarith))
    have h11 : (b - a) * 1.59 ≤ (b - a) * (s * (1 + s)) := mul_le_mul_of_nonneg_left p1 (by linarith)
    rw [h7]; nlinarith

/-- `G x ≥ (2/π) x`. -/
theorem G_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 2 / π * x ≤ G x := by
  have := ser_le 0 h0 h1
  simpa [ser, aj_one] using this

/-- Lemma 5.3. -/
theorem tangent {d m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hm : 0 ≤ m) (hm1 : m ≤ 1 / 2) :
    G m - 2 / π * m ≤ G d - 2 / π * d + slope d * (m ^ 2 - d ^ 2) + (m ^ 2 - d ^ 2) ^ 2 / d := by
  have hK : 0 < 2 / π := by positivity
  have hK1 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  set h : ℝ → ℝ := fun m => slope d * (m ^ 2 - d ^ 2) + (m ^ 2 - d ^ 2) ^ 2 / d - (G m - 2 / π * m) with hh
  have hD : ∀ m, 0 ≤ m → m < 1 → HasDerivAt h (m * (2 / π * (rr d - rr m) + 4 * (m ^ 2 - d ^ 2) / d)) m := fun m h0 h1 => by
    have k1 := (hasDerivAt_pow 2 m).sub_const (d ^ 2)
    have k2 := ((k1.const_mul (slope d)).fun_add ((k1.fun_pow 2).div_const d)).fun_sub
      (((hasDerivAt_arcsin (by linarith) h1.ne).const_mul (2 / π)).fun_sub ((hasDerivAt_id m).const_mul (2 / π)))
    refine k2.congr_deriv ?_
    have := rr_eq h0 h1
    simp only [slope]; push_cast
    linear_combination (-(2 / π)) * this
  have hc : ∀ s ⊆ Set.Ico (0 : ℝ) 1, ContinuousOn h s := fun s hs m hm => (hD m (hs hm).1 (hs hm).2).continuousAt.continuousWithinAt
  have key : h d ≤ h m := by
    rcases le_total d m with hdm | hdm
    · have hmono : MonotoneOn h (Set.Icc d (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc _ fun x hx => ⟨hd.le.trans hx.1, by linarith [hx.2]⟩) (fun x hx => ?_) fun x hx => ?_ <;>
          rw [interior_Icc] at hx
        · exact (hD x (hd.le.trans hx.1.le) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · rw [(hD x (hd.le.trans hx.1.le) (by linarith [hx.2])).deriv]
          have h1 := (rr_bounds hd.le hx.1.le hx.2.le).2
          have h1' := (rr_bounds hd.le hx.1.le hx.2.le).1
          have h2 : 8 * (x - d) ≤ 4 * (x ^ 2 - d ^ 2) / d := by
            rw [le_div_iff₀ hd]; nlinarith [mul_nonneg (sub_nonneg.2 hx.1.le) (sub_nonneg.2 hx.1.le)]
          have h3 : 2 / π * (rr x - rr d) ≤ 1 * (rr x - rr d) := by gcongr
          refine mul_nonneg (hd.le.trans hx.1.le) ?_
          have h4 : 2 / π * (rr d - rr x) = -(2 / π * (rr x - rr d)) := by ring
          rw [h4]; linarith [hx.1]
      exact hmono ⟨le_rfl, hd1⟩ ⟨hdm, hm1⟩ hdm
    · have hanti : AntitoneOn h (Set.Icc 0 d) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc _ fun x hx => ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => ?_) fun x hx => ?_ <;>
          rw [interior_Icc] at hx
        · exact (hD x hx.1.le (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · rw [(hD x hx.1.le (by linarith [hx.2])).deriv]
          have h1 := (rr_bounds hx.1.le hx.2.le hd1).2
          have h2 : 4 * (x ^ 2 - d ^ 2) / d ≤ -(4 * (d - x)) := by
            rw [div_le_iff₀ hd]; nlinarith [mul_nonneg hx.1.le (sub_nonneg.2 hx.2.le)]
          have h1' := (rr_bounds hx.1.le hx.2.le hd1).1
          have h3 : 2 / π * (rr d - rr x) ≤ 1 * (rr d - rr x) := by gcongr
          refine mul_nonpos_of_nonneg_of_nonpos hx.1.le ?_
          linarith [hx.2]
      exact hanti ⟨hm, hdm⟩ ⟨hd.le, le_rfl⟩ hdm
  simp only [hh, sub_self, mul_zero, zero_pow two_ne_zero, zero_div, add_zero, zero_sub] at key
  linarith

end
end Halfspace.Erasure

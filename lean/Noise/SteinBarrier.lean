import Noise.SteinSolution

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

/-- A non-strict local minimum and maximum force the second derivative to vanish. -/
lemma second_nonpos {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, f y ≤ f x from h,
      show ∀ᶠ y in 𝓝 x, f x ≤ f y from hm] with y hy hy'
    exact le_antisymm hy hy'
  rw [he.deriv.deriv_eq] at hp
  simp at hp

/-- A whole-line maximum principle. The single exceptional point has prescribed value. -/
lemma barrier_le {R : ℝ → ℝ} {M B : ℝ} (hM : 0 ≤ M)
    (h0 : R 0 = 0) (hb : ∀ x, R x ≤ B) (hd : Differentiable ℝ R)
    (he : ∀ x : ℝ, x ≠ 0 → ∃ w : ℝ, -M ≤ w ∧
      HasDerivAt (deriv R) (x * deriv R x + 3 * R x + w) x) (x : ℝ) :
    R x ≤ M / 3 := by
  by_contra! h
  let ε := (R x - M / 3) / (1 + x ^ 2) / 2
  have hε : 0 < ε := by unfold ε; exact half_pos (div_pos (sub_pos.2 h) (by positivity))
  let F (z : ℝ) := R z - M / 3 - ε * (1 + z ^ 2)
  have hpos : 0 < F x := by
    have ha : ε * (1 + x ^ 2) = (R x - M / 3) / 2 := by unfold ε; field_simp
    unfold F
    rw [ha]
    linarith
  have hF (z : ℝ) : HasDerivAt F (deriv R z - ε * (2 * z)) z := by
    refine (((hd z).hasDerivAt.sub_const _).sub
      (((hasDerivAt_pow 2 z).const_add 1).const_mul ε)).congr_deriv ?_
    simp
  have hc : Continuous F := continuous_iff_continuousAt.2 fun z => (hF z).continuousAt
  let T := |x| + |B / ε| + 1
  have hx : x ∈ Icc (-T) T := abs_le.mp (by unfold T; linarith [abs_nonneg (B / ε)])
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hzpos := lt_of_lt_of_le hpos (hm hx)
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq] at hzpos
    simp only [F, h0, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_one] at hzpos
    linarith
  have hzi : |z| < T := by
    by_contra! hge
    have hl : B / ε ≤ 1 + z ^ 2 := by
      have : |B / ε| ≤ |z| := by unfold T at hge; linarith [abs_nonneg x]
      nlinarith [sq_nonneg (|z| - 1), sq_abs z, le_abs_self (B / ε)]
    have hh := (div_le_iff₀ hε).mp hl
    unfold F at hzpos
    linarith [hb z]
  have hmax : IsLocalMax F z := by
    have hi := abs_lt.mp hzi
    exact Filter.eventually_of_mem (Icc_mem_nhds hi.1 hi.2) fun _ hy => hm hy
  have hd0 := hmax.hasDerivAt_eq_zero (hF z)
  obtain ⟨w, hw, hw'⟩ := he z hz0
  have hdd : HasDerivAt (deriv F) (z * deriv R z + 3 * R z + w - ε * 2) z := by
    rw [show deriv F = fun y => deriv R y - ε * (2 * y) from funext fun y => (hF y).deriv]
    refine (hw'.sub (((hasDerivAt_id z).const_mul 2).const_mul ε)).congr_deriv ?_
    simp
  have hn := second_nonpos hmax (hc.continuousAt)
  rw [hdd.deriv, sub_eq_zero.mp hd0] at hn
  unfold F at hzpos
  nlinarith [mul_nonneg hε.le (sq_nonneg z)]

end
end Halfspace.Noise

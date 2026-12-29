import Noise.SteinCurvature

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

variable {f q : ℝ → ℝ} {L M : ℝ}

lemma GInt.of_bound {B : ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ B) : GInt f := by
  refine Integrable.mono' (phi_int.const_mul B) (hc.mul phi_cont).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
  exact mul_le_mul_of_nonneg_right (hb x) (phi_pos x).le

lemma Lip.off_zero (hc : Continuous f)
    (hd : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ f x ∧ |deriv f x| ≤ L) : Lip f L := by
  have h1 (a b : ℝ) (hab : a ≤ b) (h : b ≤ 0 ∨ 0 ≤ a) :
      |f b - f a| ≤ L * (b - a) := by
    rcases hab.eq_or_lt with he | he
    · simp [he]
    have hn (x : ℝ) (hx : x ∈ Ioo a b) : x ≠ 0 := by rcases h with h|h <;> grind
    obtain ⟨c, hc', hce⟩ := exists_deriv_eq_slope f he hc.continuousOn
      (fun x hx => (hd x (hn x hx)).1.differentiableWithinAt)
    have hh := (hd c (hn c hc')).2
    rwa [hce, abs_div, abs_of_pos (sub_pos.2 he), div_le_iff₀ (sub_pos.2 he)] at hh
  have h2 (a b : ℝ) (hab : a ≤ b) : |f b - f a| ≤ L * |b - a| := by
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    by_cases h : b ≤ 0 ∨ 0 ≤ a
    · exact h1 a b hab h
    push Not at h
    linarith [abs_sub_le (f b) (f 0) (f a), h1 0 b h.1.le (Or.inr le_rfl),
      h1 a 0 h.2.le (Or.inl le_rfl)]
  intro x y
  rcases le_total y x with h | h
  · exact h2 _ _ h
  rw [abs_sub_comm, abs_sub_comm x y]
  exact h2 _ _ h

/-- The integrating factor determines both the centering and the solution. -/
lemma stein_unique (hf : GInt f) (hq : GInt q)
    (hd : ∀ x, HasDerivAt f (x * f x + q x) x) : f = stein q := by
  have hp (x : ℝ) : HasDerivAt (fun y => f y * phi y) (q x * phi x) x := by
    refine ((hd x).mul (phi_deriv x)).congr_deriv ?_
    ring
  unfold GInt at hf hq
  have hzero : Eg q = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hp hq hf
  funext x
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun y _ => hp y)
    hq.integrableOn hf.integrableOn
  have he := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => hp y) hq.integrableOn ht
  simp only [stein, hzero, sub_zero, he, mul_div_cancel_right₀ _ (phi_pos x).ne']

namespace SteinTest
variable (h : SteinTest q L M)
include h

lemma sol_deriv_lip : Lip (deriv (stein q)) (M / 3) :=
  Lip.of_deriv h.sol_diff' h.curvature

lemma second_lip : Lip (d2 q) M := Lip.off_zero h.cont h.third

lemma third_lip : Lip (d3 (stein q)) (20 * M) := by
  let p := fun x => d2 q x + 2 * deriv (stein q) x
  have hp : Lip p (5 * M / 3) := by
    intro x y
    unfold p
    rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h.second_lip x y, h.sol_deriv_lip x y]
  have hM := h.hM
  have hC : 0 ≤ 5 * M / 3 := by positivity
  have he : d2 (stein q) = stein p :=
    stein_unique (GInt.of_bound h.sol_diff''.continuous h.curvature) (hp.gint hC) h.third_eq
  unfold d3
  rw [he]
  intro x y
  refine (hp.stein_lip hC x y).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end SteinTest

end
end Halfspace.Noise

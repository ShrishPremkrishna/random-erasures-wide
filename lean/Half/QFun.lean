import Half.Moments

/-! # The mean of `|g + s|` for a normal variable `g` -/

namespace Halfspace

open Real MeasureTheory Filter Topology

/-- The mean of `|g + s|`, `g` normal. -/
noncomputable def Q (s : ℝ) : ℝ := (2 / π) * ∫ t in Set.Ioi 0, (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2

/-- Its derivative. -/
noncomputable def Q1 (s : ℝ) : ℝ := (2 / π) * ∫ t in Set.Ioi 0, sin (t * s) / t * exp (-t ^ 2 / 2)

lemma cos_gauss_int (s : ℝ) : ∫ t in Set.Ioi (0 : ℝ), cos (t * s) * exp (-t ^ 2 / 2) = √(π / 2) * exp (-s ^ 2 / 2) := by
  have h1 := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (s : ℂ)
  have h2 : ∫ t : ℝ, cos (t * s) * exp (-t ^ 2 / 2) = √(2 * π) * exp (-s ^ 2 / 2) := by
    have h3 := congrArg Complex.re h1
    have hi : Integrable fun x : ℝ => Complex.exp (Complex.I * s * x) * Complex.exp (-(1 / 2) * (x : ℂ) ^ 2) := by
      refine (gauss_integrable.ofReal (𝕜 := ℂ)).mono (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, show Complex.I * s * x = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
        show -(1 / 2) * (x : ℂ) ^ 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      simp
    have e1 : (∫ x : ℝ, Complex.exp (Complex.I * s * x) * Complex.exp (-(1 / 2) * (x : ℂ) ^ 2)).re = ∫ t : ℝ, cos (t * s) * exp (-t ^ 2 / 2) := by
      have := integral_re hi
      simp only [RCLike.re_to_complex] at this
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [show Complex.I * s * x = ((x * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(1 / 2) * (x : ℂ) ^ 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    have e2 : ((π / (1 / 2) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(s : ℂ) ^ 2 / (4 * (1 / 2)))).re = √(2 * π) * exp (-s ^ 2 / 2) := by
      rw [show (π / (1 / 2) : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), show -(s : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ)) = ((-s ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re, sqrt_eq_rpow]
    rw [e1] at h3
    exact h3.trans e2
  have h4 := integral_comp_abs (f := fun t => cos (t * s) * exp (-t ^ 2 / 2))
  have h5 : ∀ x : ℝ, cos (|x| * s) * exp (-|x| ^ 2 / 2) = cos (x * s) * exp (-x ^ 2 / 2) := fun x => by
    rw [sq_abs]
    rcases abs_choice x with h | h <;> rw [h]
    rw [neg_mul, cos_neg]
  simp only [h5] at h4
  rw [h2] at h4
  have h6 : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [h6] at h4; linarith

lemma Q_integrable (s : ℝ) : IntegrableOn (fun t : ℝ => (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2) (Set.Ioi 0) := by
  refine div_sq_integrable (C := 2 + s ^ 2) (by fun_prop) (fun t => ?_) fun t => ?_
  · obtain ⟨a, b, c⟩ := one_sub_exp_bounds t
    have h1 := exp_pos (-t ^ 2 / 2)
    have h2 := abs_le.1 (abs_cos_le_one (t * s))
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  · obtain ⟨a, b, c⟩ := one_sub_exp_bounds t
    have h1 := exp_pos (-t ^ 2 / 2)
    have h2 := abs_le.1 (abs_cos_le_one (t * s))
    have h3 := one_sub_sq_div_two_le_cos (x := t * s)
    have h4 := mul_nonneg (sub_nonneg.2 h2.2) h1.le
    have h5 := mul_nonneg (sub_nonneg.2 h2.2) a
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t * s)]

lemma Q_deriv (s : ℝ) : HasDerivAt Q (Q1 s) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Metric.ball s 1)
    (F := fun s t => (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2) (F' := fun s t => sin (t * s) / t * exp (-t ^ 2 / 2)) (x₀ := s)
    (bound := fun t => (|s| + 1) * exp (-t ^ 2 / 2)) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r => (Q_integrable r).aestronglyMeasurable) (Q_integrable s)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t) r hr
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      gcongr
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
      have h1 : |r| ≤ |s| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hr
        calc |r| = |s + (r - s)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      calc _ ≤ |t * r| := abs_sin_le_abs
        _ = |r| * t := by rw [abs_mul, abs_of_pos ht, mul_comm]
        _ ≤ _ := by gcongr)
    (gauss_integrable.integrableOn.const_mul _)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t) r _
      have h1 : HasDerivAt (fun r => cos (t * r)) (-sin (t * r) * t) r := by
        have := ((hasDerivAt_id r).const_mul t).cos; simpa using this
      refine (((h1.mul_const (exp (-t ^ 2 / 2))).const_sub 1).div_const (t ^ 2)).congr_deriv ?_
      field_simp)
  exact h.2.const_mul (2 / π)

lemma Q1_deriv (s : ℝ) : HasDerivAt Q1 (k0 * exp (-s ^ 2 / 2)) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.univ)
    (F := fun s t => sin (t * s) / t * exp (-t ^ 2 / 2)) (F' := fun s t => cos (t * s) * exp (-t ^ 2 / 2)) (x₀ := s)
    (bound := fun t => exp (-t ^ 2 / 2)) univ_mem
    (Eventually.of_forall fun r => Measurable.aestronglyMeasurable (by fun_prop))
    (by
      refine Integrable.mono' (gauss_integrable.integrableOn.const_mul |s|) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
      calc _ ≤ |t * s| := abs_sin_le_abs
        _ = _ := by rw [abs_mul, abs_of_pos ht, mul_comm])
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t r _ => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _))
    gauss_integrable.integrableOn
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t) r _
      have h1 : HasDerivAt (fun r => sin (t * r)) (cos (t * r) * t) r := by
        have := ((hasDerivAt_id r).const_mul t).sin; simpa using this
      refine ((h1.div_const t).mul_const (exp (-t ^ 2 / 2))).congr_deriv ?_
      field_simp)
  refine (h.2.const_mul (2 / π)).congr_deriv ?_
  rw [cos_gauss_int, ← mul_assoc, ← gm0 one_pos, gauss_half one_pos]; ring

lemma gauss_deriv' (s : ℝ) : HasDerivAt (fun s : ℝ => exp (-s ^ 2 / 2)) (-s * exp (-s ^ 2 / 2)) s := by
  refine (((hasDerivAt_pow 2 s).neg).div_const 2).exp.congr_deriv ?_
  simp; ring

lemma Q_zero : Q 0 = k0 := by rw [k0_eq_int, Q]; simp

lemma Q1_zero : Q1 0 = 0 := by simp [Q1]

lemma Q_neg (s : ℝ) : Q (-s) = Q s := by simp [Q]

lemma Q_split (s : ℝ) : Q s = s * Q1 s + k0 * exp (-s ^ 2 / 2) := by
  have hd : ∀ s, HasDerivAt (fun s => Q s - s * Q1 s - k0 * exp (-s ^ 2 / 2)) 0 s := fun s => by
    refine (((Q_deriv s).sub ((hasDerivAt_id s).mul (Q1_deriv s))).sub ((gauss_deriv' s).const_mul k0)).congr_deriv ?_
    simp only [id]; ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  simp [Q_zero, Q1_zero] at this
  linarith

/-- The numerator of the derivative of `Q^2 / (1 + s^2)` is positive. -/
lemma num_pos {s : ℝ} (hs : 0 < s) : 0 < Q1 s - s * (k0 * exp (-s ^ 2 / 2)) := by
  have hd : ∀ s, HasDerivAt (fun s => Q1 s - s * (k0 * exp (-s ^ 2 / 2))) (k0 * s ^ 2 * exp (-s ^ 2 / 2)) s := fun s => by
    refine ((Q1_deriv s).sub ((hasDerivAt_id s).mul ((gauss_deriv' s).const_mul k0))).congr_deriv ?_
    simp only [id]; ring
  have hm : StrictMonoOn (fun s => Q1 s - s * (k0 * exp (-s ^ 2 / 2))) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := k0_pos
    have h2 : 0 < s := hs
    positivity
  have := hm (Set.self_mem_Ici) hs.le hs
  simpa [Q1_zero] using this

lemma Q_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Q s := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, Q_zero]; exact k0_pos
  · have h1 := num_pos h
    have h2 : 0 < k0 * exp (-s ^ 2 / 2) := mul_pos k0_pos (exp_pos _)
    rw [Q_split]
    have : 0 < Q1 s := by nlinarith
    positivity

theorem Q_gt {s0 : ℝ} (hs : 0 < s0) : ∃ c > 0, ∀ s, s0 ≤ |s| → k0 + c ≤ Q s / √(1 + s ^ 2) := by
  have hd : ∀ s, HasDerivAt (fun s => Q s ^ 2 / (1 + s ^ 2)) (2 * Q s * (Q1 s - s * (k0 * exp (-s ^ 2 / 2))) / (1 + s ^ 2) ^ 2) s := fun s => by
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    refine (((Q_deriv s).pow 2).div ((hasDerivAt_pow 2 s).const_add 1) h1).congr_deriv ?_
    congr 1
    have := Q_split s
    push_cast
    simp only [Pi.pow_apply, pow_one]
    linear_combination (2 * Q s * s) * (-this)
  have hm : StrictMonoOn (fun s => Q s ^ 2 / (1 + s ^ 2)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := num_pos hs
    have h2 := Q_pos (le_of_lt hs)
    positivity
  have h0 := hm Set.self_mem_Ici hs.le hs
  simp only [Q_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at h0
  have e : ∀ s, Q s / √(1 + s ^ 2) = √(Q |s| ^ 2 / (1 + |s| ^ 2)) := fun s => by
    have h1 : Q |s| = Q s := by rcases abs_choice s with h | h <;> rw [h]; exact Q_neg s
    have h2 : 0 ≤ Q s := by rw [← h1]; exact (Q_pos (abs_nonneg s)).le
    rw [h1, sq_abs, sqrt_div (sq_nonneg _), sqrt_sq h2]
  refine ⟨√(Q s0 ^ 2 / (1 + s0 ^ 2)) - k0, ?_, fun s h => ?_⟩
  · have := (lt_sqrt k0_pos.le).2 h0
    linarith
  · rw [e, add_sub_cancel]
    exact sqrt_le_sqrt (hm.monotoneOn hs.le (abs_nonneg s) h)

end Halfspace

import Wide.Delta

/-! # The pointwise cost of the smoothed sign -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem hn_int (p a b : ℝ) : IntervalIntegrable (fun s : ℝ => exp (-(p / (1 - p) * s ^ 2 / 2))) volume a b := Continuous.intervalIntegrable (by fun_prop) _ _

theorem hn_mono (p : ℝ) : Monotone (hn p) := fun a b h => by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hn_int p 0 a) (hn_int p a b)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) h fun s _ => (exp_pos (-(p / (1 - p) * s ^ 2 / 2))).le
  rw [hn, hn]; linarith

theorem hn_neg' (p u : ℝ) : hn p (-u) = -hn p u := by
  have h := intervalIntegral.integral_comp_neg (fun s : ℝ => exp (-(p / (1 - p) * s ^ 2 / 2))) (a := 0) (b := u)
  simp only [neg_zero, even_two.neg_pow] at h
  rw [hn, hn, h, intervalIntegral.integral_symm]

theorem hn_zero (p : ℝ) : hn p 0 = 0 := by simp [hn]

theorem hn_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hn p u := by rw [← hn_zero p]; exact hn_mono p hu

theorem hn_le (h0 : 0 ≤ p) (h1 : p < 1) {u : ℝ} (hu : 0 ≤ u) : hn p u ≤ u := by
  have h := intervalIntegral.integral_mono_on hu (hn_int p 0 u) (intervalIntegrable_const (c := 1)) fun s _ => by
    rw [exp_le_one_iff]; have : 0 ≤ p / (1 - p) * s ^ 2 := mul_nonneg (div_nonneg h0 (by linarith)) (sq_nonneg _)
    linarith
  simpa [hn] using h

/-- `e^(-y) ≥ 1 - y + y²/2 - y³/6`. -/
theorem exp_neg_ge {y : ℝ} (hy : 0 ≤ y) : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ exp (-y) := by
  have hd : ∀ x, HasDerivAt (fun y => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (-exp (-x) + (1 - x + x ^ 2 / 2)) x := fun x => by
    refine (((hasDerivAt_neg x).exp).sub ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
    push_cast; ring
  have hm : MonotoneOn (fun y => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(hd x).deriv]
    have h2 := quadratic_le_exp_of_nonneg hx.le
    rw [exp_neg]
    have h3 : (exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_pos hx 4]
    linarith
  have := hm (Set.mem_Ici.2 le_rfl) hy hy
  simp only [neg_zero, exp_zero] at this; linarith

/-- The Taylor bounds of the smoothed sign, `a = p / (1 - p)`. -/
theorem hn_taylor (h0 : 0 ≤ p) (h1 : p < 1) {u : ℝ} (hu : 0 ≤ u) :
    u - p / (1 - p) * u ^ 3 / 6 ≤ hn p u ∧ u - p / (1 - p) * u ^ 3 / 6 + (p / (1 - p)) ^ 2 * u ^ 5 / 40 - (p / (1 - p)) ^ 3 * u ^ 7 / 336 ≤ hn p u := by
  set a := p / (1 - p)
  have ha : 0 ≤ a := div_nonneg h0 (by linarith)
  constructor
  · have e : ∫ s in (0 : ℝ)..u, (1 - a / 2 * s ^ 2) = u - a * u ^ 3 / 6 := by
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    rw [← e]
    exact intervalIntegral.integral_mono_on hu (Continuous.intervalIntegrable (by fun_prop) _ _) (hn_int p 0 u) fun s _ => by
      have := add_one_le_exp (-(a * s ^ 2 / 2)); linarith
  · have e : ∫ s in (0 : ℝ)..u, (1 - a / 2 * s ^ 2 + a ^ 2 / 8 * s ^ 4 - a ^ 3 / 48 * s ^ 6) = u - a * u ^ 3 / 6 + a ^ 2 * u ^ 5 / 40 - a ^ 3 * u ^ 7 / 336 := by
      have c : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 u := fun f hf => hf.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (c _ (by fun_prop)) (c _ (by fun_prop)), intervalIntegral.integral_add (c _ (by fun_prop)) (c _ (by fun_prop)),
        intervalIntegral.integral_sub (c _ (by fun_prop)) (c _ (by fun_prop))]
      simp only [intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    rw [← e]
    exact intervalIntegral.integral_mono_on hu (Continuous.intervalIntegrable (by fun_prop) _ _) (hn_int p 0 u) fun s _ => by
      have := exp_neg_ge (show 0 ≤ a * s ^ 2 / 2 by positivity)
      refine le_trans (le_of_eq ?_) this; ring

/-- `2 (s - hn s) ≤ ε s²` for all `s ≥ 0`, when `ε ≥ .4765 σ`. -/
theorem rn_quad (h0 : 0 < p) (h1 : p < 1) {ε : ℝ} (hε : 0.4765 ^ 2 * (p / (1 - p)) ≤ ε ^ 2) (hε0 : 0 ≤ ε) {s : ℝ} (hs : 0 ≤ s) : 2 * (s - hn p s) ≤ ε * s ^ 2 := by
  have ha : 0 < p / (1 - p) := div_pos h0 (by linarith)
  set a := p / (1 - p) with had
  set r := √a with hr
  have hr0 : 0 < r := sqrt_pos.2 ha
  have hr2 : r ^ 2 = a := sq_sqrt ha.le
  have hεr : 0.4765 * r ≤ ε := by
    refine abs_le_of_sq_le_sq' ?_ hε0 |>.2; rw [mul_pow, hr2]; exact hε
  rcases le_total s (1.4295 / r) with h | h
  · have t := (hn_taylor h0.le h1 hs).1
    rw [le_div_iff₀ hr0] at h
    rw [← had, ← hr2] at t
    have h2 : r ^ 2 * s ^ 3 / 3 ≤ 0.4765 * r * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r * s ^ 2)
      linarith
    have h3 := mul_le_mul_of_nonneg_right hεr (sq_nonneg s)
    linarith
  · have t := (hn_taylor h0.le h1 (by positivity : 0 ≤ 1.4295 / r)).2
    rw [← had, ← hr2] at t
    have e : 1.4295 / r - r ^ 2 * (1.4295 / r) ^ 3 / 6 + (r ^ 2) ^ 2 * (1.4295 / r) ^ 5 / 40 - (r ^ 2) ^ 3 * (1.4295 / r) ^ 7 / 336 = (1.4295 - 1.4295 ^ 3 / 6 + 1.4295 ^ 5 / 40 - 1.4295 ^ 7 / 336) / r := by
      field_simp
    rw [e] at t
    have m := t.trans (hn_mono p h)
    have m1 : 1.0555 / r ≤ hn p s := le_trans (by gcongr; norm_num) m
    rw [div_le_iff₀ hr0] at m1
    have h3 := mul_le_mul_of_nonneg_right hεr (sq_nonneg s)
    have q := sq_nonneg (0.4765 * r * s - 1)
    have : 0 ≤ r * (0.4765 * r * s ^ 2 - 2 * (s - hn p s)) := by nlinarith
    have := nonneg_of_mul_nonneg_right this hr0
    linarith

/-- The pointwise cost. -/
theorem cost_of {c : Consts} (h1 : c.p0 < 1) (hε0 : 0 ≤ c.ε) (h : 0.4765 ^ 2 * c.p0 ≤ c.ε ^ 2 * (1 - c.p0)) : Cost c := by
  intro p u q k hp hp0 hk
  have hp1 : p < 1 := hp0.trans_lt h1
  have he : 0.4765 ^ 2 * (p / (1 - p)) ≤ c.ε ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hp0 (sq_nonneg c.ε); linarith
  -- for `u ≥ 0` and slope one
  have key : ∀ u z : ℝ, 0 ≤ u → |hn p u + z| ≤ |u + z| - (u - hn p u) + c.ε * z ^ 2 := fun u z hu => by
    have a1 := hn_nonneg (p := p) hu
    have a2 := hn_le hp.le hp1 hu
    have a3 : 0 ≤ c.ε * z ^ 2 := by positivity
    have b1 := le_abs_self (u + z)
    have b2 := neg_abs_le (u + z)
    rw [abs_le]; constructor
    · rcases le_total 0 (hn p u + z) with h | h
      · linarith
      rcases le_total 0 (u + z) with h' | h'
      · have m := hn_mono p (show -z ≤ u by linarith)
        have := rn_quad hp hp1 he hε0 (show 0 ≤ -z by linarith)
        rw [neg_sq] at this; linarith
      · have := rn_quad hp hp1 he hε0 hu
        have h4 : c.ε * u ^ 2 ≤ c.ε * z ^ 2 := mul_le_mul_of_nonneg_left (by rw [← neg_sq z]; exact pow_le_pow_left₀ hu (by linarith) 2) hε0
        linarith
    · linarith
  have all : ∀ z : ℝ, |hn p u + z| ≤ |u + z| - |rn p u| + c.ε * z ^ 2 := fun z => by
    rcases le_total 0 u with hu | hu
    · rw [rn, abs_of_nonneg (show 0 ≤ u - hn p u by linarith [hn_le hp.le hp1 hu])]; exact key u z hu
    · have := key (-u) (-z) (by linarith)
      have h3 := hn_le hp.le hp1 (show 0 ≤ -u by linarith)
      rw [hn_neg'] at this h3
      rw [rn, abs_of_nonpos (show u - hn p u ≤ 0 by linarith)]
      rw [show -hn p u + -z = -(hn p u + z) by ring, show -u + -z = -(u + z) by ring, abs_neg, abs_neg, neg_sq] at this
      linarith
  have := mul_le_mul_of_nonneg_left (all (q / k)) hk.le
  have e1 : k * |hn p u + q / k| = |k * hn p u + q| := by rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]; congr 1; field_simp
  have e2 : k * |u + q / k| = |k * u + q| := by rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]; congr 1; field_simp
  have e3 : k * (|u + q / k| - |rn p u| + c.ε * (q / k) ^ 2) = k * |u + q / k| - k * |rn p u| + c.ε * q ^ 2 / k := by field_simp
  rw [e3, e1, e2] at this; exact this

theorem costO : Cost rowO := cost_of (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO])
theorem costB : Cost rowB := cost_of (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB])

end
end Halfspace.Erasure.Wide

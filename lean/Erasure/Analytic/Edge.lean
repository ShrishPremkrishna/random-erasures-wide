import Noise.GaussBasics

/-!
# The Stein equation for a shifted sign (proof of Lemma 6.3, one variable)

`sol z` solves `P' y = y P y - sign (y - z) - Q1 z` off `z`, where `Q1 z = 2 Φ(z) - 1`.
It lies between `0` and `2.6` and is `2`-Lipschitz. `sol_step` compares one step with the derivative.
-/
namespace Halfspace.Analytic
open Real MeasureTheory Set Halfspace.Noise
noncomputable section

lemma Q1_lt_one (x : ℝ) : Q1 x < 1 :=
  (Q1_strictMono (lt_add_one x)).trans_le ((le_abs_self _).trans (Q1_bound _))

lemma neg_one_lt_Q1 (x : ℝ) : -1 < Q1 x := by
  have h := Q1_lt_one (-x)
  rw [Q1_odd] at h; linarith

lemma Q1_tail (y : ℝ) : 1 - Q1 y = 2 * ∫ x in Ioi y, phi x := by
  have h := intervalIntegral.integral_interval_add_Ioi' (a := (0 : ℝ)) (b := y) (f := phi)
    (phi_int.intervalIntegrable) phi_int.integrableOn
  rw [phi_half] at h
  rw [Q1_primitive]; linarith

lemma tail_le (y : ℝ) : y * (1 - Q1 y) ≤ 2 * phi y := by
  have h : (∫ x in Ioi y, y * phi x) ≤ ∫ x in Ioi y, x * phi x :=
    setIntegral_mono_on (phi_int.const_mul y).integrableOn phi_first_int.integrableOn
      measurableSet_Ioi fun x hx => mul_le_mul_of_nonneg_right (le_of_lt hx) (phi_pos x).le
  rw [integral_const_mul, phi_first_tail] at h
  rw [Q1_tail]; linarith

/-- The ratio of the normal tail and the density. -/
def mil (y : ℝ) : ℝ := (1 - Q1 y) / (2 * phi y)

lemma mil_pos (y : ℝ) : 0 < mil y :=
  div_pos (by linarith [Q1_lt_one y]) (by linarith [phi_pos y])

lemma mul_mil_le (y : ℝ) : y * mil y ≤ 1 := by
  unfold mil
  rw [← mul_div_assoc, div_le_one (by linarith [phi_pos y])]
  exact tail_le y

lemma mil_deriv (y : ℝ) : HasDerivAt mil (y * mil y - 1) y := by
  have hp := (phi_pos y).ne'
  refine (((Q1_deriv_phi y).const_sub 1).div ((phi_deriv y).const_mul 2)
    (mul_ne_zero two_ne_zero hp)).congr_deriv ?_
  unfold mil; field_simp; ring

lemma k0_low : 0.79 < k0 := by
  have h := k0_sq
  have hp : 0.6241 < 2 / π := by
    rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  nlinarith [k0_pos]

lemma mil_le {y : ℝ} (hy : 0 ≤ y) : mil y ≤ 1.3 := by
  have hd : AntitoneOn mil (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (mil_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (mil_deriv x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(mil_deriv x).deriv]; linarith [mul_mil_le x])
  refine (hd self_mem_Ici hy hy).trans ?_
  have : mil 0 = 1 / k0 := by simp [mil, phi, Q1_zero]; field_simp
  rw [this, div_le_iff₀ k0_pos]; linarith [k0_low]

/-- The left branch. The right one is its reflection. -/
def lef (z y : ℝ) : ℝ := (1 - Q1 z) * mil (-y)

lemma lef_deriv (z y : ℝ) : HasDerivAt (lef z) (y * lef z y + (1 - Q1 z)) y := by
  refine (((mil_deriv (-y)).comp y (hasDerivAt_neg y)).const_mul (1 - Q1 z)).congr_deriv ?_
  unfold lef; ring

lemma lef_nonneg (z y : ℝ) : 0 ≤ lef z y := mul_nonneg (by linarith [Q1_lt_one z]) (mil_pos _).le

lemma lef_swap (y : ℝ) : (1 - Q1 y) * mil (-y) = (1 + Q1 y) * mil y := by
  unfold mil; rw [Q1_odd, phi_neg]; ring

lemma lef_le {z y : ℝ} (h : y ≤ z) : lef z y ≤ 2.6 := by
  rcases le_total y 0 with hy | hy
  · have := mul_le_mul (show 1 - Q1 z ≤ 2 by linarith [neg_one_lt_Q1 z]) (mil_le (neg_nonneg.2 hy))
      (mil_pos _).le two_pos.le
    unfold lef; linarith
  · have h1 : lef z y ≤ (1 - Q1 y) * mil (-y) :=
      mul_le_mul_of_nonneg_right (by linarith [Q1_strictMono.monotone h]) (mil_pos _).le
    rw [lef_swap] at h1
    have := mul_le_mul (show 1 + Q1 y ≤ 2 by linarith [Q1_lt_one y]) (mil_le hy) (mil_pos _).le two_pos.le
    linarith

lemma lef_slope {z y : ℝ} (h : y ≤ z) : |y * lef z y + (1 - Q1 z)| ≤ 2 := by
  have hz := Q1_lt_one z
  have hz' := neg_one_lt_Q1 z
  have hm := Q1_strictMono.monotone h
  rw [abs_le]
  rcases le_total y 0 with hy | hy
  · have h1 : y * lef z y = -((1 - Q1 z) * (-y * mil (-y))) := by unfold lef; ring
    have h2 := mul_le_mul_of_nonneg_left (mul_mil_le (-y)) (show 0 ≤ 1 - Q1 z by linarith)
    have h3 : 0 ≤ -y * mil (-y) := mul_nonneg (neg_nonneg.2 hy) (mil_pos _).le
    have h4 := mul_nonneg (show 0 ≤ 1 - Q1 z by linarith) h3
    constructor <;> linarith
  · have h1 := mul_nonneg hy (lef_nonneg z y)
    have h2 : y * lef z y ≤ y * ((1 - Q1 y) * mil (-y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (mil_pos _).le) hy
    rw [lef_swap] at h2
    have h3 := mul_le_mul_of_nonneg_left (mul_mil_le y) (show 0 ≤ 1 + Q1 y by linarith [neg_one_lt_Q1 y])
    constructor <;> linarith

/-- The solution of the Stein equation for `sign (y - z)`. -/
def sol (z y : ℝ) : ℝ := if y ≤ z then lef z y else lef (-z) (-y)

lemma sol_left {z y : ℝ} (h : y ≤ z) : sol z y = lef z y := ite_eq_left h

lemma sol_right {z y : ℝ} (h : z ≤ y) : sol z y = lef (-z) (-y) := by
  rcases h.eq_or_lt with rfl | h
  · rw [sol_left le_rfl, lef, lef, lef_swap z, Q1_odd, neg_neg]; ring
  · exact ite_eq_right (not_le.2 h)

lemma sol_nonneg (z y : ℝ) : 0 ≤ sol z y := by
  unfold sol; split_ifs <;> exact lef_nonneg _ _

lemma sol_le (z y : ℝ) : sol z y ≤ 2.6 := by
  rcases le_total y z with h | h
  · rw [sol_left h]; exact lef_le h
  · rw [sol_right h]; exact lef_le (neg_le_neg h)

lemma lef_lip {z x y : ℝ} (hx : x ≤ z) (hy : y ≤ z) : |lef z x - lef z y| ≤ 2 * |x - y| := by
  simpa only [norm_eq_abs] using (convex_Iic z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (lef_deriv z w).hasDerivWithinAt) (C := 2)
    (fun w hw => by rw [norm_eq_abs]; exact lef_slope hw) hy hx

lemma sol_lip (z x y : ℝ) : |sol z x - sol z y| ≤ 2 * |x - y| := by
  have key : ∀ x y, x ≤ y → |sol z x - sol z y| ≤ 2 * |x - y| := by
    intro x y h
    rcases le_total y z with hy | hy
    · rw [sol_left hy, sol_left (h.trans hy)]; exact lef_lip (h.trans hy) hy
    rcases le_total z x with hx | hx
    · rw [sol_right hx, sol_right hy]
      refine (lef_lip (neg_le_neg hx) (neg_le_neg hy)).trans_eq ?_
      rw [neg_sub_neg, abs_sub_comm]
    · have h1 := lef_lip hx (le_refl z)
      have h2 := lef_lip (le_refl (-z)) (neg_le_neg hy)
      rw [← sol_left hx, ← sol_left (le_refl z)] at h1
      rw [← sol_right hy, ← sol_right (le_refl z), neg_sub_neg] at h2
      rw [abs_of_nonpos (by linarith : x - z ≤ 0)] at h1
      rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
      rw [abs_of_nonneg (by linarith : 0 ≤ y - z)] at h2
      linarith [abs_sub_le (sol z x) (sol z z) (sol z y)]
  rcases le_total x y with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x h

/-- The solution without its two kinks, a differentiable function. -/
def reg (z y : ℝ) : ℝ := sol z y + |y - z| + Q1 z * y

lemma reg_left (z y : ℝ) : HasDerivAt (fun y => lef z y + (z - y) + Q1 z * y) (y * lef z y) y := by
  refine (((lef_deriv z y).add ((hasDerivAt_id y).const_sub z)).add
    ((hasDerivAt_id y).const_mul (Q1 z))).congr_deriv ?_
  ring

lemma reg_right (z y : ℝ) :
    HasDerivAt (fun y => lef (-z) (-y) + (y - z) + Q1 z * y) (y * lef (-z) (-y)) y := by
  refine ((((lef_deriv (-z) (-y)).comp y (hasDerivAt_neg y)).add ((hasDerivAt_id y).sub_const z)).add
    ((hasDerivAt_id y).const_mul (Q1 z))).congr_deriv ?_
  rw [Q1_odd]; ring

lemma reg_deriv (z y : ℝ) : HasDerivAt (reg z) (y * sol z y) y := by
  have hl : EqOn (reg z) (fun y => lef z y + (z - y) + Q1 z * y) (Iic z) := fun x hx => by
    simp only [reg, sol_left hx, abs_of_nonpos (sub_nonpos.2 (mem_Iic.1 hx)), neg_sub]
  have hr : EqOn (reg z) (fun y => lef (-z) (-y) + (y - z) + Q1 z * y) (Ici z) := fun x hx => by
    simp only [reg, sol_right hx, abs_of_nonneg (sub_nonneg.2 (mem_Ici.1 hx))]
  rcases lt_trichotomy y z with h | rfl | h
  · rw [sol_left h.le]
    exact (reg_left z y).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iic_mem_nhds h) hl)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := y)]
    refine HasDerivWithinAt.union ?_ ?_
    · rw [sol_left le_rfl]
      exact (reg_left y y).hasDerivWithinAt.congr hl (hl self_mem_Iic)
    · rw [sol_right le_rfl]
      exact (reg_right y y).hasDerivWithinAt.congr hr (hr self_mem_Ici)
  · rw [sol_right h.le]
    exact (reg_right z y).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ici_mem_nhds h) hr)

/-- One step of Taylor's formula with the constant `C / 2`. -/
lemma taylor_half {f g : ℝ → ℝ} {C x : ℝ} (hd : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, |g y - g x| ≤ C * |y - x|) (e : ℝ) : |f x - f (x - e) - e * g x| ≤ C / 2 * e ^ 2 := by
  have hk (t : ℝ) : HasDerivAt (fun t => f x - f (x - t * e) - t * (e * g x))
      (e * g (x - t * e) - e * g x) t := by
    refine (((hd (x - t * e)).comp t (((hasDerivAt_id t).mul_const e).const_sub x)).const_sub (f x)
      |>.sub ((hasDerivAt_id t).mul_const (e * g x))).congr_deriv ?_
    ring
  have hB (t : ℝ) : HasDerivAt (fun t => C / 2 * e ^ 2 * t ^ 2) (C * e ^ 2 * t) t := by
    refine ((hasDerivAt_pow 2 t).const_mul (C / 2 * e ^ 2)).congr_deriv ?_
    simp; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ => (hk t).continuousAt.continuousWithinAt) (fun t _ => (hk t).hasDerivWithinAt)
    (by simp) hB (fun t ht => ?_) (right_mem_Icc.2 zero_le_one)
  · simpa only [norm_eq_abs, one_mul, one_pow, mul_one] using h
  · rw [norm_eq_abs, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg e)).trans_eq ?_
    rw [show x - t * e - x = -(t * e) by ring, abs_neg, abs_mul, abs_of_nonneg ht.1, ← sq_abs e]
    ring

lemma abs_step (z x e : ℝ) : |(|x - z| - |x - e - z|) - e * Real.sign (x - z)| ≤
    |e| * |Real.sign (x - z) - Real.sign (x - e - z)| := by
  rw [show x - e - z = x - z - e by ring]
  generalize x - z = u
  have hv : |u - e| = (u - e) * Real.sign (u - e) := by
    rcases lt_trichotomy (u - e) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hu : |u| = u * Real.sign u := by
    rcases lt_trichotomy u 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [hv, hu, show u * Real.sign u - (u - e) * Real.sign (u - e) - e * Real.sign u =
    (u - e) * (Real.sign u - Real.sign (u - e)) by ring, abs_mul]
  rcases lt_trichotomy u 0 with h | h | h <;> rcases lt_trichotomy (u - e) 0 with h' | h' | h'
  · simp [Real.sign_of_neg h, Real.sign_of_neg h']
  · rw [h', abs_zero, zero_mul]; positivity
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_pos h', abs_of_neg (by linarith : e < 0)]; linarith
  · subst h; rw [zero_sub, abs_neg]
  · rw [h', abs_zero, zero_mul]; positivity
  · subst h; rw [zero_sub, abs_neg]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_neg h', abs_of_pos (by linarith : 0 < e)]; linarith
  · rw [h', abs_zero, zero_mul]; positivity
  · simp [Real.sign_of_pos h, Real.sign_of_pos h']

/-- The step of the solution against its derivative at one end. -/
theorem sol_step (z x e : ℝ) :
    |sol z x - sol z (x - e) - e * (x * sol z x - Real.sign (x - z) - Q1 z)| ≤
      (|x| + 1.3) * e ^ 2 + |e| * |Real.sign (x - z) - Real.sign (x - e - z)| := by
  have h1 := taylor_half (C := 2 * |x| + 2.6) (x := x) (reg_deriv z) (fun y => by
    rw [show y * sol z y - x * sol z x = (y - x) * sol z y + x * (sol z y - sol z x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sol_nonneg z y)]
    nlinarith [mul_le_mul_of_nonneg_left (sol_le z y) (abs_nonneg (y - x)),
      mul_le_mul_of_nonneg_left (sol_lip z y x) (abs_nonneg x)]) e
  have h2 := abs_step z x e
  unfold reg at h1
  rw [show sol z x - sol z (x - e) - e * (x * sol z x - Real.sign (x - z) - Q1 z) =
    (sol z x + |x - z| + Q1 z * x - (sol z (x - e) + |x - e - z| + Q1 z * (x - e)) - e * (x * sol z x)) -
      ((|x - z| - |x - e - z|) - e * Real.sign (x - z)) by ring]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

end
end Halfspace.Analytic

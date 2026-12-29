import Noise.GaussSpec

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma phi_pos (x : ℝ) : 0 < phi x := mul_pos (half_pos k0_pos) (exp_pos _)

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  refine ((gauss_deriv' x).const_mul (k0 / 2)).congr_deriv ?_
  unfold phi
  ring

@[fun_prop] lemma phi_cont : Continuous phi := continuous_iff_continuousAt.2
  fun x => (phi_deriv x).continuousAt

@[simp] lemma phi_neg (x : ℝ) : phi (-x) = phi x := by simp [phi]
@[simp] lemma phi_abs (x : ℝ) : phi |x| = phi x := by simp [phi]

lemma phi_int : Integrable phi := gauss_integrable.const_mul _

lemma phi_pow_int (n : ℕ) : Integrable (fun x : ℝ => x ^ n * phi x) := by
  have hn : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) hn).const_mul (k0 / 2)
  simp only [rpow_natCast] at h
  apply h.congr
  filter_upwards with x
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring, phi]
  ring

lemma phi_first_int : Integrable (fun x : ℝ => x * phi x) := by
  simpa only [pow_one] using phi_pow_int 1

lemma phi_abs_int : Integrable (fun x : ℝ => |x| * phi x) := by
  simpa only [abs_mul, abs_of_pos (phi_pos _)] using phi_first_int.abs

lemma phi_half : (∫ x in Ioi (0 : ℝ), phi x) = 1 / 2 := by
  have h : k0 * √(π / 2) = 1 := by
    rw [k0, ← sqrt_mul (by positivity), show (2 : ℝ) / π * (π / 2) = 1 by field_simp, sqrt_one]
  unfold phi
  rw [integral_const_mul, gauss_int_Ioi]
  linarith

lemma phi_total : (∫ x : ℝ, phi x) = 1 := by
  simpa only [phi_abs, phi_half, mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    using integral_comp_abs (f := phi)

lemma Eg_neg_arg (f : ℝ → ℝ) : Eg (fun x => f (-x)) = Eg f := by
  simpa only [phi_neg, Eg] using integral_neg_eq_self (μ := volume) (fun x => f x * phi x)

lemma gparts_tail {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt f a)
    (hd : ∀ x > a, HasDerivAt f (f' x) x)
    (h0 : GInt f) (h1 : GInt f') (hx : GInt (fun x => x * f x)) :
    (∫ x in Ioi a, f' x * phi x) = (∫ x in Ioi a, x * f x * phi x) - f a * phi a := by
  have hp (x : ℝ) (h : a < x) : HasDerivAt (fun y => f y * phi y)
      (f' x * phi x - x * f x * phi x) x := by
    refine ((hd x h).mul (phi_deriv x)).congr_deriv ?_
    ring
  unfold GInt at *
  have hi := (h1.sub hx).integrableOn (s := Ioi a)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a) hp hi h0.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hc.mul (phi_cont.continuousAt (x := a))).continuousWithinAt hp hi ht
  rw [integral_sub h1.integrableOn hx.integrableOn, Pi.mul_apply] at he
  dsimp only at he
  linarith

lemma phi_first_tail (a : ℝ) : (∫ x in Ioi a, x * phi x) = phi a := by
  have h := gparts_tail (a := a) (f := fun _ => 1) (f' := fun _ => 0)
    continuousAt_const (fun x _ => hasDerivAt_const x 1)
    (by simpa [GInt] using phi_int) (by simp [GInt]) (by simpa [GInt] using phi_first_int)
  simp only [zero_mul, integral_zero, mul_one, one_mul] at h
  linarith

lemma phi_second_tail (a : ℝ) :
    (∫ x in Ioi a, x ^ 2 * phi x) = (∫ x in Ioi a, phi x) + a * phi a := by
  have h := gparts_tail (a := a) (f := fun x => x) (f' := fun _ => 1)
    continuousAt_id (fun x _ => hasDerivAt_id x) phi_first_int
    (by simpa [GInt] using phi_int) (by simpa [GInt, sq] using phi_pow_int 2)
  simp only [one_mul, ← sq] at h
  linarith

lemma Eg_abs : Eg (fun x => |x|) = k0 := by
  have h := integral_comp_abs (f := fun x => x * phi x)
  rw [phi_first_tail] at h
  simp only [phi_abs] at h
  rw [Eg, h]
  simp [phi]
  ring

lemma k0_le_one : k0 ≤ 1 := by
  nlinarith [k0_sq, (div_le_one pi_pos).2 (by linarith [pi_gt_three] : (2 : ℝ) ≤ π)]

variable {q : ℝ → ℝ} {L : ℝ}

lemma Lip.withBound (hq : Lip q L) (hL : 0 ≤ L) : LipschitzWith ⟨L, hL⟩ q := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact hq x y

lemma Lip.reflect (hq : Lip q L) : Lip (fun x => q (-x)) L := by
  intro x y
  simpa only [neg_sub_neg, abs_sub_comm y x] using hq (-x) (-y)

lemma Lip.of_deriv (hd : Differentiable ℝ q) (hb : ∀ x, |deriv q x| ≤ L) : Lip q L := by
  intro x y
  simpa only [norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (C := L) (fun z _ => by simpa using hb z) (mem_univ y) (mem_univ x)

lemma Lip.gint (hq : Lip q L) (hL : 0 ≤ L) : GInt q := by
  have hc := (hq.withBound hL).continuous
  refine Integrable.mono' ((phi_abs_int.const_mul L).add (phi_int.const_mul |q 0|))
    (hc.mul phi_cont).aestronglyMeasurable ?_
  filter_upwards with x
  have h := hq x 0
  rw [sub_zero] at h
  rw [norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
  have hh : |q x| ≤ L * |x| + |q 0| := by linarith [abs_sub_abs_le_abs_sub (q x) (q 0)]
  simpa only [Pi.add_apply, add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hh (phi_pos x).le

lemma Lip.center (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) : |q x - Eg q| ≤ L * (|x| + 1) := by
  have hi := hq.gint hL
  unfold GInt at hi
  have h := abs_integral_le_integral_abs (μ := volume) (f := fun y => q x * phi y - q y * phi y)
  rw [integral_sub (phi_int.const_mul _) hi, integral_const_mul, phi_total, mul_one] at h
  refine h.trans ?_
  have hh := (phi_int.const_mul (L * |x|)).add (phi_abs_int.const_mul L)
  refine (integral_mono (((phi_int.const_mul (q x)).sub hi).abs) hh (fun y => ?_)).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply, ← sub_mul, abs_mul, abs_of_pos (phi_pos _)]
    have ht := (hq x y).trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hL)
    simpa only [mul_add, add_mul, mul_assoc] using mul_le_mul_of_nonneg_right ht (phi_pos y).le
  · simp only [Pi.add_apply]
    rw [integral_add (phi_int.const_mul _) (phi_abs_int.const_mul _), integral_const_mul,
      integral_const_mul, phi_total, show (∫ y : ℝ, |y| * phi y) = k0 from Eg_abs]
    nlinarith [k0_le_one]

end
end Halfspace.Noise

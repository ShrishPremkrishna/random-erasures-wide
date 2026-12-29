import Noise.GaussDerivatives

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma phi_bound (x : ℝ) : |phi x| ≤ 1 := by
  rw [abs_of_pos (phi_pos _), phi]
  have h : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  nlinarith [k0_le_one, k0_pos]

lemma Eg_deriv {F D : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hf : ∀ a, Continuous (F a)) (hd : ∀ a, Continuous (D a))
    (hb : ∀ a x, |F a x| ≤ 1) (hi : GInt B) (hB : ∀ a x, |D a x| ≤ B x)
    (he : ∀ a x, HasDerivAt (fun b => F b x) (D a x) a) (a : ℝ) :
    HasDerivAt (fun b => Eg (F b)) (Eg (D a)) a := by
  have hiF : Integrable (fun y => F a y * phi y) := by
    refine Integrable.mono' phi_int ((hf a).mul phi_cont).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
    exact mul_le_of_le_one_left (phi_pos _).le (hb _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := fun b y => F b y * phi y) (F' := fun b y => D b y * phi y)
    (bound := fun y => B y * phi y) univ_mem
    (Eventually.of_forall fun b => ((hf b).mul phi_cont).aestronglyMeasurable) hiF
    ((hd a).mul phi_cont).aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards with y b _
    rw [norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
    exact mul_le_mul_of_nonneg_right (hB b y) (phi_pos _).le
  · exact Eventually.of_forall fun y b _ => (he b y).mul_const _

lemma same_deriv_at_zero {f g d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (hg : ∀ x, HasDerivAt g (d x) x)
    (hz : f 0 = g 0) (x : ℝ) : f x = g x := by
  have h (z : ℝ) : HasDerivAt (fun y => f y - g y) 0 z := by
    simpa using! (hf z).sub (hg z)
  have he := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
    (fun y => (h y).deriv) x 0
  simpa only [hz, sub_self, sub_eq_zero] using he

lemma phi_product {x y u v : ℝ} (h : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    phi x * phi y = phi u * phi v := by
  unfold phi
  rw [mul_mul_mul_comm, ← exp_add, mul_mul_mul_comm (k0 / 2) (exp (-u ^ 2 / 2)), ← exp_add,
    show -x ^ 2 / 2 + -y ^ 2 / 2 = -u ^ 2 / 2 + -v ^ 2 / 2 by linarith]

lemma phi_complete (a b x : ℝ) : phi (a * x + b) * phi x =
    phi (b / √(1 + a ^ 2)) * phi (√(1 + a ^ 2) * x + a * b / √(1 + a ^ 2)) := by
  apply phi_product
  have hp : 0 < 1 + a ^ 2 := by positivity
  have hs := sq_sqrt hp.le
  field_simp
  ring_nf
  simp only [show √(1 + a ^ 2) ^ 4 = (1 + a ^ 2) ^ 2 by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, hs], hs]
  ring

lemma gauss_affine (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, f (a * x + b)) = (∫ x : ℝ, f x) / a := by
  rw [Measure.integral_comp_mul_left (fun y => f (y + b)), integral_add_right_eq_self,
    abs_of_pos (inv_pos.2 ha), smul_eq_mul, inv_mul_eq_div]

lemma Q1_convolve (a b : ℝ) : Eg (fun x => Q1 (a * x + b)) = Q1 (b / √(1 + a ^ 2)) := by
  let d := √(1 + a ^ 2)
  have hp : 0 < d := by unfold d; positivity
  have hd (z : ℝ) : HasDerivAt (fun b => Eg fun x => Q1 (a * x + b))
      (2 * phi (z / d) / d) z := by
    have hh := Eg_deriv (F := fun b x => Q1 (a * x + b)) (D := fun b x => 2 * phi (a * x + b))
      (B := fun _ => 2) (fun _ => by fun_prop) (fun _ => by fun_prop) (fun _ _ => Q1_bound _)
      (phi_int.const_mul _) (fun b x => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [phi_bound (a * x + b)]) (fun b x => by
          simpa using! (Q1_deriv_phi _).comp b ((hasDerivAt_id' b).const_add (a * x))) z
    refine hh.congr_deriv ?_
    unfold Eg
    simp only [mul_assoc, phi_complete]
    rw [integral_const_mul, integral_const_mul, gauss_affine phi hp, phi_total]
    unfold d
    ring
  refine same_deriv_at_zero hd (g := fun z => Q1 (z / d)) (fun z => ?_) ?_ b
  · refine ((Q1_deriv_phi _).comp z ((hasDerivAt_id' z).div_const d)).congr_deriv ?_
    ring
  · have he := Eg_neg_arg (fun x => Q1 (a * x))
    simp only [mul_neg, Q1_odd, Eg, neg_mul, integral_neg] at he
    simp only [add_zero, zero_div, Q1_zero, Eg]
    linarith

lemma phi_abs_scaled (a : ℝ) :
    Eg (fun x => 2 * phi (a * x) * |x|) = 2 / π * (1 / (1 + a ^ 2)) := by
  let d := √(1 + a ^ 2)
  have hp : 0 < d := by unfold d; positivity
  have hs : d ^ 2 = 1 + a ^ 2 := sq_sqrt (by positivity)
  have he (x : ℝ) : 2 * phi (a * x) * |x| * phi x =
      (k0 / d) * (|d * x| * phi (d * x)) := by
    have hh := phi_complete a 0 x
    simp only [add_zero, mul_zero, zero_div] at hh
    change phi (a * x) * phi x = phi 0 * phi (d * x) at hh
    rw [show phi 0 = k0 / 2 by simp [phi]] at hh
    rw [abs_mul, abs_of_pos hp]
    calc
      _ = 2 * |x| * (phi (a * x) * phi x) := by ring
      _ = _ := by rw [hh]; field_simp
  simp only [Eg, he]
  have hh := gauss_affine (fun y => |y| * phi y) hp 0
  simp only [add_zero] at hh
  rw [integral_const_mul, hh,
    show (∫ y : ℝ, |y| * phi y) = k0 from Eg_abs, ← k0_sq, ← hs]
  ring

lemma sign_arcsin (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : signCurve r 0 = G r := by
  have hd (a : ℝ) : HasDerivAt (fun b => Eg fun x => Q1 (b * |x|))
      (2 / π * (1 / (1 + a ^ 2))) a := by
    rw [← phi_abs_scaled]
    refine Eg_deriv (F := fun b x => Q1 (b * |x|)) (D := fun b x => 2 * phi (b * x) * |x|)
      (B := fun x => 2 * |x|) (fun _ => by fun_prop) (fun _ => by fun_prop)
      (fun _ _ => Q1_bound _) ?_ ?_ ?_ a
    · simp only [GInt, mul_assoc]
      exact phi_abs_int.const_mul _
    · intro b x
      rw [abs_mul, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (phi_bound _)) two_pos.le
    · intro b x
      refine ((Q1_deriv_phi _).comp b ((hasDerivAt_id' b).mul_const |x|)).congr_deriv ?_
      have hb : phi (b * |x|) = phi (b * x) := by rcases abs_choice x with h|h <;> simp [h]
      rw [one_mul, hb]
  have he (x : ℝ) : Real.sign (x - 0) * H r 0 x = Q1 (slope r * |x|) := by
    simp only [sub_zero, H, slope, div_mul_eq_mul_div]
    rcases lt_trichotomy x 0 with h|h|h
    · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg, neg_div, Q1_odd, neg_one_mul]
    · simp [h, Q1_zero]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  simp only [signCurve, he, G, arcsin_eq_arctan (show r ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hr'⟩)]
  exact same_deriv_at_zero hd (g := fun x => 2 / π * arctan x)
    (fun x => (hasDerivAt_arctan x).const_mul _) (by simp [Eg, Q1_zero]) (slope r)

theorem gauss_convolution : GaussConvolution := ⟨Q1_convolve, sign_arcsin⟩

end
end Halfspace.Noise

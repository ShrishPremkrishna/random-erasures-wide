import Erasure.Defs
import Half.Fourier1d

/-!
# Exchange of the factors `1 + i w` for `exp (i w + w ^ 2 / 2)`

For real numbers `w j` the two products over `j` of `1 + i w j x j` and of `exp (i w j x j + w j ^ 2 / 2)` are compared by exchanging one factor at a time.
`Dw_norm` is the bound at each point, `Dw_signed` the bound for the mean against the sign of a linear form: there the part of the `j`-th exchange that is
odd in `x j` counts only where the coordinate `j` can change the sign.
-/
namespace Halfspace.Erasure.Scalar
open Real Finset Noise
open Complex (I)
noncomputable section

lemma osc (a : ℝ) : ‖(1 + a * I) * Complex.exp (-(a * I) - a ^ 2 / 2) - 1‖ ≤ |a| ^ 3 / 3 := by
  let f : ℝ → ℂ := fun s => (1 + (s * a : ℝ) * I) * Complex.exp (-((s * a : ℝ) * I) - (s * a : ℝ) ^ 2 / 2) - 1
  let f' : ℝ → ℂ := fun s => -(I * (a ^ 3 * s ^ 2 : ℝ)) * Complex.exp (-((s * a : ℝ) * I) - (s * a : ℝ) ^ 2 / 2)
  have hd (s : ℝ) : HasDerivAt f (f' s) s := by
    have h0 : HasDerivAt (fun s : ℝ => ((s * a : ℝ) : ℂ)) (a : ℂ) s := by
      simpa using ((hasDerivAt_id' s).mul_const a).ofReal_comp
    have h1 := (h0.mul_const I).const_add 1
    have h2 := ((h0.mul_const I).neg.sub ((h0.pow 2).div_const 2)).cexp
    refine ((h1.mul h2).sub_const 1).congr_deriv ?_
    simp only [f', Pi.pow_apply]
    push_cast
    linear_combination (-(s : ℂ) * a ^ 2) * Complex.exp (-((s * a) * I) - (s * a) ^ 2 / 2) * Complex.I_sq
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := 0) (b := 1)
    (B := fun s => |a| ^ 3 * s ^ 3 / 3) (B' := fun s => |a| ^ 3 * s ^ 2)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt) (by simp [f])
    (fun s => by
      refine (((hasDerivAt_pow 3 s).const_mul (|a| ^ 3)).div_const 3).congr_deriv ?_
      simp; ring)
    (fun s _ => by
      simp only [f', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_exp]
      rw [norm_eq_abs, norm_eq_abs, abs_pow, abs_of_nonneg (sq_nonneg s)]
      refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
      have e : (-((s * a : ℝ) * I) - ((s * a : ℝ) : ℂ) ^ 2 / 2).re = -((s * a) ^ 2 / 2) := by
        rw [show ((s * a : ℝ) : ℂ) ^ 2 / 2 = (((s * a) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.re_ofReal_mul,
          Complex.I_re]
        ring
      rw [e]; linarith [sq_nonneg (s * a)])
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
  simpa [f] using h

/-- The new factor. -/
def gf (a : ℝ) : ℂ := Complex.exp (a * I + (a ^ 2 / 2 : ℝ))

lemma gf_norm (a : ℝ) : ‖gf a‖ = exp (a ^ 2 / 2) := by
  rw [gf, Complex.norm_exp]; congr 1; simp [-Complex.ofReal_div, -Complex.ofReal_pow]

lemma ff_norm (a : ℝ) : ‖(1 + a * I : ℂ)‖ ≤ exp (a ^ 2 / 2) := by
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  rw [Complex.sq_norm, ← exp_natCast_mul]
  have : Complex.normSq (1 + a * I) = a ^ 2 + 1 := by
    have := Complex.normSq_add_mul_I 1 a
    push_cast at this; rw [this]; ring
  rw [this]
  convert add_one_le_exp (a ^ 2) using 2
  push_cast; ring

lemma change_norm (a : ℝ) : ‖(1 + a * I : ℂ) - gf a‖ ≤ |a| ^ 3 / 3 * exp (a ^ 2 / 2) := by
  have e : (1 + a * I : ℂ) - gf a = ((1 + a * I) * Complex.exp (-(a * I) - a ^ 2 / 2) - 1) * gf a := by
    rw [sub_mul, one_mul, mul_assoc, gf, ← Complex.exp_add]
    rw [show -(a * I : ℂ) - a ^ 2 / 2 + (a * I + ((a ^ 2 / 2 : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
  rw [e, norm_mul, gf_norm]
  exact mul_le_mul_of_nonneg_right (osc a) (exp_pos _).le

lemma gf_re (a : ℝ) : (gf a).re = exp (a ^ 2 / 2) * cos a := by
  rw [gf, Complex.exp_re]; simp [-Complex.ofReal_div, -Complex.ofReal_pow]

lemma gf_im (a : ℝ) : (gf a).im = exp (a ^ 2 / 2) * sin a := by
  rw [gf, Complex.exp_im]; simp [-Complex.ofReal_div, -Complex.ofReal_pow]

/-- The odd part of the change. -/
lemma change_odd (a : ℝ) : |a - exp (a ^ 2 / 2) * sin a| ≤ |a| ^ 3 / 3 * exp (a ^ 2 / 2) := by
  have h := (Complex.abs_im_le_norm _).trans (change_norm a)
  rwa [Complex.sub_im, gf_im, show (1 + a * I : ℂ).im = a by simp] at h

lemma cos_upper4 (a : ℝ) : cos a ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 := by
  have h := le_of_deriv_nonneg (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (f' := fun y => sin y - (y - y ^ 3 / 6)) (b := |a|)
    (fun y => by
      refine ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y) |>.congr_deriv ?_
      simp; ring)
    (by simp) (fun y h0 _ => by
      rcases h0.eq_or_lt with rfl | h
      · simp
      · linarith [sin_gt_sub_cube h]) |a| (abs_nonneg a) le_rfl
  simp only [cos_abs, sq_abs, show |a| ^ 4 = a ^ 4 from (show Even 4 by decide).pow_abs a] at h
  linarith

/-- The even part of the change. -/
lemma change_even (a : ℝ) : |1 - exp (a ^ 2 / 2) * cos a| ≤ a ^ 4 / 8 * exp (a ^ 2 / 2) := by
  have hp := exp_pos (a ^ 2 / 2)
  have e : 1 - exp (a ^ 2 / 2) * cos a = (exp (-(a ^ 2 / 2)) - cos a) * exp (a ^ 2 / 2) := by
    rw [sub_mul, ← exp_add, neg_add_cancel, exp_zero]; ring
  rw [e, abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have h1 := add_one_le_exp (-(a ^ 2 / 2))
  have h2 : exp (-(a ^ 2 / 2)) ≤ 1 - a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2 := by
    have hq := quadratic_le_exp_of_nonneg (show 0 ≤ a ^ 2 / 2 by positivity)
    rw [exp_neg, inv_le_iff_one_le_mul₀ hp]
    have h0 : 0 ≤ a ^ 2 / 2 := by positivity
    generalize a ^ 2 / 2 = y at *
    have : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hq this.le, pow_nonneg h0 4, pow_nonneg h0 3]
  have h3 := one_sub_sq_div_two_le_cos (x := a)
  have h4 := cos_upper4 a
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a ^ 2)]
  · nlinarith [sq_nonneg (a ^ 2)]

/-! ## The exchange -/

variable {n : ℕ}

/-- The difference of the two products. -/
def Dw (w : Fin n → ℝ) (x : Cube n) : ℂ := ∏ j, (1 + (w j * sg (x j) : ℝ) * I) - ∏ j, gf (w j * sg (x j))

/-- The factors that stay when the factor `j` is exchanged. -/
def Pw (w : Fin n → ℝ) (j : Fin n) (x : Cube n) : ℂ :=
  (∏ i with i < j, (1 + (w i * sg (x i) : ℝ) * I)) * ∏ i with j < i, gf (w i * sg (x i))

lemma Dw_eq (w : Fin n → ℝ) (x : Cube n) :
    Dw w x = ∑ j, ((1 + (w j * sg (x j) : ℝ) * I) - gf (w j * sg (x j))) * Pw w j x := by
  have h := prod_add_ordered univ (fun j => gf (w j * sg (x j))) fun j => (1 + (w j * sg (x j) : ℝ) * I) - gf (w j * sg (x j))
  simp only [add_sub_cancel] at h
  rw [Dw, h, add_sub_cancel_left]
  exact sum_congr rfl fun j _ => by rw [Pw, mul_assoc]

lemma sgw_sq (a : ℝ) (b : Bool) : (a * sg b) ^ 2 = a ^ 2 := by rw [mul_pow, sg_sq, mul_one]

lemma Pw_norm (w : Fin n → ℝ) (j : Fin n) (x : Cube n) :
    exp (w j ^ 2 / 2) * ‖Pw w j x‖ ≤ exp (∑ i, w i ^ 2 / 2) := by
  have h1 : ‖∏ i with i < j, (1 + (w i * sg (x i) : ℝ) * I : ℂ)‖ ≤ ∏ i with i < j, exp (w i ^ 2 / 2) := by
    rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    simpa only [sgw_sq] using ff_norm (w i * sg (x i))
  have h2 : ‖∏ i with j < i, gf (w i * sg (x i))‖ = ∏ i with j < i, exp (w i ^ 2 / 2) := by
    rw [norm_prod]
    exact prod_congr rfl fun i _ => by rw [gf_norm, sgw_sq]
  have e : exp (∑ i, w i ^ 2 / 2) = exp (w j ^ 2 / 2) * ((∏ i with i < j, exp (w i ^ 2 / 2)) * ∏ i with j < i, exp (w i ^ 2 / 2)) := by
    rw [exp_sum, ← mul_prod_erase univ _ (mem_univ j), ← prod_union (disjoint_filter.2 fun i _ h h' => lt_asymm h h')]
    congr 2
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ne_iff_lt_or_gt
  rw [e, Pw, norm_mul, h2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 ?_) (exp_pos _).le
  exact prod_nonneg fun _ _ => (exp_pos _).le

/-- The bound at every point. -/
theorem Dw_norm (w : Fin n → ℝ) (x : Cube n) : ‖Dw w x‖ ≤ (∑ j, |w j| ^ 3) / 3 * exp (∑ i, w i ^ 2 / 2) := by
  rw [Dw_eq, sum_div, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have h := change_norm (w j * sg (x j))
  rw [sgw_sq, abs_mul, abs_sg, mul_one] at h
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Pw_norm w j x) (by positivity)

lemma Pw_fl (w : Fin n → ℝ) (j : Fin n) (x : Cube n) : Pw w j (fl j x) = Pw w j x := by
  unfold Pw
  rw [prod_congr rfl fun i hi => show (1 + (w i * sg (fl j x i) : ℝ) * I : ℂ) = 1 + (w i * sg (x i) : ℝ) * I by
      rw [sg_fl, ite_eq_right (ne_of_lt (mem_filter.1 hi).2)],
    prod_congr rfl fun i hi => show gf (w i * sg (fl j x i)) = gf (w i * sg (x i)) by
      rw [sg_fl, ite_eq_right (ne_of_gt (mem_filter.1 hi).2)]]

/-- The coordinate `j` changes the sign only near zero. -/
lemma sign_change {y a : ℝ} (h : 2 * |a| < |y|) : Real.sign (y - 2 * a) = Real.sign y := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith [abs_nonneg a])]
  · rw [abs_of_nonpos hy] at h
    rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith [abs_nonneg a])]

lemma abs_sign_le (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> simp

/-- The indicator of `|lin v x| ≤ t`. -/
def small (v : Fin n → ℝ) (t : ℝ) (x : Cube n) : ℝ := if |lin v x| ≤ t then 1 else 0

lemma pivot (v : Fin n → ℝ) (j : Fin n) (R : Cube n → ℝ) (hR : ∀ x, R (fl j x) = R x) {C : ℝ} (hC : ∀ x, |R x| ≤ C) :
    |Ex fun x => Real.sign (lin v x) * (sg (x j) * R x)| ≤ C * Ex (small v (2 * |v j|)) := by
  have h := Ex_equiv (fl j) fun x => Real.sign (lin v x) * (sg (x j) * R x)
  simp only [hR, sg_fl, ite_true, lin_fl] at h
  have e : (Ex fun x => Real.sign (lin v x) * (sg (x j) * R x)) =
      Ex fun x => (Real.sign (lin v x) - Real.sign (lin v x - 2 * (v j * sg (x j)))) / 2 * (sg (x j) * R x) := by
    have e1 (x : Cube n) : (Real.sign (lin v x) - Real.sign (lin v x - 2 * (v j * sg (x j)))) / 2 * (sg (x j) * R x) =
        1 / 2 * (Real.sign (lin v x) * (sg (x j) * R x) + Real.sign (lin v x - 2 * (v j * sg (x j))) * (-sg (x j) * R x)) := by ring
    rw [Ex_congr e1, Ex_mul_left, Ex_add, h]; ring
  rw [e, ← Ex_mul_left]
  refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
  have hC0 := (abs_nonneg _).trans (hC x)
  rw [abs_mul, abs_mul, abs_sg, one_mul, mul_comm C]
  unfold small
  split_ifs with hs
  · refine mul_le_mul ?_ (hC x) (abs_nonneg _) zero_le_one
    rw [abs_div, abs_two, div_le_one two_pos]
    exact (abs_sub _ _).trans (by linarith [abs_sign_le (lin v x), abs_sign_le (lin v x - 2 * (v j * sg (x j)))])
  · rw [sign_change (by rwa [abs_mul, abs_sg, mul_one, ← not_le])]
    simp

/-- The mean against the sign. -/
theorem Dw_signed (v w : Fin n → ℝ) :
    |Ex fun x => Real.sign (lin v x) * (Dw w x).im| ≤
      (∑ j, (w j ^ 4 / 8 + |w j| ^ 3 / 3 * Ex (small v (2 * |v j|)))) * exp (∑ i, w i ^ 2 / 2) := by
  have hx (j : Fin n) (x : Cube n) : (((1 + (w j * sg (x j) : ℝ) * I) - gf (w j * sg (x j))) * Pw w j x).im =
      (1 - exp (w j ^ 2 / 2) * cos (w j)) * (Pw w j x).im + sg (x j) * ((w j - exp (w j ^ 2 / 2) * sin (w j)) * (Pw w j x).re) := by
    rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, gf_im, gf_re, sgw_sq]
    cases x j <;> simp [sg]; ring
  have e (x : Cube n) : Real.sign (lin v x) * (Dw w x).im = ∑ j,
      ((1 - exp (w j ^ 2 / 2) * cos (w j)) * (Real.sign (lin v x) * (Pw w j x).im) +
        Real.sign (lin v x) * (sg (x j) * ((w j - exp (w j ^ 2 / 2) * sin (w j)) * (Pw w j x).re))) := by
    rw [Dw_eq, Complex.im_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [hx]; ring
  rw [Ex_congr e, Ex_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  set E := exp (∑ i, w i ^ 2 / 2)
  have hp := exp_pos (w j ^ 2 / 2)
  have hP (x : Cube n) := Pw_norm w j x
  rw [Ex_add, Ex_mul_left, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have h1 : |Ex fun x => Real.sign (lin v x) * (Pw w j x).im| ≤ E / exp (w j ^ 2 / 2) := by
      refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans_eq (Ex_const _))
      rw [le_div_iff₀' hp, abs_mul]
      refine (mul_le_mul_of_nonneg_left ?_ hp.le).trans (hP x)
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)).trans (Complex.abs_im_le_norm _)
    calc _ ≤ (w j ^ 4 / 8 * exp (w j ^ 2 / 2)) * (E / exp (w j ^ 2 / 2)) :=
          mul_le_mul (change_even _) h1 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  · have h2 := pivot v j (fun x => (w j - exp (w j ^ 2 / 2) * sin (w j)) * (Pw w j x).re) (fun x => by rw [Pw_fl])
      (C := |w j| ^ 3 / 3 * E) fun x => by
        rw [abs_mul]
        calc _ ≤ (|w j| ^ 3 / 3 * exp (w j ^ 2 / 2)) * ‖Pw w j x‖ :=
              mul_le_mul (change_odd _) (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hP x) (by positivity)
    exact h2.trans_eq (by ring)

end
end Halfspace.Erasure.Scalar

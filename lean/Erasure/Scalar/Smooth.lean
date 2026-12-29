import Erasure.Defs
import Noise.SteinThird
import Noise.GaussConvolution

/-!
# Smooth comparison with the normal law for the scalar error function (Lemmas 9.1 and 9.2)

`qf b x = sign x * (Q1 (b x) - k0 b x)` is twice continuously differentiable, with third derivative at most `k0 b ^ 3` away from zero. The solution of
Stein's equation has a third derivative at most twelve times this, and the trapezoid rule on each edge of the cube gives `smooth_compare`.
-/
namespace Halfspace.Erasure.Scalar
open Real Noise Filter Topology
noncomputable section

/-! ## Functions multiplied by the sign -/

lemma sgn_mul_le (x y : ℝ) : |Real.sign x * y| ≤ |y| := by
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> simp

lemma sgn_deriv_ne {f : ℝ → ℝ} {d x : ℝ} (hx : x ≠ 0) (h : HasDerivAt f d x) :
    HasDerivAt (fun y => Real.sign y * f y) (Real.sign x * d) x := by
  refine (h.const_mul (Real.sign x)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hx with hn | hp
  · filter_upwards [gt_mem_nhds hn] with y hy
    rw [Real.sign_of_neg hy, Real.sign_of_neg hn]
  · filter_upwards [lt_mem_nhds hp] with y hy
    rw [Real.sign_of_pos hy, Real.sign_of_pos hp]

lemma sgn_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hf : f 0 = 0) (hg : g 0 = 0) (x : ℝ) :
    HasDerivAt (fun y => Real.sign y * f y) (Real.sign x * g x) x := by
  by_cases hx : x = 0
  · subst x
    have h := (hd 0).tendsto_slope_zero
    rw [hg] at h ⊢
    rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => ‖t⁻¹ • (f (0 + t) - f 0)‖) (fun t => ?_) (by simpa only [norm_zero] using h.norm)
    simp only [hf, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sgn_mul_le _ _) (abs_nonneg _)
  · exact sgn_deriv_ne hx (hd x)

lemma sgn_cont {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0) (hd : ∀ x, DifferentiableAt ℝ f x) :
    Continuous (fun y => Real.sign y * f y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have ht := (hc.tendsto 0).norm
    rw [h0, norm_zero] at ht
    rw [ContinuousAt, h0, mul_zero]
    exact squeeze_zero_norm (fun y => by simpa only [norm_eq_abs] using sgn_mul_le y (f y)) ht
  · exact (sgn_deriv_ne hx (hd x).hasDerivAt).continuousAt

/-! ## The test function -/

/-- The scalar error function. -/
def qf (b x : ℝ) : ℝ := Real.sign x * (Q1 (b * x) - k0 * b * x)
/-- The Gauss function at `b x`. -/
def eb (b x : ℝ) : ℝ := exp (-(b * x) ^ 2 / 2)
def qf1 (b x : ℝ) : ℝ := k0 * b * (eb b x - 1)
def qf2 (b x : ℝ) : ℝ := -(k0 * b ^ 3) * (x * eb b x)
def qf3 (b x : ℝ) : ℝ := -(k0 * b ^ 3) * ((1 - (b * x) ^ 2) * eb b x)

lemma eb_deriv (b x : ℝ) : HasDerivAt (eb b) (-(b ^ 2 * x) * eb b x) x := by
  refine ((gauss_deriv' (b * x)).comp x ((hasDerivAt_id' x).const_mul b)).congr_deriv ?_
  unfold eb; ring

lemma eb_le (b x : ℝ) : 0 < eb b x ∧ eb b x ≤ 1 := ⟨exp_pos _, exp_le_one_iff.2 (by nlinarith [sq_nonneg (b * x)])⟩

lemma d0 (b x : ℝ) : HasDerivAt (fun x => Q1 (b * x) - k0 * b * x) (qf1 b x) x := by
  refine (((Q1_deriv (b * x)).comp x ((hasDerivAt_id' x).const_mul b)).sub ((hasDerivAt_id' x).const_mul (k0 * b))).congr_deriv ?_
  unfold qf1 eb; ring

lemma d1 (b x : ℝ) : HasDerivAt (qf1 b) (qf2 b x) x := by
  refine (((eb_deriv b x).sub_const 1).const_mul (k0 * b)).congr_deriv ?_
  unfold qf2; ring

lemma d2' (b x : ℝ) : HasDerivAt (qf2 b) (qf3 b x) x := by
  refine (((hasDerivAt_id' x).mul (eb_deriv b x)).const_mul (-(k0 * b ^ 3))).congr_deriv ?_
  unfold qf3; ring

lemma qf3_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |qf3 b x| ≤ k0 * b ^ 3 := by
  have hk := k0_pos
  rw [qf3, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ k0 * b ^ 3)]
  refine mul_le_of_le_one_right (by positivity) ?_
  have h1 := eb_le b x
  have hy := sq_nonneg (b * x)
  have h2 : eb b x * (1 + (b * x) ^ 2 / 2 + ((b * x) ^ 2 / 2) ^ 2 / 2) ≤ 1 := by
    have h3 : eb b x * exp ((b * x) ^ 2 / 2) = 1 := by rw [eb, ← exp_add]; simp [neg_div]
    exact (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (by positivity)) h1.1.le).trans_eq h3
  rw [abs_le]
  generalize (b * x) ^ 2 = y at *
  constructor
  · nlinarith [mul_nonneg h1.1.le (sq_nonneg (y - 2))]
  · nlinarith [mul_nonneg h1.1.le hy]

lemma qf_test {b : ℝ} (hb : 0 ≤ b) : SteinTest (qf b) (k0 * b) (k0 * b ^ 3) := by
  have hk := k0_pos
  have h0 : Q1 (b * 0) - k0 * b * 0 = 0 := by simp [Q1_zero]
  have h1 : qf1 b 0 = 0 := by simp [qf1, eb]
  have h2 : qf2 b 0 = 0 := by simp [qf2]
  have e0 (x) : HasDerivAt (qf b) (Real.sign x * qf1 b x) x := sgn_deriv (d0 b) h0 h1 x
  have e1 : deriv (qf b) = fun x => Real.sign x * qf1 b x := funext fun x => (e0 x).deriv
  have e2 (x) : HasDerivAt (deriv (qf b)) (Real.sign x * qf2 b x) x := by rw [e1]; exact sgn_deriv (d1 b) h1 h2 x
  have e3 : d2 (qf b) = fun x => Real.sign x * qf2 b x := funext fun x => (e2 x).deriv
  have hd : Differentiable ℝ (qf b) := fun x => (e0 x).differentiableAt
  refine ⟨by positivity, by positivity, Lip.of_deriv hd fun x => ?_, fun x => ?_, hd, fun x => (e2 x).differentiableAt, ?_, fun x hx => ?_⟩
  · rw [e1]
    refine (sgn_mul_le _ _).trans ?_
    rw [qf1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k0 * b)]
    refine mul_le_of_le_one_right (by positivity) ?_
    have := eb_le b x
    rw [abs_le]; constructor <;> linarith
  · rw [qf, qf, Real.sign_neg, mul_neg, Q1_odd]; ring
  · rw [e3]
    exact sgn_cont (continuous_iff_continuousAt.2 fun x => (d2' b x).continuousAt) h2 fun x => (d2' b x).differentiableAt
  · rw [d3, e3]
    have := sgn_deriv_ne hx (d2' b x)
    exact ⟨this.differentiableAt, this.deriv ▸ (sgn_mul_le _ _).trans (qf3_le hb x)⟩

/-! ## The comparison -/

/-- The solution of Stein's equation has a bounded derivative. -/
lemma stein_first {q : ℝ → ℝ} {L : ℝ} (hq : Lip q L) (hL : 0 ≤ L) (x : ℝ) : |deriv (stein q) x| ≤ 7 * L := by
  rcases le_total 1 |x| with h | h
  · have h1 := hq.stein_x_deriv hL x
    rw [abs_mul] at h1
    nlinarith [abs_nonneg (deriv (stein q) x)]
  · rw [(hq.stein_deriv hL x).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := hq.stein_bound hL x
    have h2 := hq.center hL x
    nlinarith [abs_nonneg (stein q x), abs_nonneg x]

/-- A bound for a function from a power bound of its derivative. -/
lemma pow_mvt {f g : ℝ → ℝ} {x y c : ℝ} (k : ℕ) (hxy : x ≤ y) (hd : ∀ z, HasDerivAt f (g z) z)
    (hb : ∀ z, x ≤ z → |g z| ≤ c * ((k + 1) * (z - x) ^ k)) : |f y - f x| ≤ c * (y - x) ^ (k + 1) := by
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun z => f z - f x) (f' := g) (a := x) (b := y)
    (B := fun z => c * (z - x) ^ (k + 1)) (B' := fun z => c * ((k + 1) * (z - x) ^ k))
    (fun z _ => ((hd z).sub_const _).continuousAt.continuousWithinAt) (fun z _ => ((hd z).sub_const _).hasDerivWithinAt) (by simp)
    (fun z => by
      refine ((((hasDerivAt_id' z).sub_const x).pow (k + 1)).const_mul c).congr_deriv ?_
      simp)
    (fun z hz => hb z hz.1) (show y ∈ Set.Icc x y from ⟨hxy, le_rfl⟩)
  simpa only [norm_eq_abs] using h

/-- The trapezoid rule. -/
lemma trapezoid {F : ℝ → ℝ} {C : ℝ} (h1 : Differentiable ℝ F) (h2 : Differentiable ℝ (deriv F)) (h3 : Differentiable ℝ (d2 F))
    (hC : ∀ x, |d3 F x| ≤ C) (x y : ℝ) :
    |F y - F x - (y - x) / 2 * (deriv F x + deriv F y)| ≤ C / 12 * |y - x| ^ 3 := by
  have main (x y : ℝ) (hxy : x ≤ y) : |F y - F x - (y - x) / 2 * (deriv F x + deriv F y)| ≤ C / 12 * |y - x| ^ 3 := by
    let T := fun z => F z - F x - (z - x) / 2 * (deriv F x + deriv F z)
    let U := fun z => (deriv F z - deriv F x) / 2 - (z - x) / 2 * d2 F z
    have dt (z : ℝ) : HasDerivAt T (U z) z := by
      have hd := (hasDerivAt_id' z).sub_const x
      refine (((h1 z).hasDerivAt.sub_const (F x)).sub ((hd.div_const 2).mul ((h2 z).hasDerivAt.const_add (deriv F x)))).congr_deriv ?_
      simp only [U, d2]; ring
    have du (z : ℝ) : HasDerivAt U (-(z - x) / 2 * d3 F z) z := by
      have hd := (hasDerivAt_id' z).sub_const x
      refine ((((h2 z).hasDerivAt.sub_const (deriv F x)).div_const 2).sub ((hd.div_const 2).mul (h3 z).hasDerivAt)).congr_deriv ?_
      simp only [d3, d2]; ring
    have hu (z : ℝ) (hz : x ≤ z) : |U z| ≤ C / 4 * (z - x) ^ 2 := by
      have h := pow_mvt (c := C / 4) 1 hz du fun w hw => by
        rw [abs_mul, abs_div, abs_neg, abs_two, abs_of_nonneg (sub_nonneg.2 hw)]
        have := mul_le_mul_of_nonneg_left (hC w) (show 0 ≤ (w - x) / 2 by linarith)
        refine this.trans_eq ?_
        push_cast; ring
      simpa [U] using h
    have h := pow_mvt (c := C / 12) 2 hxy dt fun w hw => (hu w hw).trans_eq (by push_cast; ring)
    rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    simpa [T] using h
  rcases le_total x y with h | h
  · exact main x y h
  · have := main y x h
    rw [abs_sub_comm x y] at this
    rw [← abs_neg]
    convert this using 2; ring

variable {n : ℕ}

lemma edge_mean (i : Fin n) (F : Cube n → ℝ) : Ex (fun x => sg (x i) * (F x - F (fl i x)) / 2) = Ex (fun x => F x * sg (x i)) := by
  have h := Ex_equiv (fl i) (fun x => F x * sg (x i))
  simp only [sg_fl, ite_true, mul_neg, Ex_neg] at h
  have he (x : Cube n) : sg (x i) * (F x - F (fl i x)) / 2 = (F x * sg (x i) - F (fl i x) * sg (x i)) / 2 := by ring
  rw [Ex_congr he, Ex_div, Ex_sub]
  linarith

lemma edge_trapezoid (u : Fin n → ℝ) (i : Fin n) {F : ℝ → ℝ} {C : ℝ} (h1 : Differentiable ℝ F) (h2 : Differentiable ℝ (deriv F))
    (h3 : Differentiable ℝ (d2 F)) (hC : ∀ x, |d3 F x| ≤ C) :
    |Ex (fun x => F (lin u x) * sg (x i)) - u i * Ex (fun x => deriv F (lin u x))| ≤ C / 3 * |u i| ^ 3 := by
  have hav : Ex (fun x => (deriv F (lin u x) + deriv F (lin u (fl i x))) / 2) = Ex (fun x => deriv F (lin u x)) := by
    rw [Ex_div, Ex_add, Ex_equiv (fl i) (fun x => deriv F (lin u x))]; ring
  rw [← edge_mean i (fun x => F (lin u x)), ← hav, ← Ex_mul_left, ← Ex_sub]
  refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans_eq (Ex_const _))
  have ht := trapezoid h1 h2 h3 hC (lin u (fl i x)) (lin u x)
  have e : lin u x - lin u (fl i x) = 2 * (u i * sg (x i)) := by rw [lin_fl]; ring
  rw [e, abs_mul, abs_mul, abs_sg, mul_one, abs_two] at ht
  have e2 : sg (x i) * (F (lin u x) - F (lin u (fl i x))) / 2 - u i * ((deriv F (lin u x) + deriv F (lin u (fl i x))) / 2) =
      sg (x i) / 2 * (F (lin u x) - F (lin u (fl i x)) - 2 * (u i * sg (x i)) / 2 * (deriv F (lin u (fl i x)) + deriv F (lin u x))) := by
    linear_combination ((u i) * (deriv F (lin u x) + deriv F (lin u (fl i x))) / 2) * sg_sq (x i)
  rw [e2, abs_mul, abs_div, abs_sg, abs_two]
  linarith

/-- Lemma 9.2. -/
theorem smooth_compare {q : ℝ → ℝ} {L M : ℝ} (h : SteinTest q L M) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    |Ex (fun x => q (lin u x)) - Eg q| ≤ 4 * M * B4 u := by
  have hM := h.hM
  let p := fun x => d2 q x + 2 * deriv (stein q) x
  have hp : Lip p (5 * M / 3) := by
    intro x y
    simp only [p]
    rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h.second_lip x y, h.sol_deriv_lip x y]
  have he : d2 (stein q) = stein p :=
    stein_unique (GInt.of_bound h.sol_diff''.continuous h.curvature) (hp.gint (by positivity)) h.third_eq
  have h3 (x : ℝ) : |d3 (stein q) x| ≤ 12 * M := by
    rw [d3, he]; linarith [stein_first hp (by positivity) x]
  have hi (i : Fin n) := edge_trapezoid u i h.sol_diff h.sol_diff' h.sol_diff'' h3
  have hL := h.hL
  set d := Ex (fun x => deriv (stein q) (lin u x))
  have hd : d = (∑ i, u i * Ex (fun x => stein q (lin u x) * sg (x i))) + (Ex (fun x => q (lin u x)) - Eg q) := by
    have hh (x : Cube n) : deriv (stein q) (lin u x) = stein q (lin u x) * lin u x + (q (lin u x) - Eg q) := by
      rw [(h.lip.stein_deriv hL _).deriv, mul_comm]
    simp only [d]
    rw [Ex_congr hh, Ex_add, Ex_sub, Ex_const, Ex_mul_lin]
    rfl
  have hs : Ex (fun x => q (lin u x)) - Eg q = -∑ i, u i * (Ex (fun x => stein q (lin u x) * sg (x i)) - u i * d) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← pow_two, ← Finset.sum_mul, hu]
    linarith
  rw [hs, abs_neg, B4, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)).trans_eq ?_
  rw [← (show Even 4 by decide).pow_abs (u i)]; ring

end
end Halfspace.Erasure.Scalar

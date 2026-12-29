import Erasure.Analytic.Smooth
import Erasure.Scalar.Poly

/-!
# The smoothed difference and the degree two (Propositions 4.3 and 4.4)

The pointwise bound (8.1) at `z = 3/4` is `poly_close` of `Erasure/Scalar/Poly.lean`.
-/
namespace Halfspace.Analytic
open Real Finset Halfspace.Noise Halfspace.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {F : Cube n → ℝ}

lemma root_rho : √(1 - (3 / 4 : ℝ) ^ 2) = rho := by
  rw [show 1 - (3 / 4 : ℝ) ^ 2 = rho ^ 2 by rw [rho_sq]; norm_num, sqrt_sq rho_pos.le]

lemma k0_high : k0 < 0.7979 := by
  have h := k0_sq
  have hp : 2 / π < 0.63664 := by
    rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d4]
  nlinarith [k0_pos]

lemma Q1_lip (x y : ℝ) : |Q1 x - Q1 y| ≤ k0 * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Q1)
    (fun s _ => (Q1_deriv s).hasDerivWithinAt) (C := k0) (fun s _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  · simpa only [norm_eq_abs] using h
  · rw [norm_eq_abs, abs_mul, abs_of_pos k0_pos, abs_of_pos (exp_pos _)]
    refine mul_le_of_le_one_right k0_pos.le (exp_le_one_iff.2 ?_)
    rw [neg_div]; exact neg_nonpos.2 (by positivity)

/-- The density of the cost. -/
def dens (F : Cube n → ℝ) (v : Fin n → ℝ) (y : Cube n) : ℝ :=
  (1 - F y * Real.sign (lin v y)) * min |lin v y| 1

lemma one_sub_nonneg (hF : ∀ y, |F y| ≤ 1) (y : Cube n) (x : ℝ) : 0 ≤ 1 - F y * Real.sign x := by
  have h := abs_le.1 (hF y)
  rcases Real.sign_apply_eq x with h1 | h1 | h1 <;> rw [h1] <;> linarith

lemma dens_nonneg (hF : ∀ y, |F y| ≤ 1) (y : Cube n) : 0 ≤ dens F v y :=
  mul_nonneg (one_sub_nonneg hF y _) (by positivity)

/-- The value against the two shifted signs. -/
lemma shift_up {f x t : ℝ} (hf : |f| ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    f ≤ Real.sign (x + t) + (1 - f * Real.sign x) * min |x| 1 / t := by
  have h := abs_le.1 hf
  rcases lt_or_ge (-t) x with hx | hx
  · rw [Real.sign_of_pos (by linarith)]
    have : 0 ≤ (1 - f * Real.sign x) * min |x| 1 / t := by
      have : 0 ≤ 1 - f * Real.sign x := by
        rcases Real.sign_apply_eq x with h1 | h1 | h1 <;> rw [h1] <;> linarith
      positivity
    linarith
  · have h0 : x < 0 := by linarith
    have h1 : t ≤ min |x| 1 := le_min (by rw [abs_of_neg h0]; linarith) ht1
    have h2 : 1 + f ≤ (1 - f * Real.sign x) * min |x| 1 / t := by
      rw [Real.sign_of_neg h0, le_div_iff₀ ht]
      nlinarith
    have h3 : -1 ≤ Real.sign (x + t) := (abs_le.1 (abs_sign_le _)).1
    linarith

lemma shift_down {f x t : ℝ} (hf : |f| ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.sign (x + -t) - (1 - f * Real.sign x) * min |x| 1 / t ≤ f := by
  have h := shift_up (f := -f) (x := -x) (by rwa [abs_neg]) ht ht1
  rw [Real.sign_neg, abs_neg, show -x + t = -(x + -t) by ring, Real.sign_neg, neg_mul_neg] at h
  linarith

lemma T_add (s : ℝ) (f g : Cube n → ℝ) (x : Cube n) : T s (fun y => f y + g y) x = T s f x + T s g x := by
  simp only [T, mul_add]; exact Ex_add _ _
lemma T_sub (s : ℝ) (f g : Cube n → ℝ) (x : Cube n) : T s (fun y => f y - g y) x = T s f x - T s g x := by
  simp only [T, mul_sub]; exact Ex_sub _ _
lemma T_div (s r : ℝ) (f : Cube n → ℝ) (x : Cube n) : T s (fun y => f y / r) x = T s f x / r := by
  simp only [T, ← mul_div_assoc]; exact Ex_div _ _

lemma s_le : |(3 / 4 : ℝ)| ≤ 1 := by rw [abs_of_pos] <;> norm_num

lemma T_le_one (hF : ∀ y, |F y| ≤ 1) (X : Cube n) : |T (3 / 4) F X| ≤ 1 :=
  (abs_T_le s_le F X).trans ((T_mono s_le hF X).trans_eq (T_const _ _ _))

/-- The noise operator on `F` against the error function of the direction. -/
lemma T_close (hF : ∀ y, |F y| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (X : Cube n) :
    |T (3 / 4) F X - Q1 (3 / 4 * lin v X / rho)| ≤
      6.6 / rho * √(B4 v) + 2 * √(k0 / rho * T (3 / 4) (dens F v) X) := by
  have hr := rho_pos
  have hd := T_nonneg s_le (dens_nonneg (v := v) hF) X
  refine opt (by positivity) ?_ hd ?_ fun t ht ht1 => ?_
  · rw [one_le_div hr]; linarith [rho_high, k0_low]
  · linarith [abs_sub (T (3 / 4) F X) (Q1 (3 / 4 * lin v X / rho)), T_le_one hF X, Q1_bound (3 / 4 * lin v X / rho)]
  · have h1 := T_mono s_le (fun y => shift_up (x := lin v y) (hF y) ht ht1) X
    have h2 := T_mono s_le (fun y => shift_down (x := lin v y) (hF y) ht ht1) X
    change _ ≤ T (3 / 4) (fun y => Real.sign (lin v y + t) + dens F v y / t) X at h1
    change T (3 / 4) (fun y => Real.sign (lin v y + -t) - dens F v y / t) X ≤ _ at h2
    rw [T_add, T_div] at h1
    rw [T_sub, T_div] at h2
    have h3 := abs_le.1 (shifted hv X t)
    have h4 := abs_le.1 (shifted hv X (-t))
    have hq (c : ℝ) (hc : |c| = t) : |Q1 ((3 / 4 * lin v X + c) / rho) - Q1 (3 / 4 * lin v X / rho)| ≤ k0 / rho * t := by
      refine (Q1_lip _ _).trans_eq ?_
      rw [show (3 / 4 * lin v X + c) / rho - 3 / 4 * lin v X / rho = c / rho by ring, abs_div, hc, abs_of_pos hr]
      ring
    have h5 := abs_le.1 (hq t (abs_of_pos ht))
    have h6 := abs_le.1 (hq (-t) (by rw [abs_neg, abs_of_pos ht]))
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- Proposition 4.3. -/
theorem smoothed : Smoothed 25 := by
  intro n F v hF hv
  have hr := rho_pos
  have hs := sqrt_nonneg (B4 v)
  have hL : 0 ≤ k0 / rho := div_nonneg k0_pos.le hr.le
  have hpt (X : Cube n) : |T (3 / 4) (fun y => F y - Erasure.H v y) X| ≤
      (6.6 / rho + k0 * (3 / 4) ^ 3 / (3 * rho ^ 3)) * √(B4 v) + 2 * √(k0 / rho) * √(T (3 / 4) (dens F v) X) := by
    have h1 := T_close hF hv X
    have h2 := poly_close v hv (3 / 4) (by norm_num) (by norm_num) X
    rw [root_rho, H_mul] at h2
    rw [sqrt_mul hL] at h1
    rw [T_sub]
    have := abs_sub_le (T (3 / 4) F X) (Q1 (3 / 4 * lin v X / rho)) (T (3 / 4) (Erasure.H v) X)
    rw [abs_sub_comm (Q1 _)] at this
    linarith
  have h := nrm_le (by have := k0_pos; positivity) (by positivity)
    (fun X => T_nonneg s_le (dens_nonneg (v := v) hF) X) (Ex_T (dens F v) (3 / 4)).le hpt
  rw [div_le_iff₀ (by norm_num)]
  refine h.trans ?_
  have c1 : 6.6 / rho + k0 * (3 / 4) ^ 3 / (3 * rho ^ 3) ≤ 25 * (3 / 4) ^ 3 := by
    have e1 : 6.6 / rho ≤ 6.6 / 0.6614 := by gcongr; exact rho_low.le
    have e2 : k0 * (3 / 4) ^ 3 / (3 * rho ^ 3) ≤ 0.7979 * (3 / 4) ^ 3 / (3 * 0.6614 ^ 3) := by
      gcongr
      · exact k0_high.le
      · exact rho_low.le
    refine (add_le_add e1 e2).trans ?_
    norm_num
  have c2 : 2 * √(k0 / rho) ≤ 6 * (3 / 4) ^ 3 := by
    have : √(k0 / rho) ≤ 1.1 := by
      rw [sqrt_le_left (by norm_num), div_le_iff₀ hr]; linarith [k0_high, rho_low]
    refine (mul_le_mul_of_nonneg_left this two_pos.le).trans ?_
    norm_num
  have h3 := mul_le_mul_of_nonneg_right c1 hs
  have h4 := mul_le_mul_of_nonneg_right c2 (sqrt_nonneg (Ex (dens F v)))
  have : cost F v = Ex (dens F v) := rfl
  rw [this]; linarith

/-! ## Degree two -/

/-- The even part. -/
def even (F : Cube n → ℝ) (y : Cube n) : ℝ := (F y + F (opp y)) / 2

lemma lin_opp (v : Fin n → ℝ) (y : Cube n) : lin v (opp y) = -lin v y := by
  simp only [lin, opp, sg_not, mul_neg, sum_neg_distrib]

lemma coeff_even (F : Cube n → ℝ) {A : Finset (Fin n)} (hA : Even A.card) : coeff (even F) A = coeff F A := by
  have h := Ex_equiv oppE fun x => F x * walsh A x
  have e (x : Cube n) : F (oppE x) * walsh A (oppE x) = F (opp x) * walsh A x := by
    change F (opp x) * walsh A (opp x) = _
    rw [walsh_opp, hA.neg_one_pow, one_mul]
  simp only [e] at h
  have e2 (x : Cube n) : even F x * walsh A x = (F x * walsh A x + F (opp x) * walsh A x) / 2 := by
    unfold even; ring
  rw [coeff, Ex_congr e2, Ex_div, Ex_add (F := fun x => F x * walsh A x), h, coeff]; ring

/-- The cost of the even part is at most the cost of the function. -/
lemma even_cost (hF : ∀ y, |F y| ≤ 1) : Ex (fun y => |even F y| * min |lin v y| 1) ≤ cost F v := by
  have h := Ex_equiv oppE (dens F v)
  have e : cost F v = Ex fun y => (dens F v y + dens F v (oppE y)) / 2 := by
    rw [Ex_div, Ex_add, h]; change Ex (dens F v) = _; ring
  rw [e]
  refine Ex_mono fun y => ?_
  change _ ≤ (dens F v y + dens F v (opp y)) / 2
  unfold dens even
  rw [lin_opp, Real.sign_neg, abs_neg]
  have h1 := abs_le.1 (hF y)
  have h2 := abs_le.1 (hF (opp y))
  have hm : 0 ≤ min |lin v y| 1 := by positivity
  have h3 : |(F y + F (opp y)) / 2| ≤ 1 - (F y - F (opp y)) / 2 * Real.sign (lin v y) := by
    rw [abs_le]
    rcases Real.sign_apply_eq (lin v y) with h | h | h <;> rw [h] <;> constructor <;> linarith
  have := mul_le_mul_of_nonneg_right h3 hm
  linarith

lemma T_even (hF : ∀ y, |F y| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (X : Cube n) :
    |T (3 / 4) (even F) X| ≤ 1.8899 * √(B4 v) +
      2 * √(1 / rho * T (3 / 4) (fun y => |even F y| * min |lin v y| 1) X) := by
  have hr := rho_pos
  have he (y : Cube n) : |even F y| ≤ 1 := by
    have h1 := abs_le.1 (hF y)
    have h2 := abs_le.1 (hF (opp y))
    unfold even; rw [abs_le]; constructor <;> linarith
  refine opt (by positivity) ?_ (T_nonneg s_le (fun y => by positivity) X) ?_ fun t ht ht1 => ?_
  · rw [one_le_div hr]; linarith [rho_high]
  · linarith [T_le_one he X]
  · refine (abs_T_le s_le _ X).trans ?_
    have h1 := T_mono s_le (f := fun y => |even F y|)
      (g := fun y => (if |lin v y| ≤ t then 1 else 0) + |even F y| * min |lin v y| 1 / t) (fun y => by
        split_ifs with h
        · have : 0 ≤ |even F y| * min |lin v y| 1 / t := by positivity
          linarith [he y]
        · rw [zero_add, le_div_iff₀ ht]
          exact mul_le_mul_of_nonneg_left (le_min (not_le.1 h).le ht1) (abs_nonneg _)) X
    rw [T_add, T_div] at h1
    have h2 := small hv X ht.le
    linarith [show 1 / rho * t = t / rho by ring]

/-- Proposition 4.4. -/
theorem level_two : LevelTwo (17 / 5) (22 / 5) := by
  intro n F v hF hv
  have hr := rho_pos
  have hs := sqrt_nonneg (B4 v)
  have hpt (X : Cube n) : |T (3 / 4) (even F) X| ≤ 1.8899 * √(B4 v) +
      2 * √(1 / rho) * √(T (3 / 4) (fun y => |even F y| * min |lin v y| 1) X) := by
    have h := T_even hF hv X
    rwa [sqrt_mul (by positivity), ← mul_assoc] at h
  have h := nrm_le (by positivity) (by positivity) (fun X => T_nonneg s_le (fun y => by positivity) X)
    ((Ex_T _ (3 / 4)).le.trans (even_cost hF)) hpt
  have h2 : (9 / 16 * two (coeff F)) ≤ nrm (T (3 / 4) (even F)) := by
    refine abs_le_of_sq_le_sq' ?_ (show 0 ≤ nrm _ from sqrt_nonneg _) |>.2
    rw [nrm_sq, mul_pow, two, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_sum]
    refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sq_nonneg _)
    have hA := (mem_filter.1 hA).2
    rw [coeff_T, coeff_even F (by rw [hA]; decide), hA]
    apply le_of_eq; ring
  have c2 : √(1 / rho) ≤ 1.2297 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ hr]; linarith [rho_low]
  have h4 := mul_le_mul_of_nonneg_right c2 (sqrt_nonneg (cost F v))
  linarith [sqrt_nonneg (cost F v)]

end
end Halfspace.Analytic

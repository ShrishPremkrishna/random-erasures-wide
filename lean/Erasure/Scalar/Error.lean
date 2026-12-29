import Erasure.Interfaces
import Erasure.Scalar.Smooth

/-!
# The scalar product with the smoothed sign (Lemma 9.3)
-/
namespace Halfspace.Erasure.Scalar
open Real Noise
noncomputable section
variable {n : ℕ}

lemma k0_lt : k0 < 798 / 1000 := by
  have h := k0_sq
  have h2 : 2 / π < (798 / 1000) ^ 2 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d4]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h]; exact h2)

lemma Q1_mono : Monotone Q1 := Q1_strictMono.monotone

lemma Q1_low {s : ℝ} (hs : 0 ≤ s) : k0 * (s - s ^ 3 / 6) ≤ Q1 s := by
  have h := le_of_deriv_nonneg (f := fun s => Q1 s - k0 * (s - s ^ 3 / 6)) (f' := fun s => k0 * exp (-s ^ 2 / 2) - k0 * (1 - s ^ 2 / 2)) (b := s)
    (fun s => by
      refine ((Q1_deriv s).sub (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).const_mul k0)).congr_deriv ?_
      push_cast; ring)
    (by simp [Q1_zero]) (fun y _ _ => by
      have := add_one_le_exp (-y ^ 2 / 2)
      nlinarith [k0_pos]) s hs le_rfl
  linarith

/-- The numbers for `0 < z ≤ 1/2`: `s = √(1 - z ^ 2)` and `b = z / s`. -/
structure Num (z s b : ℝ) : Prop where
  s_ge : 866 / 1000 ≤ s
  s_le : s ≤ 1 - z ^ 2 / 2
  z_eq : z = b * s
  b_pos : 0 < b
  b_sub : b - z ≤ 62 / 100 * z ^ 3
  b_ge : z ≤ b
  b_cube : b ^ 3 ≤ 154 / 100 * z ^ 3

lemma num {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 1 / 2) : Num z (√(1 - z ^ 2)) (z / √(1 - z ^ 2)) := by
  have ha : 3 / 4 ≤ 1 - z ^ 2 := by nlinarith
  set s := √(1 - z ^ 2)
  have hsq : s ^ 2 = 1 - z ^ 2 := sq_sqrt (by linarith)
  have h1 : 866 / 1000 ≤ s := le_sqrt_of_sq_le (by norm_num; linarith)
  have h0 : 0 < s := by linarith
  have h2 : s ≤ 1 - z ^ 2 / 2 := (sqrt_le_left (by linarith)).2 (by nlinarith [sq_nonneg (z ^ 2)])
  have hz3 : 0 < z ^ 3 := by positivity
  refine ⟨h1, h2, by field_simp, by positivity, ?_, ?_, ?_⟩
  · have e : z / s - z = z ^ 3 / (s * (1 + s)) := by
      field_simp
      linear_combination (-1 : ℝ) * hsq
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 (show 1866 / 1000 ≤ 1 + s by linarith) (by norm_num) h0.le]
  · rw [le_div_iff₀ h0]; nlinarith
  · rw [div_pow, div_le_iff₀ (by positivity)]
    have h3 : (866 / 1000 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    nlinarith

lemma cap {z s b : ℝ} (h : Num z s b) {y : ℝ} (hy : 0 ≤ y) : k0 * z * min y 1 ≤ Q1 (b * y) := by
  have hk := k0_pos
  have hb := h.b_pos
  have main (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) : k0 * z * y ≤ Q1 (b * y) := by
    refine le_trans ?_ (Q1_low (by positivity))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 : b ^ 2 * (866 / 1000) ^ 2 ≤ z ^ 2 := by
      rw [h.z_eq, mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.s_ge 2) (by positivity)
    have h2 : (b * y) ^ 2 ≤ b ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy hy1)
    have h3 : s ≤ 1 - (b * y) ^ 2 / 6 := by nlinarith [h.s_le, sq_nonneg z]
    calc z * y = b * y * s := by rw [h.z_eq]; ring
      _ ≤ b * y * (1 - (b * y) ^ 2 / 6) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  rcases le_total y 1 with h1 | h1
  · rw [min_eq_left h1]; exact main y hy h1
  · rw [min_eq_right h1]
    refine (main 1 zero_le_one le_rfl).trans (Q1_mono ?_)
    exact mul_le_mul_of_nonneg_left h1 hb.le

lemma Q1_sign (b y : ℝ) : Q1 (b * y) = Real.sign y * Q1 (b * |y|) := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg, Q1_odd]; ring
  · simp [h, Q1_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma qf_abs (b y : ℝ) : qf b y = Q1 (b * |y|) - k0 * b * |y| := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [qf, Real.sign_of_neg h, abs_of_neg h, mul_neg, Q1_odd]; ring
  · simp [qf, h, Q1_zero]
  · rw [qf, Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma Eg_qf {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : Eg (qf (z / √(1 - z ^ 2))) = G z - k0 * (z / √(1 - z ^ 2)) * k0 := by
  set b := z / √(1 - z ^ 2) with hb
  have h1 : Eg (fun x => Q1 (b * |x|)) = G z := by
    have h := sign_arcsin z hz.le hz1
    have e : (fun x => Q1 (b * |x|)) = fun x => Real.sign (x - 0) * Noise.H z 0 x := by
      funext x
      rw [sub_zero, Noise.H, sub_zero, show z * x / √(1 - z ^ 2) = b * x by rw [hb]; ring, Q1_sign b x, ← mul_assoc]
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Q1_zero]
      · rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> ring
    rw [e]; exact h
  have i1 : GInt fun x => Q1 (b * |x|) := GInt.of_bound (B := 1) (by fun_prop) fun x => Q1_bound _
  have i2 : GInt fun x => k0 * b * |x| := by
    simp only [GInt, mul_assoc]; exact (phi_abs_int.const_mul b).const_mul k0
  rw [← h1, show qf b = fun x => Q1 (b * |x|) - k0 * b * |x| from funext (qf_abs b)]
  unfold GInt at i1 i2
  simp only [Eg, sub_mul]
  rw [MeasureTheory.integral_sub i1 i2]
  congr 1
  simp only [mul_assoc]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, show (∫ x : ℝ, |x| * phi x) = k0 from Eg_abs]

/-- Lemma 9.3. -/
theorem scalar_smooth (habs : AbsMean 1) (F : Cube n → ℝ) (v : Fin n → ℝ) (z : ℝ) (hF : ∀ x, |F x| ≤ 1) (hv : ∑ i, v i ^ 2 = 1)
    (hz : 0 < z) (hz2 : z ≤ 1 / 2) :
    (Ex fun x => F x * Q1 (z * lin v x / √(1 - z ^ 2))) ≤
      G z + k0 * z * ((Ex fun x => |lin v x|) - k0) - k0 * z * cost F v + 11 / 2 * z ^ 3 * B4 v := by
  have hn := num hz hz2
  have he := Eg_qf hz (by linarith)
  set s := √(1 - z ^ 2)
  set b := z / s with hb
  have hk := k0_pos
  have hB : 0 ≤ B4 v := Finset.sum_nonneg fun i _ => by positivity
  have h1 (x : Cube n) : F x * Q1 (z * lin v x / s) ≤
      (qf b (lin v x) + k0 * b * |lin v x|) - k0 * z * ((1 - F x * Real.sign (lin v x)) * min |lin v x| 1) := by
    rw [show z * lin v x / s = b * lin v x by rw [hb]; ring, Q1_sign, qf_abs, sub_add_cancel]
    have h2 := cap hn (abs_nonneg (lin v x))
    have h3 : F x * Real.sign (lin v x) ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [mul_comm]; exact (sgn_mul_le _ _).trans (hF x)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h3)]
  refine (Ex_mono h1).trans ?_
  rw [Ex_sub, Ex_add, Ex_mul_left, Ex_mul_left]
  have h4 := (abs_le.1 (smooth_compare (qf_test hn.b_pos.le) v hv)).2
  rw [he] at h4
  have h5 := habs n v hv
  rw [one_mul] at h5
  change _ - k0 * z * cost F v ≤ _
  set m := Ex fun x => |lin v x|
  have hz3 : 0 < z ^ 3 := by positivity
  have h6 : (b - z) * (m - k0) ≤ 62 / 100 * z ^ 3 * B4 v :=
    (mul_le_mul_of_nonneg_left (le_of_abs_le h5) (sub_nonneg.2 hn.b_ge)).trans (mul_le_mul_of_nonneg_right hn.b_sub hB)
  have h7 : 4 * (k0 * b ^ 3) * B4 v ≤ 4 * (k0 * (154 / 100 * z ^ 3)) * B4 v := by have := hn.b_cube; gcongr
  have h8 : k0 * (z ^ 3 * B4 v) ≤ 798 / 1000 * (z ^ 3 * B4 v) := mul_le_mul_of_nonneg_right k0_lt.le (by positivity)
  have h9 := mul_le_mul_of_nonneg_left h6 hk.le
  have h10 : 0 ≤ z ^ 3 * B4 v := by positivity
  nlinarith

end
end Halfspace.Erasure.Scalar

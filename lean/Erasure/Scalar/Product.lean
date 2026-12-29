import Erasure.Scalar.Error
import Erasure.Scalar.Poly

/-!
# The scalar product (Proposition 4.2)

`scalarProduct` : the interface `ScalarProduct 10 1`, and so `ScalarProduct 15 3` of the paper, from the absolute mean `AbsMean 1` and the bound for
small balls. `signed_error` is Lemma 9.4: a change of the factor `j` that is odd in the coordinate `j` counts only near zero.
-/
namespace Halfspace.Erasure.Scalar
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ}

/-- The probability of a small ball. -/
def SmallBall (c : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (t : ℝ), ∑ i, v i ^ 2 = 1 → 0 ≤ t → (Ex fun x => if |lin v x| ≤ t then (1 : ℝ) else 0) ≤ t + c * √(B4 v)

lemma fourth {a : ℝ} (ha : 0 < a) : 2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-(a / 2) * t ^ 2) = 3 * k0 / √a ^ 5 := by
  have h := gm4 ha
  have hs := sqrt_pos.2 ha
  have e : √a ^ 5 = √a * a ^ 2 := by
    calc _ = √a * (√a ^ 2) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt ha.le]
  rw [← k0_half, e, eq_div_iff (by positivity)]
  rw [eq_div_iff (by positivity)] at h
  linear_combination (2 / π) * h

lemma sum_tw (z : ℝ) (hz : 0 < z) (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (p : Fin n → ℝ) :
    ∑ j, (tw z v t j ^ 4 / 8 + |tw z v t j| ^ 3 / 3 * p j) = t ^ 4 * z ^ 4 / 8 * B4 v + t ^ 3 * z ^ 3 / 3 * ∑ j, |v j| ^ 3 * p j := by
  rw [B4, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [tw, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hz]; ring

lemma ball_sum (hs : SmallBall 2) (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ j, |v j| ^ 3 * Ex (small v (2 * |v j|)) ≤ 4 * B4 v := by
  have hB : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  calc _ ≤ ∑ j, |v j| ^ 3 * (2 * |v j| + 2 * √(B4 v)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs n v _ hv (by positivity)) (by positivity)
    _ = 2 * B4 v + 2 * √(B4 v) * ∑ j, |v j| ^ 3 := by
        rw [B4, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← (show Even 4 by decide).pow_abs (v j)]; ring
    _ ≤ 2 * B4 v + 2 * √(B4 v) * √(B4 v) := by gcongr; exact cube_sum v hv
    _ = _ := by rw [mul_assoc, mul_self_sqrt hB]; ring

lemma signed_at (hs : SmallBall 2) (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    |Ex fun x => Real.sign (lin v x) * Ri z v x t| ≤
      z ^ 3 * B4 v * (131 / 96 * (t ^ 2 * exp (-((1 - z ^ 2) / 2) * t ^ 2)) + 1 / 32 * (t ^ 4 * exp (-((1 - z ^ 2) / 2) * t ^ 2))) := by
  have h := Dw_signed v (tw z v t)
  rw [sum_tw z hz v ht, tw_sq z hv] at h
  have hB : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  have hb := ball_sum hs v hv
  have e (x : Cube n) : Real.sign (lin v x) * Ri z v x t = Real.sign (lin v x) * (Dw (tw z v t) x).im * (exp (-t ^ 2 / 2) / t) := by rw [Ri]; ring
  rw [Ex_congr e, Ex_mul_right, abs_mul, abs_of_pos (by positivity : 0 < exp (-t ^ 2 / 2) / t), ← Ri_exp]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  set q := exp (z ^ 2 / 2 * t ^ 2)
  set r := exp (-t ^ 2 / 2)
  have hq : 0 < q := exp_pos _
  have hr : 0 < r := exp_pos _
  have h1 : t ^ 4 * z ^ 4 / 8 * B4 v + t ^ 3 * z ^ 3 / 3 * ∑ j, |v j| ^ 3 * Ex (small v (2 * |v j|)) ≤
      t * (z ^ 3 * B4 v * (131 / 96 * t ^ 2 + 1 / 32 * t ^ 4)) := by
    have h2 : t ^ 3 * z ^ 3 / 3 * ∑ j, |v j| ^ 3 * Ex (small v (2 * |v j|)) ≤ t ^ 3 * z ^ 3 / 3 * (4 * B4 v) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h3 : z * (t ^ 3 / 8) ≤ 1 / 32 * t ^ 2 + 1 / 32 * t ^ 4 := by
      have : z * (t ^ 3 / 8) ≤ 1 / 2 * (t ^ 3 / 8) := mul_le_mul_of_nonneg_right hz2 (by positivity)
      nlinarith [sq_nonneg (t * (t - 1))]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t * z ^ 3 * B4 v by positivity)
    nlinarith
  calc _ ≤ t * (z ^ 3 * B4 v * (131 / 96 * t ^ 2 + 1 / 32 * t ^ 4)) * q * (r / t) := by gcongr
    _ = _ := by field_simp

/-- Lemma 9.4: the error against the sign. -/
theorem signed_error (hs : SmallBall 2) (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 1 / 2) :
    (Ex fun x => Real.sign (lin v x) * Rz z v x) ≤ 2 * z ^ 3 * B4 v := by
  have ha : 0 < 1 - z ^ 2 := by nlinarith
  have hB : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  have hR (x : Cube n) := R_eq hz (by linarith) hv x
  have i1 (x : Cube n) : IntegrableOn (fun t => Real.sign (lin v x) * Ri z v x t) (Set.Ioi 0) := (hR x).1.const_mul _
  have i2 := gm_int ha 2
  have i4 := gm_int ha 4
  have e : (Ex fun x => Real.sign (lin v x) * Rz z v x) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), Ex fun x => Real.sign (lin v x) * Ri z v x t := by
    have e1 (x : Cube n) : Real.sign (lin v x) * Rz z v x = 2 / π * ∫ t in Set.Ioi (0 : ℝ), Real.sign (lin v x) * Ri z v x t := by
      rw [(hR x).2, integral_const_mul]; ring
    rw [Ex_congr e1, Ex_mul_left]
    simp only [Ex]
    rw [integral_div, integral_finsetSum _ fun x _ => i1 x]
  have hE : IntegrableOn (fun t => Ex fun x => Real.sign (lin v x) * Ri z v x t) (Set.Ioi 0) := by
    simp only [Ex]; exact (integrable_finsetSum _ fun x _ => i1 x).div_const _
  have h1 := setIntegral_mono_on hE (((i2.const_mul (131 / 96)).add (i4.const_mul (1 / 32))).const_mul (z ^ 3 * B4 v)) measurableSet_Ioi
    fun t (ht : 0 < t) => (le_abs_self _).trans (signed_at hs v hv hz hz2 ht)
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul] at h1
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h2 := second ha
  have h4 := fourth ha
  have hn := num hz hz2
  set s := √(1 - z ^ 2)
  have hk := k0_pos
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) hn.s_ge
  have h5 : k0 / s ^ 3 ≤ 123 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) hn.s_ge 3
    linarith [k0_lt]
  have h6 : 3 * k0 / s ^ 5 ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) hn.s_ge 5
    linarith [k0_lt]
  rw [← h2] at h5
  rw [← h4] at h6
  have h7 : 0 ≤ z ^ 3 * B4 v := by positivity
  generalize (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-((1 - z ^ 2) / 2) * t ^ 2)) = J2 at *
  generalize (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-((1 - z ^ 2) / 2) * t ^ 2)) = J4 at *
  calc _ = z ^ 3 * B4 v * (131 / 96 * (2 / π * J2) + 1 / 32 * (2 / π * J4)) := by ring
    _ ≤ z ^ 3 * B4 v * 2 := mul_le_mul_of_nonneg_left (by linarith) h7
    _ = _ := by ring

lemma B4_unit {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v ∧ B4 v ≤ 1 := by
  have hi (i : Fin n) : v i ^ 2 ≤ 1 := hv ▸ single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  constructor
  · obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero (hv.trans_ne one_ne_zero)
    have h0 : v i ≠ 0 := fun h => hne (by rw [h]; ring)
    exact sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ i, by positivity⟩
  · rw [← hv]
    exact sum_le_sum fun i _ => by nlinarith [hi i, sq_nonneg (v i)]

lemma sgn_le_one {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (v : Fin n → ℝ) (x : Cube n) : F x * Real.sign (lin v x) ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [mul_comm]; exact (sgn_mul_le _ _).trans (hF x)

lemma cost_nonneg {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (v : Fin n → ℝ) : 0 ≤ cost F v :=
  Ex_nonneg fun x => mul_nonneg (sub_nonneg.2 (sgn_le_one hF v x)) (le_min (abs_nonneg _) zero_le_one)

/-- (9.2): the distance of `F` from the sign in the mean. -/
lemma sign_dist (hs : SmallBall 2) (F : Cube n → ℝ) (v : Fin n → ℝ) (hF : ∀ x, |F x| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) :
    √(B4 v) * (Ex fun x => |F x - Real.sign (lin v x)|) ≤ 6 * B4 v + cost F v := by
  obtain ⟨hB, hB1⟩ := B4_unit hv
  have hr := sqrt_pos.2 hB
  have hr1 : √(B4 v) ≤ 1 := sqrt_le_one.2 hB1
  have hb := hs n v (√(B4 v)) hv hr.le
  have h2 := mul_self_sqrt hB.le
  set r := √(B4 v)
  have h (x : Cube n) : r * |F x - Real.sign (lin v x)| ≤ 2 * r * (if |lin v x| ≤ r then (1 : ℝ) else 0) +
      (1 - F x * Real.sign (lin v x)) * min |lin v x| 1 := by
    have hf := abs_le.1 (hF x)
    have hq := abs_le.1 (abs_sign_le (lin v x))
    have h3 := sgn_le_one hF v x
    have hm : 0 ≤ min |lin v x| 1 := le_min (abs_nonneg _) zero_le_one
    split_ifs with hc
    · have h4 : |F x - Real.sign (lin v x)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h3) hm]
    · have h5 : r ≤ min |lin v x| 1 := le_min (not_le.1 hc).le hr1
      have h0 : lin v x ≠ 0 := fun h => hc (by rw [h, abs_zero]; exact hr.le)
      have h6 : |F x - Real.sign (lin v x)| = 1 - F x * Real.sign (lin v x) := by
        rcases Real.sign_apply_eq_of_ne_zero _ h0 with h | h <;> rw [h]
        · rw [abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith)]; ring
      rw [h6, mul_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h3)
  rw [← Ex_mul_left]
  refine (Ex_mono h).trans ?_
  rw [Ex_add, Ex_mul_left]
  change _ + cost F v ≤ _
  nlinarith

/-- Proposition 4.2 with the constants 10 and 1. -/
theorem scalarProduct (habs : AbsMean 1) (hs : SmallBall 2) : ScalarProduct 10 1 := by
  intro n F v z hF hv hz hz2
  have hn := num hz hz2
  have h1 := scalar_smooth habs F v z hF hv hz hz2
  have h2 := signed_error hs v hv hz hz2
  have h3 := sign_dist hs F v hF hv
  have hB := (B4_unit hv).1
  have hk := k0_pos
  have hz3 : 0 < z ^ 3 := by positivity
  have hR (x : Cube n) : |Rz z v x| ≤ 41 / 100 * z ^ 3 * √(B4 v) := by
    refine (Rz_le hz (by linarith) hv x).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    have h4 := pow_le_pow_left₀ (by norm_num) hn.s_ge 3
    have s0 : 0 < √(1 - z ^ 2) := lt_of_lt_of_le (by norm_num) hn.s_ge
    rw [div_le_iff₀ (by positivity)]
    nlinarith [k0_lt]
  have h5 : (Ex fun x => (F x - Real.sign (lin v x)) * Rz z v x) ≤ 41 / 100 * z ^ 3 * (6 * B4 v + cost F v) := by
    calc _ ≤ Ex fun x => 41 / 100 * z ^ 3 * √(B4 v) * |F x - Real.sign (lin v x)| := Ex_mono fun x => by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hR x) (abs_nonneg _)
      _ = 41 / 100 * z ^ 3 * (√(B4 v) * Ex fun x => |F x - Real.sign (lin v x)|) := by rw [Ex_mul_left]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e (x : Cube n) : F x * H (fun i => z * v i) x =
      F x * Q1 (z * lin v x / √(1 - z ^ 2)) + (Real.sign (lin v x) * Rz z v x + (F x - Real.sign (lin v x)) * Rz z v x) := by rw [Rz]; ring
  rw [Ex_congr e, Ex_add, Ex_add]
  have hc := cost_nonneg hF v
  nlinarith [mul_nonneg hz3.le hB.le, mul_nonneg hz3.le hc]

/-- The constants of the paper. -/
theorem scalarProduct_paper (habs : AbsMean 1) (hs : SmallBall 2) : ScalarProduct 15 3 := by
  intro n F v z hF hv hz hz2
  refine (scalarProduct habs hs n F v z hF hv hz hz2).trans ?_
  have hB := (B4_unit hv).1
  have hc := cost_nonneg hF v
  gcongr <;> norm_num

end
end Halfspace.Erasure.Scalar

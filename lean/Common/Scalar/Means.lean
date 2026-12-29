import Common.Row200
import Erasure.Scalar.Sparse
import Erasure.Scalar.Smooth
import Erasure.Moments

/-! # The steps `MeanQ` and `Linear` -/
namespace Halfspace.Erasure.OP
open Real Finset Noise Scalar MeasureTheory
noncomputable section
variable {n : ℕ}

/-! ## The absolute mean on the masks, for `p ≤ 1/200` -/

/-- One factor. -/
lemma sparse_factor200 {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 200) (y : ℝ) :
    exp (-(p * y ^ 2 / 2) + (p * (y ^ 4 / 24 - y ^ 6 / 720) - p ^ 2 * y ^ 4 / 4)) ≤ 1 - p * (1 - cos y) := by
  have h1 := cos_lower6 y
  have h2 := one_sub_sq_div_two_le_cos (x := y)
  have h3 := cos_le_one y
  have h4 := neg_one_le_cos y
  have h0 : 0 ≤ p * (1 - cos y) := mul_nonneg hp.le (by linarith)
  refine le_trans (exp_le_exp.2 ?_) (log_low h0 (by nlinarith))
  have h5 : (p * (1 - cos y)) ^ 2 ≤ (p * (y ^ 2 / 2)) ^ 2 := by gcongr; linarith
  nlinarith

lemma Pi_low200 (v : Fin n → ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (hm : ∀ i, v i ^ 2 ≤ 5 / 2 * p) (t : ℝ) :
    exp (-t ^ 2 / 2) * (1 + B4 v / p * ((1 / 24 - p / 4) * t ^ 4 - t ^ 6 / 288)) ≤ Pi v p t := by
  have hd : √p ^ 2 = p := sq_sqrt hp.le
  have h1 (i : Fin n) : -t ^ 2 / 2 * v i ^ 2 + v i ^ 4 / p * ((1 / 24 - p / 4) * t ^ 4 - t ^ 6 / 288) ≤
      -(p * (t * (v i / √p)) ^ 2 / 2) + (p * ((t * (v i / √p)) ^ 4 / 24 - (t * (v i / √p)) ^ 6 / 720) - p ^ 2 * (t * (v i / √p)) ^ 4 / 4) := by
    have e2 : (t * (v i / √p)) ^ 2 = t ^ 2 * v i ^ 2 / p := by rw [mul_pow, div_pow, hd]; ring
    have e4 : (t * (v i / √p)) ^ 4 = t ^ 4 * v i ^ 4 / p ^ 2 := by
      rw [show (t * (v i / √p)) ^ 4 = ((t * (v i / √p)) ^ 2) ^ 2 by ring, e2]; ring
    have e6 : (t * (v i / √p)) ^ 6 = t ^ 6 * v i ^ 4 * v i ^ 2 / p ^ 3 := by
      rw [show (t * (v i / √p)) ^ 6 = ((t * (v i / √p)) ^ 2) ^ 3 by ring, e2]; ring
    rw [e2, e4, e6]
    have h3 : t ^ 6 * v i ^ 4 * v i ^ 2 / p ^ 3 ≤ t ^ 6 * v i ^ 4 * (5 / 2 * p) / p ^ 3 := by gcongr; exact hm i
    have e : -t ^ 2 / 2 * v i ^ 2 + v i ^ 4 / p * ((1 / 24 - p / 4) * t ^ 4 - t ^ 6 / 288) =
        -(p * (t ^ 2 * v i ^ 2 / p) / 2) + (p * (t ^ 4 * v i ^ 4 / p ^ 2 / 24 - t ^ 6 * v i ^ 4 * (5 / 2 * p) / p ^ 3 / 720) - p ^ 2 * (t ^ 4 * v i ^ 4 / p ^ 2) / 4) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 hp.le
    linarith
  have h2 : exp (∑ i, (-t ^ 2 / 2 * v i ^ 2 + v i ^ 4 / p * ((1 / 24 - p / 4) * t ^ 4 - t ^ 6 / 288))) ≤ Pi v p t := by
    rw [exp_sum, Pi]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => (exp_le_exp.2 (h1 i)).trans (sparse_factor200 hp hp2 _)
  refine le_trans ?_ h2
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div, hv, mul_one, exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [add_comm]; exact add_one_le_exp _

/-- The mean on the masks for `p ≤ 1/200`. -/
theorem sparse200 (v : Fin n → ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (hm : ∀ i, v i ^ 2 ≤ 5 / 2 * p) :
    EI p (fun I => Ex fun x => |lin (restr v I) x|) / √p ≤ k0 * (1 - 3 / 100 * (B4 v / p)) := by
  obtain ⟨i1, h1⟩ := mask_moment v p
  have hB : 0 < B4 v := by
    obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero (hv.trans_ne one_ne_zero)
    have h0 : v i ≠ 0 := fun h => hne (by rw [h]; ring)
    exact sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ i, by positivity⟩
  have hb : 0 < B4 v / p := by positivity
  set b := B4 v / p with hbd
  have j2 := pow_gauss_integrable 2
  have j4 := pow_gauss_integrable 4
  have h2 : ∫ t in Set.Ioi (0 : ℝ), b * ((1 / 24 - p / 4) * (t ^ 2 * exp (-t ^ 2 / 2)) - 1 / 288 * (t ^ 4 * exp (-t ^ 2 / 2))) ≤
      ∫ t in Set.Ioi (0 : ℝ), ((1 - exp (-t ^ 2 / 2)) / t ^ 2 - (1 - Pi v p t) / t ^ 2) := by
    refine setIntegral_mono_on (((j2.const_mul _).sub (j4.const_mul _)).const_mul b) (one_sub_gauss_integrable.sub i1) measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h := Pi_low200 v hp hp2 hv hm t
    rw [← sub_div, le_div_iff₀ (by positivity)]
    rw [← hbd] at h
    nlinarith
  rw [integral_sub one_sub_gauss_integrable i1, integral_const_mul, integral_sub (j2.const_mul _) (j4.const_mul _), integral_const_mul, integral_const_mul] at h2
  have e2 : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2) = √(π / 2) := sq_gauss_int
  have e4 : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-t ^ 2 / 2) = 3 * √(π / 2) := by
    have h := gm4 one_pos
    simp only [sqrt_one, one_mul, one_pow, div_one] at h
    rw [← h]; congr 1; funext t; congr 2; ring
  rw [e2, e4] at h2
  have hk := k0_pos
  have h3 : 2 / π * √(π / 2) = k0 := by
    have h := k0_eq_int
    rw [one_sub_gauss_int] at h; exact h.symm
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / π by positivity)
  rw [mul_sub (2 / π) (∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2), ← k0_eq_int] at h4
  have h5 : k0 * (b * ((1 / 24 - p / 4) * k0 - 1 / 288 * (3 * k0))) ≤ k0 * (k0 - 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - Pi v p t) / t ^ 2) := by
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h4) hk.le
    rw [← h3]; ring
  have h6 := le_of_mul_le_mul_left h5 hk
  have h7 : k0 * (3 / 100 * b) ≤ b * ((1 / 24 - p / 4) * k0 - 1 / 288 * (3 * k0)) := by
    have : 0 ≤ k0 * b * (1 / 200 - p) := mul_nonneg (by positivity) (by linarith)
    linarith
  linarith

lemma EQ_abs {p : ℝ} (v : Fin n → ℝ) : (EQ p fun I x => |zq p v I x|) = EI p (fun I => Ex fun x => |lin (restr v I) x|) / √p := by
  rw [EQ, ← EI_div]; refine EI_congr fun I => ?_
  rw [← Ex_div]; exact Ex_congr fun x => by rw [zq, abs_div, abs_of_nonneg (sqrt_nonneg _)]

theorem meanQ : MeanQ row := by
  intro n v p hp hp1 hv
  rw [EQ_abs]; exact sparse200 v hp hp1 hv.unit hv.small

/-! ## The linear residual -/

/-- The fourth moment. -/
theorem Ex_four (v : Fin n → ℝ) : (Ex fun x => lin v x ^ 4) ≤ 3 * (∑ i, v i ^ 2) ^ 2 := by
  have h2 : (Ex fun x => lin v x ^ 2) = ∑ i, v i ^ 2 := by rw [Ex_sq, dot_self_eq]
  have h1 (i : Fin n) : (Ex fun x => lin v x * sg (x i)) = v i := by
    rw [← edge_mean i (lin v)]
    have e (x : Cube n) : sg (x i) * (lin v x - lin v (fl i x)) / 2 = v i := by
      rw [lin_fl]; linear_combination v i * sg_sq (x i)
    rw [Ex_congr e, Ex_const]
  have h3 (i : Fin n) : (Ex fun x => lin v x ^ 3 * sg (x i)) = 3 * v i * (∑ i, v i ^ 2) - 2 * v i ^ 3 := by
    rw [← edge_mean i fun x => lin v x ^ 3]
    have e (x : Cube n) : sg (x i) * (lin v x ^ 3 - lin v (fl i x) ^ 3) / 2 = 3 * v i * lin v x ^ 2 - 6 * v i ^ 2 * (lin v x * sg (x i)) + 4 * v i ^ 3 := by
      rw [lin_fl]
      linear_combination (3 * v i * lin v x ^ 2 - 6 * v i ^ 2 * lin v x * sg (x i) + 4 * v i ^ 3 * (sg (x i) ^ 2 + 1)) * sg_sq (x i)
    rw [Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_const, h1, h2]; ring
  have e (x : Cube n) : lin v x ^ 4 = lin v x ^ 3 * lin v x := by ring
  rw [Ex_congr e, Ex_mul_lin (fun x => lin v x ^ 3) v, dot]
  simp only [h3]
  have e2 : ∑ i, v i * (3 * v i * (∑ i, v i ^ 2) - 2 * v i ^ 3) = 3 * (∑ i, v i ^ 2) ^ 2 - 2 * ∑ i, v i ^ 4 := by
    have e3 : ∑ i, v i * (3 * v i * (∑ i, v i ^ 2) - 2 * v i ^ 3) = ∑ i, (3 * (∑ i, v i ^ 2) * v i ^ 2 - 2 * v i ^ 4) := sum_congr rfl fun i _ => by ring
    rw [e3, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  have : 0 ≤ ∑ i, v i ^ 4 := sum_nonneg fun i _ => by positivity
  rw [e2]; linarith

/-- At one point. -/
lemma linear_point {f y θ : ℝ} (hf : |f| ≤ 1) (hθ : 0 < θ) :
    |y| - f * y ≤ (1 + 16 * θ) * ((1 - f * Real.sign y) * min |y| 2) + 1 / (4096 * θ) * y ^ 4 := by
  have hf' := abs_le.1 hf
  set δ := 1 - f * Real.sign y with hδ
  have h4 : 0 ≤ δ ∧ δ ≤ 2 := by
    rcases Real.sign_apply_eq y with h | h | h <;> rw [hδ, h] <;> constructor <;> linarith
  have e1 : |y| - f * y = δ * |y| := by
    rcases lt_trichotomy y 0 with h | h | h
    · rw [hδ, Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [hδ, Real.sign_of_pos h, abs_of_pos h]; ring
  rw [e1]
  have hy4 : |y| ^ 4 = y ^ 4 := (show Even 4 by decide).pow_abs y
  rw [← hy4]
  have h0 := abs_nonneg y
  set a := |y|
  rcases le_total a 2 with h | h
  · rw [min_eq_left h]
    have : 0 ≤ 16 * θ * (δ * a) := mul_nonneg (by positivity) (mul_nonneg h4.1 h0)
    have : 0 ≤ 1 / (4096 * θ) * a ^ 4 := by positivity
    linarith
  · rw [min_eq_right h]
    have h5 : a - 2 ≤ a ^ 2 / 8 := by nlinarith [sq_nonneg (a - 4)]
    have h6 : δ * (a - 2) ≤ δ * (a ^ 2 / 8) := mul_le_mul_of_nonneg_left h5 h4.1
    have h7 : δ * (a ^ 2 / 8) ≤ 16 * θ * δ ^ 2 + 1 / (4096 * θ) * a ^ 4 := by
      have e : 16 * θ * δ ^ 2 + 1 / (4096 * θ) * a ^ 4 - δ * (a ^ 2 / 8) = (256 * θ * δ - a ^ 2) ^ 2 / (4096 * θ) := by field_simp; ring
      have : 0 ≤ (256 * θ * δ - a ^ 2) ^ 2 / (4096 * θ) := by positivity
      linarith
    have h8 : 16 * θ * δ ^ 2 ≤ 16 * θ * (δ * 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [sq]; exact mul_le_mul_of_nonneg_left h4.2 h4.1
    linarith

/-- From the family of bounds to the square root. -/
lemma linear_sqrt {X A : ℝ} (hA : 0 ≤ A) (h : ∀ θ > 0, X ≤ (1 + 16 * θ) * A + 1 / (1024 * θ)) : X ≤ A + 1 / 4 * √A := by
  have h1 : X - A ≤ 2 * √(A / 64) := le_two_sqrt (by positivity) fun θ hθ => by
    have := h (θ / 1024) (by positivity)
    have e : 1 / (1024 * (θ / 1024)) = 1 / θ := by congr 1; field_simp
    rw [e] at this; linarith
  have e : √(A / 64) = √A / 8 := by
    rw [sqrt_div hA, show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [e] at h1; linarith

lemma linear_cube {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (Z : Cube n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (Ex fun x => |Z x|) - (Ex fun x => f x * Z x) ≤
      (1 + 16 * θ) * (Ex fun x => (1 - f x * Real.sign (Z x)) * min |Z x| 2) + 1 / (4096 * θ) * Ex fun x => Z x ^ 4 := by
  rw [← Ex_sub, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add]; exact Ex_mono fun x => linear_point (hf x) hθ

lemma cap_nn {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (Z : Cube n → ℝ) : 0 ≤ Ex fun x => (1 - f x * Real.sign (Z x)) * min |Z x| 2 :=
  Ex_nonneg fun x => mul_nonneg (by
    have := abs_le.1 (hf x)
    rcases Real.sign_apply_eq (Z x) with h | h | h <;> rw [h] <;> linarith) (le_min (abs_nonneg _) zero_le_two)

theorem linear : Linear row := by
  constructor
  · intro n f v hf hv
    refine linear_sqrt (cap_nn hf (lin v)) fun θ hθ => (linear_cube hf (lin v) hθ).trans ?_
    have h := Ex_four v
    rw [hv.unit] at h
    have h2 : 1 / (4096 * θ) * (Ex fun x => lin v x ^ 4) ≤ 1 / (4096 * θ) * 4 := by gcongr; linarith
    have e : 1 / (4096 * θ) * 4 = 1 / (1024 * θ) := by field_simp; norm_num
    rw [e] at h2; unfold cap; linarith
  · intro n g v p hp hp1 hg hv hb
    simp only [row] at *
    have hp2 : p ≤ 1 := by linarith
    refine linear_sqrt (EI_nonneg hp.le hp2 fun I => cap_nn (hg.le I) (zq p v I)) fun θ hθ => ?_
    have h1 := EI_mono hp.le hp2 fun I => linear_cube (hg.le I) (zq p v I) hθ
    rw [EI_sub, EI_add, EI_mul_left, EI_mul_left] at h1
    have h2 : (EI p fun I => Ex fun x => zq p v I x ^ 4) ≤ 4 := by
      have h3 (I : Finset (Fin n)) : (Ex fun x => zq p v I x ^ 4) ≤ 3 * (uu p v I ^ 2 - 1) ^ 2 + 6 * uu p v I ^ 2 - 3 := by
        have e (x : Cube n) : zq p v I x ^ 4 = lin (restr v I) x ^ 4 / p ^ 2 := by
          rw [zq, div_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, sq_sqrt hp.le]
        have h4 := Ex_four (restr v I)
        rw [sum_restr v I two_ne_zero] at h4
        rw [Ex_congr e, Ex_div, div_le_iff₀ (by positivity), uu_sq hp]
        refine h4.trans (le_of_eq ?_)
        change 3 * msq v I ^ 2 = _
        field_simp; ring
      refine (EI_mono hp.le hp2 h3).trans ?_
      rw [EI_sub, EI_add, EI_mul_left, EI_mul_left, EI_const, EI_uu_sq hp hv.unit]
      linarith [EI_dev hp hp2 hv.unit]
    have h3 : 1 / (4096 * θ) * (EI p fun I => Ex fun x => zq p v I x ^ 4) ≤ 1 / (4096 * θ) * 4 := by gcongr
    have e : 1 / (4096 * θ) * 4 = 1 / (1024 * θ) := by field_simp; norm_num
    rw [e] at h3
    unfold EQ capQ EQ; linarith

end
end Halfspace.Erasure.OP

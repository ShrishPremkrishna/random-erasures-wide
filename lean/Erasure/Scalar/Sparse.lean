import Erasure.Interfaces
import Erasure.Mask
import Half.QFun
import Half.Moment

/-!
# The absolute mean on a random mask ((4.2)): the interface `SparseMean`
-/
namespace Halfspace.Erasure.Scalar
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ}

lemma log_low {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : exp (-u - u ^ 2) ≤ 1 - u := by
  have h := quadratic_le_exp_of_nonneg (show 0 ≤ u + u ^ 2 by positivity)
  rw [show -u - u ^ 2 = -(u + u ^ 2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - u by linarith))
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) h0) (show 0 ≤ 1 / 2 - u by linarith), mul_nonneg (sq_nonneg u) (show 0 ≤ 1 / 2 - u by linarith),
    mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg u)) (show 0 ≤ 1 / 2 - u by linarith), pow_nonneg h0 4]

/-- One factor. -/
lemma sparse_factor {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2000) (y : ℝ) :
    exp (-(p * y ^ 2 / 2) + (p * (y ^ 4 / 24 - y ^ 6 / 720) - p ^ 2 * y ^ 4 / 4)) ≤ 1 - p * (1 - cos y) := by
  have h1 := cos_lower6 y
  have h2 := one_sub_sq_div_two_le_cos (x := y)
  have h3 := cos_le_one y
  have h4 := neg_one_le_cos y
  have h0 : 0 ≤ p * (1 - cos y) := mul_nonneg hp.le (by linarith)
  refine le_trans (exp_le_exp.2 ?_) (log_low h0 (by nlinarith))
  have h5 : (p * (1 - cos y)) ^ 2 ≤ (p * (y ^ 2 / 2)) ^ 2 := by gcongr; linarith
  nlinarith

/-- The mean of the cosine over the signs and the mask. -/
def Pi (v : Fin n → ℝ) (p t : ℝ) : ℝ := ∏ i, (1 - p * (1 - cos (t * (v i / √p))))

lemma mask_moment (v : Fin n → ℝ) (p : ℝ) :
    IntegrableOn (fun t => (1 - Pi v p t) / t ^ 2) (Set.Ioi 0) ∧
    EI p (fun I => Ex fun x => |lin (restr v I) x|) / √p = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - Pi v p t) / t ^ 2 := by
  let a := fun I : Finset (Fin n) => fun i => restr v I i / √p
  let g := fun (I : Finset (Fin n)) (t : ℝ) => (1 - ∏ i, cos (t * a I i)) / t ^ 2
  have gi (I) : IntegrableOn (g I) (Set.Ioi 0) := by simpa [g] using moment_integrable (a I) 0
  have h1 (I : Finset (Fin n)) : (Ex fun x => |lin (restr v I) x|) / √p = 2 / π * ∫ t in Set.Ioi (0 : ℝ), g I t := by
    have h := moment_eq (a I) 0
    simp only [add_zero, mul_zero, cos_zero, one_mul] at h
    rw [← h, ← Ex_div]
    refine Ex_congr fun x => ?_
    have e : lin (a I) x = lin (restr v I) x / √p := by
      simp only [lin, a, sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e, abs_div, abs_of_nonneg (sqrt_nonneg p)]
  have h2 (t : ℝ) : (1 - Pi v p t) / t ^ 2 = ∑ I, mu p I * g I t := by
    have h3 := EI_prod p (fun i => cos (t * (v i / √p))) fun _ => 1
    have h4 : Pi v p t = EI p fun I => ∏ i, cos (t * a I i) := by
      rw [Pi, prod_congr rfl fun i _ => show 1 - p * (1 - cos (t * (v i / √p))) = p * cos (t * (v i / √p)) + (1 - p) * 1 by ring, ← h3]
      refine EI_congr fun I => prod_congr rfl fun i _ => ?_
      simp only [a, restr]; split_ifs <;> simp
    have h5 := EI_const (n := n) (p := p) 1
    change _ = EI p fun I => g I t
    simp only [g]
    rw [EI_div, EI_sub, h5, h4]
  simp only [h2]
  refine ⟨integrable_finsetSum _ fun I _ => (gi I).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun I _ => (gi I).const_mul _, ← EI_div, EI, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [h1, integral_const_mul]; ring

lemma Pi_low (v : Fin n → ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2000) (hv : ∑ i, v i ^ 2 = 1) (hm : ∀ i, v i ^ 2 ≤ 5 / 2 * p) (t : ℝ) :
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
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => (exp_le_exp.2 (h1 i)).trans (sparse_factor hp hp2 _)
  refine le_trans ?_ h2
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div, hv, mul_one, exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [add_comm]; exact add_one_le_exp _

/-- Proposition 4.1, (4.2). -/
theorem sparseMean : SparseMean := by
  intro n v p hp hp2 hv hm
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
    have h := Pi_low v hp hp2 hv hm t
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
  refine lt_of_lt_of_le ?_ h5
  have h6 : 6366 / 10000 < k0 ^ 2 := by rw [k0_sq, lt_div_iff₀ pi_pos]; linarith [pi_lt_d4]
  have h7 : 19 / 1000 < k0 ^ 2 * (1 / 24 - p / 4 - 1 / 96) := by nlinarith
  calc _ < k0 ^ 2 * (1 / 24 - p / 4 - 1 / 96) * b := mul_lt_mul_of_pos_right h7 hb
    _ = _ := by ring

end
end Halfspace.Erasure.Scalar

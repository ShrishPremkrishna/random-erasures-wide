import Erasure.Scalar.Factor
import Half.QFun

/-!
# The multilinear Gaussian sign as an integral, and its distance from the smoothed sign ((8.1) to (8.3))

`R_eq`: the difference of `H (z v)` and `Q1 (z lin v x / √(1 - z ^ 2))` is an integral of `Dw`, (8.3). `poly_close` is (8.1).
-/
namespace Halfspace.Erasure.Scalar
open Real Finset Noise MeasureTheory
open Complex (I)
noncomputable section
variable {n : ℕ}

/-- The moments of the half normal law. -/
def mom (m : ℕ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ m * exp (-t ^ 2 / 2)

lemma half_exp (t : ℝ) : exp (-(1 / 2) * t ^ 2) = exp (-t ^ 2 / 2) := by congr 1; ring

lemma mom_int (m : ℕ) : IntegrableOn (fun t : ℝ => t ^ m * exp (-t ^ 2 / 2)) (Set.Ioi 0) := by
  simpa only [half_exp] using gm_int one_pos m

lemma mom_zero : mom 0 = √(π / 2) := by simp only [mom, pow_zero, one_mul]; exact gauss_int_Ioi

lemma mom_step (m : ℕ) : mom (m + 2) = (m + 1) * mom m := by
  have h := gm_step one_pos m
  simp only [half_exp, div_one] at h
  exact h

lemma k0_half : 2 / π * √(π / 2) = k0 := by
  have h := k0_eq_int
  rw [one_sub_gauss_int] at h; exact h.symm

lemma im_pow_step (k : ℕ) : ((I : ℂ) ^ (k + 2)).im = -((I : ℂ) ^ k).im := by
  rw [pow_add, Complex.I_sq, mul_neg_one, Complex.neg_im]

lemma level_congr (m : ℕ) : Set.EqOn (fun t : ℝ => t ^ (m + 1) / t * exp (-t ^ 2 / 2)) (fun t => t ^ m * exp (-t ^ 2 / 2)) (Set.Ioi 0) :=
  fun t (ht : 0 < t) => by simp only; rw [pow_succ, mul_div_cancel_right₀ _ ht.ne']

lemma level_int (k : ℕ) (c : ℝ) : IntegrableOn (fun t : ℝ => ((I : ℂ) ^ k).im * c * (t ^ k / t * exp (-t ^ 2 / 2))) (Set.Ioi 0) := by
  rcases k with - | m
  · simp
  · exact ((mom_int m).congr_fun (level_congr m).symm measurableSet_Ioi).const_mul _

theorem level_val : ∀ k : ℕ, 2 / π * (((I : ℂ) ^ k).im * ∫ t in Set.Ioi (0 : ℝ), t ^ k / t * exp (-t ^ 2 / 2)) = gam k
  | 0 => by simp [gam]
  | 1 => by
    rw [setIntegral_congr_fun measurableSet_Ioi (level_congr 0)]
    change 2 / π * (((I : ℂ) ^ 1).im * mom 0) = k0
    rw [mom_zero, pow_one, Complex.I_im, one_mul, k0_half]
  | 2 => by simp [gam]
  | m + 3 => by
    have h := level_val (m + 1)
    rw [setIntegral_congr_fun measurableSet_Ioi (level_congr m)] at h
    rw [show m + 3 = (m + 1) + 2 from rfl, im_pow_step, show (m + 1) + 2 = (m + 2) + 1 from rfl,
      setIntegral_congr_fun measurableSet_Ioi (level_congr (m + 2))]
    change 2 / π * (-((I : ℂ) ^ (m + 1)).im * mom (m + 2)) = -((m + 1 : ℕ) : ℝ) * gam (m + 1)
    change 2 / π * (((I : ℂ) ^ (m + 1)).im * mom m) = _ at h
    rw [mom_step, ← h]; push_cast; ring

/-- The scaled vector. -/
def tw (z : ℝ) (v : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := fun j => t * (z * v j)

lemma prod_im (z : ℝ) (v : Fin n → ℝ) (t : ℝ) (x : Cube n) :
    (∏ j, (1 + (tw z v t j * sg (x j) : ℝ) * I)).im =
      ∑ A : Finset (Fin n), ((I : ℂ) ^ A.card).im * ((∏ i ∈ A, z * v i) * walsh A x) * t ^ A.card := by
  rw [prod_one_add, powerset_univ, Complex.im_sum]
  refine sum_congr rfl fun A _ => ?_
  have e : ∏ j ∈ A, ((tw z v t j * sg (x j) : ℝ) * I : ℂ) = ((((∏ i ∈ A, z * v i) * walsh A x) * t ^ A.card : ℝ) : ℂ) * I ^ A.card := by
    rw [prod_mul_distrib, prod_const, ← Complex.ofReal_prod]
    congr 2
    simp only [tw, walsh, prod_mul_distrib, prod_const]; ring
  rw [e, Complex.im_ofReal_mul]; ring

/-- (8.2): the multilinear integral. -/
theorem H_eq (z : ℝ) (v : Fin n → ℝ) (x : Cube n) :
    IntegrableOn (fun t : ℝ => (∏ j, (1 + (tw z v t j * sg (x j) : ℝ) * I)).im / t * exp (-t ^ 2 / 2)) (Set.Ioi 0) ∧
    H (fun i => z * v i) x = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (∏ j, (1 + (tw z v t j * sg (x j) : ℝ) * I)).im / t * exp (-t ^ 2 / 2) := by
  have e (t : ℝ) : (∏ j, (1 + (tw z v t j * sg (x j) : ℝ) * I)).im / t * exp (-t ^ 2 / 2) =
      ∑ A : Finset (Fin n), ((I : ℂ) ^ A.card).im * ((∏ i ∈ A, z * v i) * walsh A x) * (t ^ A.card / t * exp (-t ^ 2 / 2)) := by
    rw [prod_im, sum_div, sum_mul]; exact sum_congr rfl fun A _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun A _ => level_int _ _, ?_⟩
  rw [integral_finsetSum _ fun A _ => level_int _ _, mul_sum, H, synth]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_const_mul, Hc, ← level_val]; ring

lemma sin_int (s : ℝ) : IntegrableOn (fun t : ℝ => sin (t * s) / t * exp (-t ^ 2 / 2)) (Set.Ioi 0) := by
  refine Integrable.mono' (gauss_integrable.integrableOn.const_mul |s|) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc _ ≤ |t * s| := abs_sin_le_abs
    _ = _ := by rw [abs_mul, abs_of_pos ht, mul_comm]

/-- The smoothed sign with variance `a`. -/
lemma Q1_scale {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun t : ℝ => sin (t * s) / t * exp (-(a / 2) * t ^ 2)) (Set.Ioi 0) ∧
    Q1 (s / √a) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), sin (t * s) / t * exp (-(a / 2) * t ^ 2) := by
  have hs := sqrt_pos.2 ha
  let g : ℝ → ℝ := fun t => sin (t * (s / √a)) / t * exp (-t ^ 2 / 2)
  have e : (fun t : ℝ => sin (t * s) / t * exp (-(a / 2) * t ^ 2)) = fun t => √a * g (√a * t) := by
    funext t
    simp only [g]
    rw [show √a * t * (s / √a) = t * s by field_simp, mul_pow, sq_sqrt ha.le, show -(a * t ^ 2) / 2 = -(a / 2) * t ^ 2 by ring]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  rw [e]
  constructor
  · refine Integrable.const_mul ?_ _
    have := (integrableOn_Ioi_comp_mul_left_iff g 0 hs).2 (by rw [mul_zero]; exact sin_int _)
    exact this
  · rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hs, mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
    rfl

lemma gf_prod (w : Fin n → ℝ) (x : Cube n) : (∏ j, gf (w j * sg (x j))).im = exp (∑ i, w i ^ 2 / 2) * sin (lin w x) := by
  have e : ∏ j, gf (w j * sg (x j)) = Complex.exp ((lin w x : ℝ) * I + ((∑ i, w i ^ 2 / 2 : ℝ) : ℂ)) := by
    simp only [gf, ← Complex.exp_sum, sum_add_distrib, sgw_sq, lin]
    push_cast [sum_mul]; rfl
  rw [e, Complex.exp_im]; simp [-Complex.ofReal_sum]

lemma tw_lin (z : ℝ) (v : Fin n → ℝ) (t : ℝ) (x : Cube n) : lin (tw z v t) x = t * (z * lin v x) := by
  simp only [lin, tw, mul_sum]; exact sum_congr rfl fun i _ => by ring

lemma tw_sq (z : ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : ∑ i, tw z v t i ^ 2 / 2 = z ^ 2 / 2 * t ^ 2 := by
  have e (i : Fin n) : tw z v t i ^ 2 / 2 = z ^ 2 / 2 * t ^ 2 * v i ^ 2 := by simp only [tw]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, hv, mul_one]

/-- The error of the smoothed sign. -/
def Rz (z : ℝ) (v : Fin n → ℝ) (x : Cube n) : ℝ := H (fun i => z * v i) x - Q1 (z * lin v x / √(1 - z ^ 2))

/-- The integrand of the error. -/
def Ri (z : ℝ) (v : Fin n → ℝ) (x : Cube n) (t : ℝ) : ℝ := (Dw (tw z v t) x).im / t * exp (-t ^ 2 / 2)

lemma R_eq {z : ℝ} (hz : 0 < z) (hz1 : z < 1) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (x : Cube n) :
    IntegrableOn (Ri z v x) (Set.Ioi 0) ∧ Rz z v x = 2 / π * ∫ t in Set.Ioi (0 : ℝ), Ri z v x t := by
  have ha : 0 < 1 - z ^ 2 := by nlinarith
  obtain ⟨i1, h1⟩ := H_eq z v x
  obtain ⟨i2, h2⟩ := Q1_scale ha (z * lin v x)
  have e : Ri z v x = fun t => (∏ j, (1 + (tw z v t j * sg (x j) : ℝ) * I)).im / t * exp (-t ^ 2 / 2) -
      sin (t * (z * lin v x)) / t * exp (-((1 - z ^ 2) / 2) * t ^ 2) := by
    funext t
    rw [Ri, Dw, Complex.sub_im, gf_prod, tw_lin, tw_sq z hv, show -((1 - z ^ 2) / 2) * t ^ 2 = z ^ 2 / 2 * t ^ 2 + -t ^ 2 / 2 by ring, exp_add]
    ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, mul_sub, ← h1, ← h2, Rz]

/-- The second moment, with variance `a`. -/
lemma second {a : ℝ} (ha : 0 < a) : 2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-(a / 2) * t ^ 2) = k0 / √a ^ 3 := by
  have h := gm2 ha
  have hs := sqrt_pos.2 ha
  rw [← k0_half, show √a ^ 3 = √a * a by rw [pow_succ, sq_sqrt ha.le, mul_comm], ← div_div, eq_div_iff ha.ne', eq_div_iff hs.ne']
  rw [eq_div_iff ha.ne'] at h
  linear_combination (2 / π) * h

lemma Ri_exp (z t : ℝ) : exp (z ^ 2 / 2 * t ^ 2) * exp (-t ^ 2 / 2) = exp (-((1 - z ^ 2) / 2) * t ^ 2) := by
  rw [← exp_add]; congr 1; ring

lemma cube_sum (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) : ∑ i, |v i| ^ 3 ≤ √(B4 v) := by
  refine le_sqrt_of_sq_le ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |v i|) fun i => v i ^ 2
  simp only [sq_abs, hv, one_mul] at h
  calc _ = (∑ i, |v i| * v i ^ 2) ^ 2 := by simp only [← sq_abs (v _), ← pow_succ']
    _ ≤ _ := h
    _ = _ := sum_congr rfl fun i _ => by ring

theorem Rz_le {z : ℝ} (hz : 0 < z) (hz1 : z < 1) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (x : Cube n) :
    |Rz z v x| ≤ k0 * z ^ 3 / (3 * √(1 - z ^ 2) ^ 3) * √(B4 v) := by
  have ha : 0 < 1 - z ^ 2 := by nlinarith
  obtain ⟨i1, h1⟩ := R_eq hz hz1 hv x
  have hs := sqrt_pos.2 ha
  have hb : |∫ t in Set.Ioi (0 : ℝ), Ri z v x t| ≤ ∫ t in Set.Ioi (0 : ℝ), z ^ 3 * (∑ i, |v i| ^ 3) / 3 * (t ^ 2 * exp (-((1 - z ^ 2) / 2) * t ^ 2)) := by
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on i1.abs ((gm_int ha 2).const_mul _) measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    have h := (Complex.abs_im_le_norm _).trans (Dw_norm (tw z v t) x)
    rw [tw_sq z hv] at h
    rw [Ri, abs_mul, abs_div, abs_of_pos ht, abs_of_pos (exp_pos _), ← Ri_exp]
    have e : ∑ j, |tw z v t j| ^ 3 = t ^ 3 * z ^ 3 * ∑ i, |v i| ^ 3 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [tw, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hz]; ring
    rw [e] at h
    calc _ ≤ t ^ 3 * z ^ 3 * (∑ i, |v i| ^ 3) / 3 * exp (z ^ 2 / 2 * t ^ 2) / t * exp (-t ^ 2 / 2) := by gcongr
      _ = _ := by field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [integral_const_mul, mul_left_comm, second ha]
  have h3 := mul_le_mul_of_nonneg_left (cube_sum v hv) (show 0 ≤ k0 * z ^ 3 / (3 * √(1 - z ^ 2) ^ 3) by have := k0_pos; positivity)
  refine le_trans (le_of_eq ?_) h3
  field_simp

/-- Lemma 8.1, (8.1). -/
theorem _root_.Halfspace.Erasure.poly_close (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) (x : Cube n) :
    |H (fun i => z * v i) x - Q1 (z * lin v x / √(1 - z ^ 2))| ≤ k0 * z ^ 3 / (3 * √(1 - z ^ 2) ^ 3) * √(B4 v) := Rz_le hz hz1 hv x

end
end Halfspace.Erasure.Scalar

import Wide.Signed.Taylor
import Erasure.Scalar.Sparse
import Erasure.Scalar.Poly
import Common.CaseQ

/-! # The steps `Char` and `Sparse`: Lemma 4.1 and `δ ≥ cs b` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- One factor from below. -/
theorem ph_low {a b c2 c3 : ℝ} (hp : 0 < p) (hp1 : 2 * p < 1) (h2 : p / 2 ≤ c2) (h3 : p ^ 2 / (3 * (1 - 2 * p)) ≤ c3)
    (hz : ∀ z : ℝ, (1 - cos z) + c2 * (1 - cos z) ^ 2 + c3 * (1 - cos z) ^ 3 + a * z ^ 4 - b * z ^ 6 ≤ z ^ 2 / 2) (u : ℝ) :
    exp (-(u ^ 2 / 2) + (a * (u ^ 4 / p) - b * (u ^ 6 / p ^ 2))) ≤ ph p u := by
  set z := u / √p with hz'
  have e2 : u ^ 2 = p * z ^ 2 := by rw [hz', div_pow, sq_sqrt hp.le]; field_simp
  have e4 : u ^ 4 / p = p * z ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, e2]; field_simp
  have e6 : u ^ 6 / p ^ 2 = p * z ^ 6 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, e2]; field_simp
  rw [ph, e2, e4, e6]
  have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have w2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  refine le_trans (exp_le_exp.2 ?_) (log_low (mul_nonneg hp.le w0) (by nlinarith : p * (1 - cos z) ≤ 2 * p) hp1)
  have h4 := mul_le_mul_of_nonneg_left (hz z) hp.le
  have h5 : p * (p / 2 * (1 - cos z) ^ 2) ≤ p * (c2 * (1 - cos z) ^ 2) := by gcongr
  have h6 : p * (p ^ 2 / (3 * (1 - 2 * p)) * (1 - cos z) ^ 3) ≤ p * (c3 * (1 - cos z) ^ 3) := by gcongr
  have h7 : (p * (1 - cos z)) ^ 3 / (3 * (1 - 2 * p)) = p * (p ^ 2 / (3 * (1 - 2 * p)) * (1 - cos z) ^ 3) := by ring
  rw [h7]; linarith

theorem logO0 (z : ℝ) : (1 - cos z) + 1 / 40 * (1 - cos z) ^ 2 + 1 / 1080 * (1 - cos z) ^ 3 + 0 * z ^ 4 - 0 * z ^ 6 ≤ z ^ 2 / 2 := by
  rcases le_total (z ^ 2) 50 with h | h
  · have := logO z
    have : 0 ≤ z ^ 4 * (0.0354 - 0.0007 * z ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  · have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
    have w2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
    have : 1 / 40 * (1 - cos z) ^ 2 + 1 / 1080 * (1 - cos z) ^ 3 ≤ 1 / 40 * 2 ^ 2 + 1 / 1080 * 2 ^ 3 := by gcongr
    linarith

theorem ph_low0 (hp : 0 < p) (hp1 : p ≤ 1 / 20) (u : ℝ) : exp (-(u ^ 2 / 2)) ≤ ph p u := by
  have h := ph_low hp (by linarith) (by linarith) (by rw [div_le_iff₀ (by linarith)]; nlinarith) logO0 u
  simpa using h

theorem ph_pos (hp : 0 < p) (hp1 : p ≤ 1 / 20) (u : ℝ) : 0 < ph p u := (exp_pos _).trans_le (ph_low0 hp hp1 u)

theorem ph_le_one (hp : 0 < p) (u : ℝ) : ph p u ≤ 1 := by rw [ph]; nlinarith [cos_le_one (u / √p)]

theorem phi_nonneg (hp : 0 < p) (hp1 : p ≤ 1 / 20) (t : ℝ) : 0 ≤ phi p v t := prod_nonneg fun _ _ => (ph_pos hp hp1 _).le

theorem phi_le_one (hp : 0 < p) (hp1 : p ≤ 1 / 20) (t : ℝ) : phi p v t ≤ 1 :=
  (prod_le_prod₀ (fun _ _ => (ph_pos hp hp1 _).le) fun _ _ => ph_le_one hp _).trans_eq prod_const_one

theorem gauss_prod (hv : ∑ i, v i ^ 2 = 1) (r t : ℝ) : exp (r * (-t ^ 2 / 2)) = ∏ i, exp (r * -((t * v i) ^ 2 / 2)) := by
  rw [← exp_sum]; congr 1
  rw [show r * (-t ^ 2 / 2) = r * (-t ^ 2 / 2) * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem phi_low0 (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : exp (-t ^ 2 / 2) ≤ phi p v t := by
  have := gauss_prod hv 1 t
  simp only [one_mul] at this
  rw [this, phi]; exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ph_low0 hp hp1 _

theorem phi_up (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : phi p v t - exp (-t ^ 2 / 2) ≤ B4 v / p * t ^ 4 / 24 := by
  set s := B4 v / p * t ^ 4 / 24 with hs
  have h1 : exp (-t ^ 2 / 2 + s) = ∏ i, exp (-((t * v i) ^ 2 / 2) + (t * v i) ^ 4 / (24 * p)) := by
    rw [← exp_sum]; congr 1
    rw [sum_add_distrib, hs, B4]; congr 1
    · rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
    · rw [show (∑ i, v i ^ 4) / p * t ^ 4 / 24 = t ^ 4 / (24 * p) * ∑ i, v i ^ 4 by field_simp, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : phi p v t ≤ exp (-t ^ 2 / 2 + s) := by
    rw [h1, phi]; exact prod_le_prod₀ (fun _ _ => (ph_pos hp hp1 _).le) fun i _ => ph_upper hp _
  have h3 : phi p v t * exp (-s) ≤ exp (-t ^ 2 / 2) := by
    calc _ ≤ exp (-t ^ 2 / 2 + s) * exp (-s) := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; ring
  have h4 : phi p v t * (1 - s) ≤ phi p v t * exp (-s) := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-s)]) (phi_nonneg hp hp1 t)
  have h5 : 0 ≤ s := by have : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
                        positivity
  nlinarith [phi_le_one (v := v) hp hp1 t]

theorem phi_low {a b c2 c3 M : ℝ} (hp : 0 < p) (hp1 : 2 * p < 1) (h2 : p / 2 ≤ c2) (h3 : p ^ 2 / (3 * (1 - 2 * p)) ≤ c3) (hb : 0 ≤ b)
    (hz : ∀ z : ℝ, (1 - cos z) + c2 * (1 - cos z) ^ 2 + c3 * (1 - cos z) ^ 3 + a * z ^ 4 - b * z ^ 6 ≤ z ^ 2 / 2)
    (hv : ∑ i, v i ^ 2 = 1) (hm : ∀ i, v i ^ 2 ≤ M * p) (t : ℝ) :
    exp (-t ^ 2 / 2) * (B4 v / p * (a * t ^ 4 - b * M * t ^ 6)) ≤ phi p v t - exp (-t ^ 2 / 2) := by
  set s := B4 v / p * (a * t ^ 4 - b * M * t ^ 6) with hs
  have h1 : exp (-t ^ 2 / 2 + s) ≤ phi p v t := by
    refine le_trans ?_ (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ph_low hp hp1 h2 h3 hz (t * v i))
    rw [← exp_sum, sum_add_distrib]
    refine exp_le_exp.2 (add_le_add (le_of_eq ?_) ?_)
    · rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
    · rw [hs, B4, sum_div, sum_mul]
      refine sum_le_sum fun i _ => ?_
      have h4 : v i ^ 6 / p ^ 2 ≤ M * (v i ^ 4 / p) := by
        rw [div_le_iff₀ (by positivity)]
        calc v i ^ 6 = v i ^ 4 * v i ^ 2 := by ring
          _ ≤ v i ^ 4 * (M * p) := by gcongr; exact hm i
          _ = _ := by field_simp
      have h5 : b * t ^ 6 * (v i ^ 6 / p ^ 2) ≤ b * t ^ 6 * (M * (v i ^ 4 / p)) := by gcongr
      calc _ = a * t ^ 4 * (v i ^ 4 / p) - b * t ^ 6 * (M * (v i ^ 4 / p)) := by ring
        _ ≤ a * t ^ 4 * (v i ^ 4 / p) - b * t ^ 6 * (v i ^ 6 / p ^ 2) := by linarith
        _ = _ := by ring
  rw [exp_add] at h1
  have := mul_le_mul_of_nonneg_left (add_one_le_exp s) (exp_pos (-t ^ 2 / 2)).le
  linarith

theorem charO : Char rowO := fun n v p t hp hp1 hd => by
  have hp1 : p ≤ 1 / 20 := hp1
  refine ⟨sub_nonneg.2 (phi_low0 hp hp1 hd.unit t), phi_up hp hp1 hd.unit t, ?_⟩
  have h := phi_low (a := 0.0354) (b := 0.0007) (c2 := 1 / 40) (c3 := 1 / 1080) (M := 1.8) hp (by linarith) (by linarith) (by rw [div_le_iff₀ (by linarith)]; nlinarith) (by norm_num)
    (fun z => by linarith [logO z]) hd.unit hd.small t
  refine le_trans (le_of_eq ?_) h
  simp only [rowO]; norm_num

theorem charB : Char rowB := fun n v p t hp hp1 hd => by
  have hp1 : p ≤ 1 / 50 := hp1
  refine ⟨sub_nonneg.2 (phi_low0 hp (by linarith) hd.unit t), phi_up hp (by linarith) hd.unit t, ?_⟩
  have h := phi_low (a := 0.0391) (b := 0.001) (c2 := 1 / 100) (c3 := 1 / 7200) (M := 2) hp (by linarith) (by linarith) (by rw [div_le_iff₀ (by linarith)]; nlinarith) (by norm_num)
    (fun z => by linarith [logB z]) hd.unit hd.small t
  refine le_trans (le_of_eq ?_) h
  simp only [rowB]; norm_num

/-! ## The surplus -/

theorem phi_eq_Pi (v : Fin n → ℝ) (t : ℝ) : phi p v t = Halfspace.Erasure.Scalar.Pi v p t := prod_congr rfl fun i _ => by rw [ph, mul_div_assoc]

/-- `δ` as an integral. -/
theorem del_eq (v : Fin n → ℝ) : IntegrableOn (fun t => (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) (Set.Ioi 0) ∧
    del p v = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2 := by
  obtain ⟨i1, h1⟩ := Halfspace.Erasure.Scalar.mask_moment v p
  have i2 := one_sub_gauss_integrable
  have e : ∀ t : ℝ, (1 - exp (-t ^ 2 / 2)) / t ^ 2 - (1 - Halfspace.Erasure.Scalar.Pi v p t) / t ^ 2 = (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2 := fun t => by
    rw [phi_eq_Pi]; ring
  have h2 : (EQ p fun I x => |zq p v I x|) = EI p (fun I => Ex fun x => |lin (restr v I) x|) / √p := by
    rw [EQ, ← EI_div]; refine EI_congr fun I => ?_
    rw [← Ex_div]; exact Ex_congr fun x => by rw [zq, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  constructor
  · have i3 : IntegrableOn (fun t : ℝ => (1 - exp (-t ^ 2 / 2)) / t ^ 2 - (1 - Halfspace.Erasure.Scalar.Pi v p t) / t ^ 2) (Set.Ioi 0) := i2.sub i1
    exact i3.congr_fun (fun t _ => e t) measurableSet_Ioi
  · rw [del, h2, h1, k0_eq_int, ← setIntegral_congr_fun measurableSet_Ioi (fun t _ => e t), integral_sub i2 i1]; ring

theorem k0_num : 0.7978 < k0 ∧ k0 < 0.79789 := by
  have h := k0_sq
  have h1 := pi_gt_d6; have h2 := pi_lt_d6
  have h3 : 2 / π < 0.79789 ^ 2 := by rw [div_lt_iff₀ pi_pos]; nlinarith
  have h4 : 0.7978 ^ 2 < 2 / π := by rw [lt_div_iff₀ pi_pos]; nlinarith
  rw [← h] at h3 h4
  exact ⟨lt_of_pow_lt_pow_left₀ 2 k0_pos.le h4, lt_of_pow_lt_pow_left₀ 2 (by norm_num) h3⟩

theorem sparse_of {c : Consts} (h : Char c) (h1 : c.cs ≤ 0.7978 * (c.a4 - 3 * c.a6)) (h2 : 0 ≤ c.a4 - 3 * c.a6) : Sparse c := fun n v p hp hp1 hd => by
  obtain ⟨i1, e1⟩ := del_eq (p := p) v
  have hb : 0 ≤ B4 v / p := div_nonneg (sum_nonneg fun i _ => by positivity) hp.le
  have i2 : IntegrableOn (fun t : ℝ => B4 v / p * (c.a4 * (t ^ 2 * exp (-t ^ 2 / 2)) - c.a6 * (t ^ 4 * exp (-t ^ 2 / 2)))) (Set.Ioi 0) :=
    (((Halfspace.Erasure.Scalar.mom_int 2).const_mul _).sub ((Halfspace.Erasure.Scalar.mom_int 4).const_mul _)).const_mul _
  have h3 := setIntegral_mono_on i2 i1 measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (h n v p t hp hp1 hd).2.2
    ring
  rw [integral_const_mul, integral_sub ((Halfspace.Erasure.Scalar.mom_int 2).const_mul _) ((Halfspace.Erasure.Scalar.mom_int 4).const_mul _), integral_const_mul, integral_const_mul] at h3
  have m2 : Halfspace.Erasure.Scalar.mom 2 = √(π / 2) := (Halfspace.Erasure.Scalar.mom_step 0).trans (by rw [Halfspace.Erasure.Scalar.mom_zero]; push_cast; ring)
  have m4 : Halfspace.Erasure.Scalar.mom 4 = 3 * √(π / 2) := (Halfspace.Erasure.Scalar.mom_step 2).trans (by rw [m2]; push_cast; ring)
  simp only [Halfspace.Erasure.Scalar.mom] at m2 m4
  rw [m2, m4] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / π)
  rw [← e1] at h4
  have h5 : 2 / π * (B4 v / p * (c.a4 * √(π / 2) - c.a6 * (3 * √(π / 2)))) = k0 * (c.a4 - 3 * c.a6) * (B4 v / p) := by rw [← Halfspace.Erasure.Scalar.k0_half]; ring
  rw [h5] at h4
  refine le_trans (mul_le_mul_of_nonneg_right (h1.trans ?_) hb) h4
  exact mul_le_mul_of_nonneg_right k0_num.1.le h2

theorem sparseO : Sparse rowO := sparse_of charO (by simp only [rowO]; norm_num) (by simp only [rowO]; norm_num)
theorem sparseB : Sparse rowB := sparse_of charB (by simp only [rowB]; norm_num) (by simp only [rowB]; norm_num)

end
end Halfspace.Erasure.Wide

import Common.Gauss
import Common.Coef

/-! # Pieces of Gaussian majorants, and the coefficient of `δ²` -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- `t ^ k exp (-c t²)` for `t > L`, zero before. -/
def tp (k : ℕ) (c L t : ℝ) : ℝ := (Set.Ioi L).indicator (fun t => t ^ k * exp (-(c * t ^ 2))) t

theorem tp_int (k : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) : IntegrableOn (tp k c L) (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), tp k c L t = TI k c L := by
  have h : Set.Ioi (0 : ℝ) ∩ Set.Ioi L = Set.Ioi L := Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hL)
  constructor
  · exact IntegrableOn.indicator (TI_integrable k hc) measurableSet_Ioi
  · change ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi L).indicator (fun t => t ^ k * exp (-(c * t ^ 2))) t = _
    rw [setIntegral_indicator measurableSet_Ioi, h, TI]

theorem tp_of_lt {k : ℕ} {c L t : ℝ} (h : L < t) : tp k c L t = t ^ k * exp (-(c * t ^ 2)) := Set.indicator_of_mem (Set.mem_Ioi.2 h) _

theorem tp_nonneg (k : ℕ) (c L : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tp k c L t := Set.indicator_apply_nonneg fun _ => by positivity

theorem exp_quarter : exp (1 / 4) ≤ 4 / 3 := by
  have h : exp (1 / 4) ^ 4 ≤ (4 / 3) ^ 4 := by
    rw [← exp_natCast_mul]; norm_num; linarith [exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

theorem ph_range (hp : 0 < p) (hp1 : p ≤ 1) (u : ℝ) : 0 ≤ 1 - |ph p u| ∧ 1 - |ph p u| ≤ 1 ∧ 1 - |ph p u| ≤ u ^ 2 / 2 := by
  have h1 := neg_one_le_cos (u / √p)
  have h2 := cos_le_one (u / √p)
  have h3 : p * (1 - cos (u / √p)) ≤ p * ((u / √p) ^ 2 / 2) := by gcongr; linarith [one_sub_sq_div_two_le_cos (x := u / √p)]
  have h4 : p * ((u / √p) ^ 2 / 2) = u ^ 2 / 2 := by rw [div_pow, sq_sqrt hp.le]; field_simp
  have h5 : 0 ≤ p * (1 - cos (u / √p)) := mul_nonneg hp.le (by linarith)
  have h6 : p * (1 - cos (u / √p)) ≤ 1 * 2 := mul_le_mul hp1 (by linarith) (by linarith) zero_le_one
  refine ⟨?_, by linarith [abs_nonneg (ph p u)], ?_⟩
  · have : |ph p u| ≤ 1 := abs_le.2 ⟨by rw [ph]; linarith, by rw [ph]; linarith⟩
    linarith
  · have := le_abs_self (ph p u); rw [ph] at *; linarith

theorem continuous_damp (v : Fin n → ℝ) : Continuous (damp p v) := by unfold damp ph; fun_prop

theorem Jc_le (hp : 0 < p) (hp1 : p ≤ 1) {v : Fin n → ℝ} (hs : ∀ i, v i ^ 2 ≤ 1 / 80) {c : Finset (Fin n) → ℝ} (hc : Test c) (t : ℝ) :
    Jc p v c t ≤ 64 / 27 * exp (3 / 640 * t ^ 2 - damp p v t / 4) := by
  set h : Fin n → ℝ := fun i => 1 - |ph p (t * v i)| with hh
  have hr := fun i => ph_range hp hp1 (t * v i)
  set r := min (exp (1 / 4)) (exp (t ^ 2 / 640)) with hrdef
  have r0 : 0 < r := lt_min (exp_pos _) (exp_pos _)
  have hir : ∀ i, exp (h i / 4) ≤ r := fun i => le_min (exp_le_exp.2 (by linarith [(hr i).2.1])) (exp_le_exp.2 (by
    have h1 := (hr i).2.2
    have h2 : (t * v i) ^ 2 ≤ t ^ 2 * (1 / 80) := by rw [mul_pow]; gcongr; exact hs i
    simp only [hh]; linarith))
  have term : ∀ S : Finset (Fin n), c S ^ 2 / (3 / 4) ^ S.card * ∏ i ∈ univ \ S, (1 - h i / 4) ≤ 64 / 27 * exp (3 / 640 * t ^ 2 - damp p v t / 4) * (10 ^ (S.card - 3) * c S ^ 2) := fun S => by
    by_cases hS : S.card < 3
    · rw [hc.low S hS]; simp
    push Not at hS
    have h1 : ∏ i ∈ univ \ S, (1 - h i / 4) ≤ exp (-(damp p v t / 4)) * r ^ S.card := by
      calc _ ≤ ∏ i ∈ univ \ S, exp (-(h i / 4)) := prod_le_prod₀ (fun i _ => by linarith [(hr i).2.1]) fun i _ => by linarith [add_one_le_exp (-(h i / 4))]
        _ = exp (-(damp p v t / 4)) * ∏ i ∈ S, exp (h i / 4) := by
          rw [← exp_sum, ← exp_sum, ← exp_add]; congr 1
          have := sum_sdiff (subset_univ S) (f := h)
          rw [damp, sum_neg_distrib, ← sum_div, ← sum_div, ← this]; ring
        _ ≤ _ := by
          rw [← prod_const]; gcongr with i; exact hir i
    have h2 : r ^ S.card ≤ exp (3 / 640 * t ^ 2) * (4 / 3) ^ (S.card - 3) := by
      have e : r ^ S.card = r ^ 3 * r ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
      have h3 : r ^ 3 ≤ exp (t ^ 2 / 640) ^ 3 := by gcongr; exact min_le_right _ _
      rw [← exp_natCast_mul] at h3
      rw [e]; refine mul_le_mul (h3.trans (le_of_eq (by congr 1; push_cast; ring))) ?_ (by positivity) (exp_pos _).le
      gcongr; exact (min_le_left _ _).trans exp_quarter
    have h4 : c S ^ 2 / (3 / 4) ^ S.card = c S ^ 2 * (64 / 27 * (4 / 3) ^ (S.card - 3)) := by
      have e : ((3 : ℝ) / 4) ^ S.card = (3 / 4) ^ 3 * (3 / 4) ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
      have e2 : ((4 : ℝ) / 3) ^ (S.card - 3) = ((3 / 4) ^ (S.card - 3))⁻¹ := by rw [← inv_pow]; norm_num
      rw [e, e2]; field_simp; norm_num; ring
    have h5 : ((4 : ℝ) / 3) ^ (S.card - 3) * (4 / 3) ^ (S.card - 3) ≤ 10 ^ (S.card - 3) := by rw [← mul_pow]; gcongr; norm_num
    rw [h4]
    calc _ ≤ c S ^ 2 * (64 / 27 * (4 / 3) ^ (S.card - 3)) * (exp (-(damp p v t / 4)) * (exp (3 / 640 * t ^ 2) * (4 / 3) ^ (S.card - 3))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = 64 / 27 * (exp (3 / 640 * t ^ 2) * exp (-(damp p v t / 4))) * c S ^ 2 * ((4 / 3) ^ (S.card - 3) * (4 / 3) ^ (S.card - 3)) := by ring
      _ ≤ 64 / 27 * (exp (3 / 640 * t ^ 2) * exp (-(damp p v t / 4))) * c S ^ 2 * 10 ^ (S.card - 3) := by gcongr
      _ = _ := by rw [← exp_add, ← sub_eq_add_neg]; ring
  rw [Jc]; refine (sum_le_sum fun S _ => term S).trans ?_
  rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hc.le


end
end Halfspace.Erasure.OP

import Wide.StarErr
import Common.Pieces

/-! # The curvature coefficient: `JA ≤ C e^(-μ/5)`, and its integral against one integral in `b` ((7.4)) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem JA_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) {q C : ℝ} (hq : 0 < q) (hqp : q ≤ 1 - 2 / 5 * p) {c : Finset (Fin n) → ℝ} (hc : ∑ S, (5 / (4 * q)) ^ S.card * c S ^ 2 ≤ C) (t : ℝ) :
    JA (1 / 5) p v c t ≤ C * exp (-(damp p v t / 5)) := by
  set h : Fin n → ℝ := fun i => 1 - |ph p (t * v i)| with hh
  have h1 : ∀ i, 0 ≤ h i ∧ h i ≤ 2 * p := fun i => by
    have a := fc_range hp hp1 (t * v i / √p)
    have e : ph p (t * v i) = fc p (t * v i / √p) := rfl
    have b := neg_one_le_cos (t * v i / √p)
    simp only [hh]; rw [e, abs_of_nonneg (by linarith)]
    refine ⟨by linarith, ?_⟩
    unfold fc; nlinarith
  have h2 : ∀ i, q ≤ 1 - 1 / 5 * h i := fun i => by linarith [(h1 i).2]
  have term : ∀ S : Finset (Fin n), c S ^ 2 / (1 - 1 / 5 : ℝ) ^ S.card * ∏ i ∈ univ \ S, (1 - 1 / 5 * h i) ≤ exp (-(damp p v t / 5)) * ((5 / (4 * q)) ^ S.card * c S ^ 2) := fun S => by
    have a1 : (∏ i ∈ univ \ S, (1 - 1 / 5 * h i)) * q ^ S.card ≤ exp (-(damp p v t / 5)) := by
      calc _ ≤ (∏ i ∈ univ \ S, (1 - 1 / 5 * h i)) * ∏ i ∈ S, (1 - 1 / 5 * h i) := by
            rw [← prod_const]
            exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => hq.le) fun i _ => h2 i) (prod_nonneg fun i _ => hq.le.trans (h2 i))
        _ = ∏ i, (1 - 1 / 5 * h i) := prod_sdiff (subset_univ S)
        _ ≤ ∏ i, exp (-(h i / 5)) := prod_le_prod₀ (fun i _ => hq.le.trans (h2 i)) fun i _ => by linarith [add_one_le_exp (-(h i / 5))]
        _ = _ := by rw [← exp_sum, sum_neg_distrib, ← sum_div, damp]
    have a2 : (5 / (4 * q)) ^ S.card = 1 / ((1 - 1 / 5 : ℝ) ^ S.card * q ^ S.card) := by
      rw [← mul_pow, ← one_div_pow]; congr 1; field_simp; norm_num
    rw [a2]
    have q0 : 0 < q ^ S.card := by positivity
    have r0 : (0 : ℝ) < (1 - 1 / 5) ^ S.card := by norm_num
    rw [← le_div_iff₀ q0] at a1
    calc _ ≤ c S ^ 2 / (1 - 1 / 5 : ℝ) ^ S.card * (exp (-(damp p v t / 5)) / q ^ S.card) := by gcongr
      _ = _ := by field_simp
  rw [JA]; refine (sum_le_sum fun S _ => term S).trans ?_
  rw [← mul_sum, mul_comm]; gcongr

/-- `I(b)`. -/
def II (b : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), km (t / TS b) * exp (-((1 - cos (t * √b)) / b / 5))

theorem J_int (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (pos : ∀ i, 0 ≤ v i) (hb : 0 < B4 v / p) {C : ℝ} (hC : 0 ≤ C) :
    1 / π * ∫ t in Set.Ioi (0 : ℝ), km (t / TS (B4 v / p)) * (C * exp (-(damp p v t / 5))) ≤ C / π * II (B4 v / p) := by
  set b := B4 v / p
  have hT := TS_pos hb
  have hcd := continuous_damp (p := p) v
  have i1 := kmult.scale_integrable hT (g := fun t => C * exp (-(damp p v t / 5))) (by fun_prop)
  have i2 := kmult.scale_integrable hT (g := fun t => exp (-((1 - cos (t * √b)) / b / 5))) (by fun_prop)
  have key := setIntegral_mono_on i1 (i2.const_mul C) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    rcases le_or_gt (TS b) t with ho | ho
    · rw [km_out ((one_le_div hT).2 ho)]; simp
    · have h1 := damp_ge hp (by linarith) hv pos hb ht.le (by rw [TS, lt_div_iff₀ (sqrt_pos.2 hb)] at ho; exact ho.le)
      have h2 := km_nn (t / TS b)
      calc _ = C * (km (t / TS b) * exp (-(damp p v t / 5))) := by ring
        _ ≤ _ := by gcongr
  rw [integral_const_mul] at key
  calc _ ≤ 1 / π * (C * II b) := by gcongr; exact key
    _ = _ := by ring

end
end Halfspace.Erasure.Wide

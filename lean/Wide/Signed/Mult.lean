import Wide.Signed.Eight
import Wide.Signed.CharSp
import Wide.Signed.HI
import Noise.GaussConvolution

/-! # The multiplier in Lemma 4.3

`Wt z = ∫_0^∞ r exp (-r² / 2) cos (z r) dr`; the multiplier of the smoothed sign is `1 - Wt`. It is at most 1 in absolute value and nonpositive from 1.5 on. -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Filter Topology Halfspace.Erasure.Scalar
noncomputable section

def Wt (z : ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * cos (z * r)
def Dt (z : ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), exp (-r ^ 2 / 2) * sin (z * r)

theorem mass_int : IntegrableOn (fun r : ℝ => r * exp (-r ^ 2 / 2)) (Set.Ioi 0) := by simpa only [pow_one] using mom_int 1

theorem mass : ∫ r in Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) = 1 := by have := Mo1.2; simpa only [Mo, pow_one] using this

theorem Wt_int (z : ℝ) : IntegrableOn (fun r : ℝ => r * exp (-r ^ 2 / 2) * cos (z * r)) (Set.Ioi 0) :=
  mass_int.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r => by rw [norm_eq_abs]; exact abs_cos_le_one _)

theorem Dt_int (z : ℝ) : IntegrableOn (fun r : ℝ => exp (-r ^ 2 / 2) * sin (z * r)) (Set.Ioi 0) :=
  gauss_integrable.integrableOn.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r => by rw [norm_eq_abs]; exact abs_sin_le_one _)

theorem abs_Wt_le (z : ℝ) : |Wt z| ≤ 1 := by
  rw [← mass, Wt, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le mass_int ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 0 < r)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem Dt_deriv (z : ℝ) : HasDerivAt Dt (Wt z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.univ)
    (F := fun z r => exp (-r ^ 2 / 2) * sin (z * r)) (F' := fun z r => r * exp (-r ^ 2 / 2) * cos (z * r)) (x₀ := z)
    (bound := fun r => r * exp (-r ^ 2 / 2)) univ_mem
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (Dt_int z)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 0 < r) z _
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    mass_int
    (Eventually.of_forall fun r z _ => by
      have h1 : HasDerivAt (fun z => sin (z * r)) (cos (z * r) * r) z := by simpa using ((hasDerivAt_id z).mul_const r).sin
      exact (h1.const_mul _).congr_deriv (by ring))
  exact h.2

theorem Wt_eq (z : ℝ) : Wt z = 1 - z * Dt z := by
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun r => -(exp (-r ^ 2 / 2) * cos (z * r))) (r * exp (-r ^ 2 / 2) * cos (z * r) + z * (exp (-r ^ 2 / 2) * sin (z * r))) r := fun r _ => by
    have h1 : HasDerivAt (fun r => cos (z * r)) (-sin (z * r) * z) r := by simpa using ((hasDerivAt_id r).const_mul z).cos
    exact ((gauss_deriv' r).mul h1).neg.congr_deriv (by ring)
  have hl : Tendsto (fun r => -(exp (-r ^ 2 / 2) * cos (z * r))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r => exp (-r ^ 2 / 2)) (fun r => ?_) ?_
    · rw [norm_neg, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    · have := pow_exp_tendsto 0 (c := 1 / 2) (by norm_num)
      refine this.congr fun r => ?_
      rw [pow_zero, one_mul]; congr 1; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) hd ((Wt_int z).add ((Dt_int z).const_mul z)) hl
  rw [integral_add (Wt_int z) ((Dt_int z).const_mul z), integral_const_mul] at h
  change Wt z + z * Dt z = _ at h
  simp at h; linarith

theorem continuous_Wt : Continuous Wt := by
  have h : Continuous Dt := continuous_iff_continuousAt.2 fun z => (Dt_deriv z).continuousAt
  rw [show Wt = fun z => 1 - z * Dt z from funext Wt_eq]; fun_prop

theorem Dt_start : 2 / 3 ≤ Dt 1.5 := by
  have h := (((Mo1.mul 1.5).sub (Mo3.mul (1.5 ^ 3 / 6))).add ((Mo5.mul (1.5 ^ 5 / 120)).sub (Mo7.mul (1.5 ^ 7 / 5040)))).le ⟨Dt_int 1.5, rfl⟩ fun r hr => by
    have := mul_le_mul_of_nonneg_left (sin_low7 (by positivity : 0 ≤ 1.5 * r)) (exp_pos (-r ^ 2 / 2)).le
    refine le_trans (le_of_eq ?_) this; simp only [Mo]; ring
  change _ ≤ Dt 1.5 at h
  norm_num at h ⊢; linarith

/-- The multiplier is at least 1 from 1.5 on. -/
theorem Wt_nonpos {z : ℝ} (hz : 1.5 ≤ z) : Wt z ≤ 0 := by
  have hd : ∀ x ∈ Set.Ici (1.5 : ℝ), HasDerivAt (fun x => exp (x ^ 2 / 2) * (Dt x - 1 / x)) (exp (x ^ 2 / 2) / x ^ 2) x := fun x hx => by
    have hx : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.1 hx)
    have h1 : HasDerivAt (fun x : ℝ => exp (x ^ 2 / 2)) (x * exp (x ^ 2 / 2)) x := by
      refine (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv ?_
      push_cast; ring
    have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by simpa using hasDerivAt_inv hx.ne'
    have h3 : HasDerivAt (fun x => Dt x - 1 / x) (Wt x - -(1 / x ^ 2)) x := (Dt_deriv x).sub h2
    refine (h1.mul h3).congr_deriv ?_
    rw [Wt_eq]; field_simp; ring
  have hm : MonotoneOn (fun x => exp (x ^ 2 / 2) * (Dt x - 1 / x)) (Set.Ici (1.5 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]; positivity
  have h := hm (Set.mem_Ici.2 le_rfl) hz hz
  have h1 : 0 ≤ exp ((1.5 : ℝ) ^ 2 / 2) * (Dt 1.5 - 1 / 1.5) := mul_nonneg (exp_pos _).le (by have := Dt_start; norm_num at this ⊢; linarith)
  have h2 : 0 ≤ Dt z - 1 / z := by
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg (exp_pos (z ^ 2 / 2)) hc
    simp only at h; linarith
  have hz0 : 0 < z := by linarith
  have h3 := mul_nonneg hz0.le h2
  rw [mul_sub, mul_one_div_cancel hz0.ne'] at h3
  rw [Wt_eq]; linarith

/-! ## The smoothed sign as an integral -/

theorem tent_mass {x : ℝ} (hx : 0 ≤ x) : ∫ r in Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * tent x r = x - Q1 x / k0 := by
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * tent x r = (Set.Iic x).indicator (fun r => r * exp (-r ^ 2 / 2) * (x - r)) r := fun r hr => by
    have hr : (0 : ℝ) < r := hr
    rw [tent, abs_of_pos hr]
    rcases le_total r x with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), max_eq_left (by linarith)]
    · rcases h.eq_or_lt with h' | h'
      · rw [← h']; simp
      · rw [Set.indicator_of_notMem (by simpa using h'), max_eq_right (by linarith), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hx]
  have hc : ∀ r : ℝ, HasDerivAt (fun r => -(exp (-r ^ 2 / 2) * (x - r))) (r * exp (-r ^ 2 / 2) * (x - r) + exp (-r ^ 2 / 2)) r := fun r =>
    ((gauss_deriv' r).mul ((hasDerivAt_id r).const_sub x)).neg.congr_deriv (by simp only [id]; ring)
  have i1 : IntervalIntegrable (fun r => r * exp (-r ^ 2 / 2) * (x - r)) volume 0 x := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun r : ℝ => exp (-r ^ 2 / 2)) volume 0 x := Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun r _ => hc r) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at h
  have h2 := Q1_primitive x
  simp only [Noise.phi, intervalIntegral.integral_const_mul] at h2
  have := k0_pos
  have h3 : Q1 x / k0 = ∫ r in (0 : ℝ)..x, exp (-r ^ 2 / 2) := by rw [h2]; field_simp
  rw [h3]; simp at h; linarith

/-- The smoothed sign with the multiplier `1 - Wt`. -/
theorem Q1_mult {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (fun t => (1 - cos (t * x)) / t ^ 2 * (1 - Wt t)) (Set.Ioi 0) ∧
    Q1 x = k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * (1 - Wt t)) := by
  have i0 := one_sub_cos_integrable x
  have i1 : IntegrableOn (fun t => (1 - cos (t * x)) / t ^ 2 * Wt t) (Set.Ioi 0) :=
    i0.mul_bdd (c := 1) continuous_Wt.aestronglyMeasurable (Eventually.of_forall fun r => by rw [norm_eq_abs]; exact abs_Wt_le _)
  have i2 : IntegrableOn (fun t => (1 - cos (t * x)) / t ^ 2 * (1 - Wt t)) (Set.Ioi 0) := (Integrable.sub i0 i1).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  refine ⟨i2, ?_⟩
  -- exchange of the two integrals
  have hint : Integrable (Function.uncurry fun t r : ℝ => (1 - cos (t * x)) / t ^ 2 * (r * exp (-r ^ 2 / 2)) * cos (t * r)) ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
    (Integrable.mul_prod i0 mass_int).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r => by rw [norm_eq_abs]; exact abs_cos_le_one _)
  have sw := integral_integral_swap hint
  have e1 : ∀ t : ℝ, ∫ r in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * (r * exp (-r ^ 2 / 2)) * cos (t * r) = (1 - cos (t * x)) / t ^ 2 * Wt t := fun t => by
    rw [Wt, ← integral_const_mul]; congr 1; funext r; ring
  have e2 : ∀ r : ℝ, 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * (r * exp (-r ^ 2 / 2)) * cos (t * r) = r * exp (-r ^ 2 / 2) * tent x r := fun r => by
    rw [(tent_eq hx r).2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]; congr 1; funext t; rw [mul_comm x t, mul_comm r t]; ring
  simp only [e1] at sw
  have h1 : 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * Wt t = x - Q1 x / k0 := by
    rw [sw, ← integral_const_mul]; simp only [e2]; exact tent_mass hx
  have h2 := abs_eq_int x
  rw [abs_of_nonneg hx] at h2
  have h3 : ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * (1 - Wt t) = (∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2) - ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * x)) / t ^ 2 * Wt t := by
    rw [← integral_sub i0 i1]; congr 1; funext t; ring
  have := k0_pos.ne'
  rw [h3, mul_sub, h1, ← h2]; field_simp; ring

end
end Halfspace.Erasure.Wide

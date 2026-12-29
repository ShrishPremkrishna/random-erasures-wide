import Noise.GaussBasics

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

open Polynomial

def gp : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => derivative (gp n) - X * gp n

def gd (n : ℕ) (x : ℝ) := (gp n).eval x * phi x

lemma gd_int (n : ℕ) : Integrable (gd n) := by
  unfold gd
  induction gp n using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul]
    exact hp.add hq
  | monomial k a =>
    simp only [eval_monomial, mul_assoc]
    exact (phi_pow_int k).const_mul a

lemma gd_deriv (n : ℕ) (x : ℝ) : HasDerivAt (gd n) (gd (n + 1) x) x := by
  refine (((gp n).hasDerivAt x).mul (phi_deriv x)).congr_deriv ?_
  rw [gd, gp, eval_sub, eval_mul, eval_X]
  ring

lemma gd_bound (n : ℕ) (x : ℝ) : |gd n x| ≤ ∫ y : ℝ, |gd (n + 1) y| := by
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun z _ => gd_deriv n z) (gd_int (n + 1)).integrableOn (gd_int n).integrableOn
  have he := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun z _ => gd_deriv n z) (gd_int (n + 1)).integrableOn ht
  rw [sub_zero] at he
  rw [← he]
  exact (abs_integral_le_integral_abs).trans (setIntegral_le_integral
    (gd_int (n + 1)).abs (Eventually.of_forall fun _ => abs_nonneg _))

@[simp] lemma gd_zero (x : ℝ) : gd 0 x = phi x := by simp [gd, gp]
lemma gd_one (x : ℝ) : gd 1 x = -x * phi x := by simp [gd, gp]
lemma gd_two (x : ℝ) : gd 2 x = (x ^ 2 - 1) * phi x := by
  simp [gd, gp]; left; ring
lemma gd_three (x : ℝ) : gd 3 x = (3 * x - x ^ 3) * phi x := by
  simp [gd, gp]; left; ring
lemma gd_four (x : ℝ) : gd 4 x = He4 x * phi x := by
  simp [gd, gp, He4]; left; ring

lemma H_deriv (v s x : ℝ) :
    HasDerivAt (H v s) (2 * slope v * phi ((v * x - s) / √(1 - v ^ 2))) x := by
  have hd := (((hasDerivAt_id' x).const_mul v).sub_const s).div_const (√(1 - v ^ 2))
  refine ((Q1_deriv_phi _).comp x hd).congr_deriv ?_
  unfold slope
  ring

@[fun_prop] lemma H_cont (v s : ℝ) : Continuous (H v s) :=
  continuous_iff_continuousAt.2 fun x => (H_deriv v s x).continuousAt

lemma H_bound (v s x : ℝ) : |H v s x| ≤ 1 := Q1_bound _

lemma H_jet (v s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n (H v s))
      (2 * slope v ^ (n + 1) * gd n ((v * x - s) / √(1 - v ^ 2))) x := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero, zero_add, pow_one, gd_zero] using H_deriv v s x
  | succ n ih =>
    rw [iteratedDeriv_succ, show deriv (iteratedDeriv n (H v s)) =
      fun z => 2 * slope v ^ (n + 1) * gd n ((v * z - s) / √(1 - v ^ 2)) from
      funext fun z => (ih z).deriv]
    have hd := (((hasDerivAt_id' x).const_mul v).sub_const s).div_const (√(1 - v ^ 2))
    refine (((gd_deriv n _).comp x hd).const_mul _).congr_deriv ?_
    unfold slope
    ring

lemma H_iter (v s : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (H v s) x =
      2 * slope v ^ (n + 1) * gd n ((v * x - s) / √(1 - v ^ 2)) := by
  rw [iteratedDeriv_succ]
  exact (H_jet v s n x).deriv

lemma H_iter_deriv (v s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n (H v s)) (iteratedDeriv (n + 1) (H v s) x) x := by
  rw [H_iter]
  exact H_jet _ _ _ _

theorem gauss_derivatives : GaussDerivatives := by
  intro R hR hR'
  let c := fun n : ℕ => 2 * (∫ y : ℝ, |gd (n + 1) y|) / √(1 - R) ^ (n + 1)
  have hc (n : ℕ) : 0 ≤ c n := by
    unfold c
    have hi : 0 ≤ ∫ y : ℝ, |gd (n + 1) y| := integral_nonneg fun _ => abs_nonneg _
    positivity
  let C := ∑ n ∈ Finset.range 7, c n
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ => hc n
  refine ⟨C + 1, by positivity, ?_⟩
  intro v hv hv' s x
  refine ⟨H_bound v s x, ?_⟩
  rintro (_ | n) hj hj'
  · omega
  refine ⟨H_iter_deriv _ _ _ _, ?_⟩
  have hn : c n ≤ C := Finset.single_le_sum (f := c) (fun i _ => hc i)
    (Finset.mem_range.mpr (by omega : n < 7))
  have hv2 : v ^ 2 ≤ R := (sq_le_sq₀ hv (sqrt_nonneg _)).2 hv' |>.trans_eq (sq_sqrt hR.le)
  have hp := sub_pos.2 hR'
  have hs : 0 < √(1 - R) := sqrt_pos.2 hp
  have hs' : √(1 - R) ≤ √(1 - v ^ 2) := sqrt_le_sqrt (by linarith)
  have hd : 0 ≤ slope v := div_nonneg hv (sqrt_nonneg _)
  rw [H_iter, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * slope v ^ (n + 1))]
  calc
    _ ≤ 2 * (v / √(1 - R)) ^ (n + 1) * (∫ y : ℝ, |gd (n + 1) y|) := by
      unfold slope
      gcongr
      exact gd_bound _ _
    _ = c n * v ^ (n + 1) := by unfold c; rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end Halfspace.Noise

import Noise.SteinBase

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma Eg_pow_succ (n : ℕ) :
    Eg (fun x => x ^ (n + 2)) = (n + 1) * Eg (fun x => x ^ n) := by
  have hd (x : ℝ) : HasDerivAt (fun y => y ^ (n + 1) * phi y)
      (((n : ℝ) + 1) * (x ^ n * phi x) - x ^ (n + 2) * phi x) x := by
    refine ((hasDerivAt_pow (n + 1) x).mul (phi_deriv x)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ x (n + 1)]
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((phi_pow_int n).const_mul _).sub (phi_pow_int (n + 2))) (phi_pow_int _)
  rw [integral_sub ((phi_pow_int n).const_mul _) (phi_pow_int _), integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

lemma Eg_one : Eg (fun _ => 1) = 1 := by simp [Eg, phi_total]

lemma Eg_pow_two : Eg (fun x => x ^ 2) = 1 := by
  simpa only [zero_add, pow_zero, Nat.cast_zero, one_mul, Eg_one] using Eg_pow_succ 0

lemma Eg_pow_four : Eg (fun x => x ^ 4) = 3 := by
  have h := Eg_pow_succ 2
  rw [Eg_pow_two] at h
  norm_num at h
  exact h

lemma Eg_pow_six : Eg (fun x => x ^ 6) = 15 := by
  have h := Eg_pow_succ 4
  rw [Eg_pow_four] at h
  norm_num at h
  exact h

lemma Eg_pow_eight : Eg (fun x => x ^ 8) = 105 := by
  have h := Eg_pow_succ 6
  rw [Eg_pow_six] at h
  norm_num at h
  exact h

lemma Q1_deriv_phi (s : ℝ) : HasDerivAt Q1 (2 * phi s) s := by
  refine (Q1_deriv s).congr_deriv ?_
  unfold phi
  ring

@[fun_prop] lemma Q1_cont : Continuous Q1 :=
  continuous_iff_continuousAt.2 fun s => (Q1_deriv s).continuousAt

lemma Q1_primitive (s : ℝ) : Q1 s = 2 * ∫ x in (0 : ℝ)..s, phi x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
    (f := Q1) (f' := fun x => 2 * phi x) (fun x _ => Q1_deriv_phi x)
    ((continuous_const.mul phi_cont).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, Q1_zero, sub_zero] at h
  exact h.symm

@[simp] lemma Q1_odd (x : ℝ) : Q1 (-x) = -Q1 x := by
  simp only [Q1, mul_neg, sin_neg, neg_div, neg_mul, integral_neg]

lemma Q1_strictMono : StrictMono Q1 := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Q1_deriv_phi x).deriv]
  exact mul_pos two_pos (phi_pos _)

lemma Q1_bound (x : ℝ) : |Q1 x| ≤ 1 := by
  have he : |Q1 x| = Q1 |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (show 0 ≤ Q1 x by
        simpa only [Q1_zero] using Q1_strictMono.monotone hx)]
    · rw [abs_of_nonpos hx, Q1_odd, abs_of_nonpos (show Q1 x ≤ 0 by
        simpa only [Q1_zero] using Q1_strictMono.monotone hx)]
  rw [he, Q1_primitive, intervalIntegral.integral_of_le (abs_nonneg _)]
  have h : (∫ y in Ioc (0 : ℝ) |x|, phi y) ≤ ∫ y in Ioi (0 : ℝ), phi y :=
    setIntegral_mono_set phi_int.integrableOn (Eventually.of_forall fun y => (phi_pos y).le)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  linarith [phi_half]

theorem gauss_basics : GaussBasics :=
  ⟨Eg_one, Eg_abs, Eg_pow_two, Eg_pow_four, Eg_pow_six, Eg_pow_eight, Eg_neg_arg, Q1_primitive,
    fun _ _ hc hd => gparts_tail hc.continuousAt hd⟩

end
end Halfspace.Noise

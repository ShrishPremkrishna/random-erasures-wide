import Wide.PertFreq
import Common.Lemma1

/-! # Lemma 3.1 with abstract majorants of the coefficient (Section 5) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem sin_div_integrable (u L : ℝ) : IntegrableOn (fun t => sin (t * u) / t) (Set.Ioc 0 L) := by
  refine (integrableOn_const (C := |u|) (by simp)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have h0 : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  exact abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos h0, mul_comm])

theorem sL_eq {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : sL L u = 2 / π * ∫ t in Set.Ioc 0 L, sin (t * u) / t := by
  rw [sL, intervalIntegral.integral_of_le hL]

/-- The terms without `W` and `R`, for one value of `U`. -/
theorem low_terms {L : ℝ} (hL : 0 < L) (u : ℝ) :
    (2 / π * ∫ t in Set.Ioc 0 L, (1 - cos (t * u)) / t ^ 2) - u * sL L u = 2 / π * ((cos (L * u) - 1) / L) := by
  have i1 : IntegrableOn (fun t => (1 - cos (t * u)) / t ^ 2) (Set.Ioc 0 L) := (one_sub_cos_integrable u).mono_set Set.Ioc_subset_Ioi_self
  have i2 := (sin_div_integrable u L).const_mul u
  have h : ∫ t in (0 : ℝ)..L, ((1 - cos (t * u)) / t ^ 2 - u * (sin (t * u) / t)) = (cos (L * u) - 1) / L - (cos (0 * u) - 1) / 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le (f := fun t => (cos (t * u) - 1) / t) ?_ (fun t ht => ?_) ?_
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        refine ContinuousAt.continuousWithinAt ?_
        rw [ContinuousAt, div_zero]
        refine squeeze_zero_norm (a := fun t => u ^ 2 / 2 * |t|) (fun t => ?_) (by
          have : Continuous fun t : ℝ => u ^ 2 / 2 * |t| := by fun_prop
          simpa using this.tendsto 0)
        rw [Real.norm_eq_abs, abs_div]
        rcases eq_or_ne t 0 with h | h
        · simp [h]
        have h1 := one_sub_sq_div_two_le_cos (x := t * u)
        have h2 := cos_le_one (t * u)
        rw [div_le_iff₀ (abs_pos.2 h), abs_of_nonpos (by linarith)]
        calc _ ≤ (t * u) ^ 2 / 2 := by linarith
          _ = u ^ 2 / 2 * |t| * |t| := by rw [mul_assoc, abs_mul_abs_self]; ring
      · exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h.ne'))
    · have h0 : t ≠ 0 := ht.1.ne'
      have h1 : HasDerivAt (fun t => cos (t * u) - 1) (-sin (t * u) * (1 * u)) t := ((hasDerivAt_id t).mul_const u).cos.sub_const 1
      refine (h1.div (hasDerivAt_id t) h0).congr_deriv ?_
      simp only [id]; field_simp; ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]; exact i1.sub i2
  rw [intervalIntegral.integral_of_le hL.le, integral_sub i1 i2, integral_const_mul, div_zero, sub_zero] at h
  rw [sL_eq hL.le, ← h]; ring

theorem Ex_integral_Ioc {L : ℝ} {f : Cube n → ℝ → ℝ} (h : ∀ x, IntegrableOn (f x) (Set.Ioc 0 L)) :
    IntegrableOn (fun t => Ex fun x => f x t) (Set.Ioc 0 L) ∧ (Ex fun x => ∫ t in Set.Ioc 0 L, f x t) = ∫ t in Set.Ioc 0 L, Ex fun x => f x t := by
  constructor
  · exact (integrable_finsetSum _ fun x _ => h x).div_const _
  · simp only [Ex]; rw [integral_div, integral_finsetSum _ fun x _ => h x]

theorem Ex_one : (Ex fun _ : Cube n => (1 : ℝ)) = 1 := by simp [Ex]

theorem phi_abs_one (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (t : ℝ) : |phi p v t| ≤ 1 := by
  rw [OP.phi, abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by linarith [(ph_range hp hp1 (t * v i)).1]

/-- The tail after the change of variables. -/
theorem high_int {L : ℝ} (hL : 0 < L) (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 + phi p v (2 * √p * t)) / t ^ 2) (Set.Ioi L) ∧
    ∫ t in Set.Ioi L, (1 + phi p v (2 * √p * t)) / t ^ 2 = 1 / L + 2 * √p * ∫ t in Set.Ioi (2 * √p * L), phi p v t / t ^ 2 := by
  have i0 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi L) := integrableOn_Ioi_rpow_of_lt (by norm_num) hL
  have e0 : ∫ t in Set.Ioi L, t ^ (-2 : ℝ) = 1 / L := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hL]; norm_num [rpow_neg_one]
  have c : ∀ t ∈ Set.Ioi L, t ^ (-2 : ℝ) = 1 / t ^ 2 := fun t ht => by
    rw [rpow_neg (hL.trans ht).le, one_div]; norm_num
  have i1 : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ioi L) := i0.congr_fun c measurableSet_Ioi
  have e1 : ∫ t in Set.Ioi L, 1 / t ^ 2 = 1 / L := by rw [← e0]; exact (setIntegral_congr_fun measurableSet_Ioi c).symm
  have hd : 0 < 2 * √p := by have := sqrt_pos.2 hp; positivity
  have i2 : IntegrableOn (fun t => phi p v (2 * √p * t) / t ^ 2) (Set.Ioi L) := by
    refine i1.mono' (Measurable.aestronglyMeasurable (by unfold OP.phi ph; fun_prop)) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]; gcongr; exact phi_abs_one hp hp1 v _
  have h := integral_comp_mul_left_Ioi (fun t => phi p v t / t ^ 2) L hd
  have e2 : ∫ t in Set.Ioi L, phi p v (2 * √p * t) / t ^ 2 = 2 * √p * ∫ t in Set.Ioi (2 * √p * L), phi p v t / t ^ 2 := by
    have : ∀ t : ℝ, phi p v (2 * √p * t) / t ^ 2 = (2 * √p) ^ 2 * (phi p v (2 * √p * t) / (2 * √p * t) ^ 2) := fun t => by
      rw [mul_pow (2 * √p) t]; field_simp
    simp only [this]
    rw [integral_const_mul, h, smul_eq_mul]; field_simp
  refine ⟨(i1.add i2).congr_fun (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi, ?_⟩
  rw [← e1, ← e2, ← integral_add i1 i2]; congr 1; funext t; ring

end
end Halfspace.Erasure.Wide

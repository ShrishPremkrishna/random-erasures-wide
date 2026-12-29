import Wide.Delta
import Wide.PertInt
import Wide.Signed.SmoothH

/-! # The cutoff error, `Cut`: (3.6)

With `q(u) = rn u / u` the error is `K (E q(U) ∫_L^∞ cos (t U) / t² - E q(U) cos (L U) / L)`. The first term is at most `K σ² E|U| / (3 L²)` by parts; the second is exponentially small, since `q` is a mixture of Gaussians. -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Filter Topology
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem inv_int {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 2 ≤ k) : IntegrableOn (fun t : ℝ => (t ^ k)⁻¹) (Set.Ioi L) := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := integrableOn_Ioi_rpow_of_lt (a := -(k : ℝ)) (by linarith) hL
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans hL ht
  change t ^ (-(k : ℝ)) = (t ^ k)⁻¹
  rw [rpow_neg ht0.le, rpow_natCast]

theorem inv_two {L : ℝ} (hL : 0 < L) : ∫ t in Set.Ioi L, (t ^ 2)⁻¹ = 1 / L := by
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hL
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one] at h
  have h5 : ∀ t ∈ Set.Ioi L, (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := fun t ht => by
    have ht0 : (0 : ℝ) < t := lt_trans hL ht
    rw [rpow_neg ht0.le, rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi h5, h]; field_simp

theorem inv_three {L : ℝ} (hL : 0 < L) : ∫ t in Set.Ioi L, (t ^ 3)⁻¹ = 1 / (2 * L ^ 2) := by
  have h := integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hL
  rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, rpow_neg hL.le, rpow_two] at h
  have h5 : ∀ t ∈ Set.Ioi L, (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := fun t ht => by
    have ht0 : (0 : ℝ) < t := lt_trans hL ht
    rw [rpow_neg ht0.le, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi h5, h]; field_simp

/-- The tail of the cosine integral. -/
theorem cos_tail {L u : ℝ} (hL : 0 < L) (hu : u ≠ 0) : |∫ t in Set.Ioi L, cos (t * u) / t ^ 2| ≤ 2 / (|u| * L ^ 2) := by
  have hu' := abs_pos.2 hu
  have pw : ∀ k : ℕ, 2 ≤ k → IntegrableOn (fun t : ℝ => (t ^ k)⁻¹) (Set.Ioi L) := fun k hk => inv_int hL hk
  have i1 : IntegrableOn (fun t => cos (t * u) / t ^ 2) (Set.Ioi L) := by
    refine (pw 2 le_rfl).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)
  have i3 : IntegrableOn (fun t => sin (t * u) / t ^ 3) (Set.Ioi L) := by
    have h3 := pw 3 (by norm_num)
    refine h3.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h0 : (0 : ℝ) < t := lt_trans hL ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 3), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)
  have i2 : IntegrableOn (fun t => 2 / u * (sin (t * u) / t ^ 3)) (Set.Ioi L) := Integrable.const_mul i3 _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => sin (t * u) / (u * t ^ 2)) (f' := fun t => cos (t * u) / t ^ 2 - 2 / u * (sin (t * u) / t ^ 3)) (a := L) (m := 0)
    (fun t ht => by
      have h0 : t ≠ 0 := (hL.trans_le ht).ne'
      have h1 : HasDerivAt (fun t => sin (t * u)) (cos (t * u) * (1 * u)) t := ((hasDerivAt_id t).mul_const u).sin
      refine (h1.div ((hasDerivAt_pow 2 t).const_mul u) (by positivity)).congr_deriv ?_
      push_cast; field_simp)
    (i1.sub i2) (by
      have t1 : Tendsto (fun t : ℝ => 1 / |u| * (t ^ 2)⁻¹) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))).const_mul (1 / |u|)
        simpa using this
      refine squeeze_zero_norm (fun t => ?_) t1
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t)]
      calc _ ≤ 1 / (|u| * t ^ 2) := by gcongr; exact abs_sin_le_one _
        _ = _ := by rw [one_div, one_div, mul_inv])
  rw [integral_sub i1 i2, integral_const_mul] at h
  have h3 : |∫ t in Set.Ioi L, sin (t * u) / t ^ 3| ≤ 1 / (2 * L ^ 2) := by
    have e := inv_three hL
    rw [← e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (pw 3 (by norm_num)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have : (0 : ℝ) < t := lt_trans hL ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos this 3), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)
  have h6 : ∫ t in Set.Ioi L, cos (t * u) / t ^ 2 = 2 / u * (∫ t in Set.Ioi L, sin (t * u) / t ^ 3) - sin (L * u) / (u * L ^ 2) := by linarith
  rw [h6]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div, abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg L)]
  calc _ ≤ 2 / |u| * (1 / (2 * L ^ 2)) + 1 / (|u| * L ^ 2) := by gcongr; exact abs_sin_le_one _
    _ = _ := by field_simp; norm_num

/-- `u s_L(u) - |u|`. -/
theorem sL_sub {L : ℝ} (hL : 0 < L) (u : ℝ) : u * sL L u - |u| = 2 / π * ((∫ t in Set.Ioi L, cos (t * u) / t ^ 2) - cos (L * u) / L) := by
  have h := low_terms hL u
  have i := one_sub_cos_integrable u
  have s : ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * u)) / t ^ 2 = (∫ t in Set.Ioc 0 L, (1 - cos (t * u)) / t ^ 2) + ∫ t in Set.Ioi L, (1 - cos (t * u)) / t ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hL.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set Set.Ioc_subset_Ioi_self) (i.mono_set (Set.Ioi_subset_Ioi hL.le))
  have i0 := inv_int hL (k := 2) le_rfl
  have e0 := inv_two hL
  have e : ∫ t in Set.Ioi L, cos (t * u) / t ^ 2 = 1 / L - ∫ t in Set.Ioi L, (1 - cos (t * u)) / t ^ 2 := by
    rw [← e0, ← integral_sub i0 (i.mono_set (Set.Ioi_subset_Ioi hL.le))]; congr 1; funext t; ring
  rw [abs_eq_int u, s, e]
  linear_combination -h

/-- `q(u) = 1 - ∫_0^1 exp (-a r² u² / 2) dr`. -/
def qn (p u : ℝ) : ℝ := 1 - ∫ r in (0 : ℝ)..1, exp (-(p / (1 - p) * r ^ 2 * u ^ 2 / 2))

theorem rn_eq (p u : ℝ) : rn p u = u * qn p u := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => exp (-(p / (1 - p) * s ^ 2 / 2))) u
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have e : ∫ r in (0 : ℝ)..1, exp (-(p / (1 - p) * (u * r) ^ 2 / 2)) = ∫ r in (0 : ℝ)..1, exp (-(p / (1 - p) * r ^ 2 * u ^ 2 / 2)) :=
    intervalIntegral.integral_congr fun r _ => by
      rw [show p / (1 - p) * (u * r) ^ 2 / 2 = p / (1 - p) * r ^ 2 * u ^ 2 / 2 by ring]
  rw [rn, hn, ← h, e, qn]; ring

theorem qn_bound (h0 : 0 ≤ p / (1 - p)) (u : ℝ) : 0 ≤ qn p u ∧ qn p u ≤ p / (1 - p) * u ^ 2 / 6 := by
  have i : IntervalIntegrable (fun r : ℝ => exp (-(p / (1 - p) * r ^ 2 * u ^ 2 / 2))) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · have := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one i (intervalIntegrable_const (c := (1 : ℝ))) fun r _ => exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [qn]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this; linarith
  · have := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one (f := fun r => 1 - p / (1 - p) * u ^ 2 / 2 * r ^ 2) (Continuous.intervalIntegrable (by fun_prop) _ _) i fun r _ => by
      have := add_one_le_exp (-(p / (1 - p) * r ^ 2 * u ^ 2 / 2)); linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_pow] at this
    norm_num at this; rw [qn]; linarith

/-- The characteristic function near and far from `L`, against a small Gaussian weight. -/
theorem cosP_shift (hv : ∑ i, v i ^ 2 = 1) {η : ℝ} (hη : η ^ 2 ≤ 0.0527) (w : ℝ) : |cosP v (LB v + η * w)| ≤ exp (-(0.047 * LB v ^ 2)) * exp (w ^ 2 / 4) := by
  obtain ⟨hL, hBL, _⟩ := LB_sq (B4_pos' hv)
  have hB := B4_nonneg v
  set L := LB v
  rw [← exp_add]
  rcases le_or_gt |η * w| (L / 10) with h | h
  · refine (cosP_le hv _).trans (exp_le_exp.2 ?_)
    obtain ⟨h1, h2⟩ := abs_le.1 h
    set t := L + η * w
    have a : (0.9 * L) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have b : t ^ 2 ≤ (1.1 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have c : B4 v * t ^ 2 ≤ 3.5 := (mul_le_mul_of_nonneg_left b hB).trans (by nlinarith)
    have d := mul_le_mul_of_nonneg_right c (sq_nonneg t)
    have : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith
  · have h1 : (0.1 * L) ^ 2 ≤ |η * w| ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [sq_abs, mul_pow η w] at h1
    rw [show (0.1 * L) ^ 2 = 0.01 * L ^ 2 by ring] at h1
    have h2 := mul_le_mul_of_nonneg_right hη (sq_nonneg w)
    rw [← cosP_mean]
    refine (abs_Ex_le _).trans ((Ex_mono fun x => abs_cos_le_one _).trans ?_)
    rw [Ex_one]; exact one_le_exp (by linarith [sq_nonneg L])

/-- A Gaussian factor does not spoil the smallness at `L`. -/
theorem gauss_cos_small (hv : ∑ i, v i ^ 2 = 1) {η : ℝ} (hη : η ^ 2 ≤ 0.0527) :
    |Ex fun x => exp (-(η * lin v x) ^ 2 / 2) * cos (LB v * lin v x)| ≤ 1.5 * exp (-(0.047 * LB v ^ 2)) := by
  set L := LB v
  set E := exp (-(0.047 * L ^ 2))
  have hφ : ∀ w : ℝ, 0 ≤ Noise.phi w := fun w => by have := k0_pos; unfold Noise.phi; positivity
  have ic : ∀ s : ℝ, Integrable fun w : ℝ => cos (s * |w|) * Noise.phi w := fun s => by
    have g : Integrable fun w : ℝ => Noise.phi w := by
      have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (k0 / 2)
      refine this.congr (Eventually.of_forall fun w => ?_); simp only [Noise.phi]; congr 2; ring
    exact g.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have e1 : (Ex fun x => exp (-(η * lin v x) ^ 2 / 2) * cos (L * lin v x)) = ∫ w : ℝ, (cosP v (L + η * |w|) + cosP v (L + -η * |w|)) / 2 * Noise.phi w := by
    have e2 : ∀ x : Cube n, exp (-(η * lin v x) ^ 2 / 2) * cos (L * lin v x) = ∫ w : ℝ, cos (η * lin v x * |w|) * Noise.phi w * cos (L * lin v x) := fun x => by
      rw [integral_mul_const, Eg_cos]
    simp only [e2]
    simp only [Ex]
    rw [← integral_finsetSum _ fun x _ => (ic _).mul_const _, ← integral_div]
    congr 1; funext w
    have e3 : (cosP v (L + η * |w|) + cosP v (L + -η * |w|)) / 2 = Ex fun x => cos (η * lin v x * |w|) * cos (L * lin v x) := by
      rw [← cosP_mean, ← cosP_mean, ← Ex_add, ← Ex_div]
      refine Ex_congr fun x => ?_
      rw [show (L + η * |w|) * lin v x = L * lin v x + η * lin v x * |w| by ring, show (L + -η * |w|) * lin v x = L * lin v x - η * lin v x * |w| by ring, cos_add, cos_sub]; ring
    rw [e3, ← Ex_mul_right, Ex]; congr 1; exact sum_congr rfl fun x _ => by ring
  have ig := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  have e4 : ∀ w : ℝ, exp (w ^ 2 / 4) * Noise.phi w = k0 / 2 * exp (-(1 / 4) * w ^ 2) := fun w => by
    rw [Noise.phi, mul_left_comm, ← exp_add]; congr 2; ring
  have e5 : ∫ w : ℝ, k0 / 2 * exp (-(1 / 4) * w ^ 2) ≤ 1.5 := by
    rw [integral_const_mul, integral_gaussian]
    have h1 : k0 / 2 * √(π / (1 / 4)) = √2 := by
      refine (sq_eq_sq₀ (by have := k0_pos; positivity) (by positivity)).1 ?_
      rw [mul_pow, div_pow, k0_sq, sq_sqrt (by positivity), sq_sqrt (by norm_num)]; field_simp; norm_num
    rw [h1, sqrt_le_left (by norm_num)]; norm_num
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((ig.const_mul (k0 / 2)).const_mul E) (Eventually.of_forall fun w => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ w), ← e4, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hφ w)
    have a := cosP_shift hv hη |w|
    have b := cosP_shift hv (η := -η) (by rw [neg_sq]; exact hη) |w|
    rw [sq_abs] at a b
    change |cosP v (L + η * |w|)| ≤ E * exp (w ^ 2 / 4) at a
    change |cosP v (L + -η * |w|)| ≤ E * exp (w ^ 2 / 4) at b
    rw [abs_div, abs_two]
    linarith [abs_add_le (cosP v (L + η * |w|)) (cosP v (L + -η * |w|))]
  · rw [integral_const_mul, mul_comm]; exact mul_le_mul_of_nonneg_right e5 (exp_pos _).le

end
end Halfspace.Erasure.Wide

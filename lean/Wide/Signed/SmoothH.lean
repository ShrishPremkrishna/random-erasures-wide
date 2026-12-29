import Wide.Signed.Mult
import Common.Lemma1

/-! # The step `Smooth`: Lemma 4.3 -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Filter Topology Halfspace.Erasure.Scalar
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem slope_sqrt (hp : 0 ≤ p) : Noise.slope √p = √p / √(1 - p) := by rw [Noise.slope, sq_sqrt hp]

theorem Q1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Q1 x := by
  have := Q1_strictMono.monotone hx; rwa [Q1_zero] at this

/-- `H(u) = h(σ u) / d`. -/
theorem hn_eq (hp : 0 < p) (hp1 : p < 1) (u : ℝ) : k0 / √(1 - p) * |hn p u| = Q1 (√p / √(1 - p) * |u|) / √p := by
  have hq : 0 < 1 - p := by linarith
  have hd := sqrt_pos.2 hp
  have he := sqrt_pos.2 hq
  set σ := √p / √(1 - p) with hσ
  have hσ0 : 0 < σ := div_pos hd he
  have hσ2 : σ ^ 2 = p / (1 - p) := by rw [hσ, div_pow, sq_sqrt hp.le, sq_sqrt hq.le]
  have h1 : ∀ u, Q1 (σ * u) = k0 * σ * hn p u := fun u => by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := u) (fun x => exp (-x ^ 2 / 2)) hσ0.ne'
    rw [mul_zero, smul_eq_mul] at h
    have h2 := Q1_primitive (σ * u)
    simp only [Noise.phi, intervalIntegral.integral_const_mul] at h2
    have h3 : hn p u = ∫ x in (0 : ℝ)..u, exp (-(σ * x) ^ 2 / 2) := by
      rw [hn]; congr 1; funext x; congr 1; rw [mul_pow, hσ2]; ring
    rw [h2, h3, h]; field_simp
  have h4 : |Q1 (σ * u)| = Q1 (σ * |u|) := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Q1_nonneg (mul_nonneg hσ0.le h))]
    · rw [abs_of_nonpos h, mul_neg, Q1_odd, abs_of_nonpos]
      have := Q1_nonneg (x := σ * -u) (mul_nonneg hσ0.le (by linarith))
      rw [mul_neg, Q1_odd] at this; linarith
  rw [← h4, h1, abs_mul, abs_of_pos (mul_pos k0_pos hσ0), hσ]; field_simp

/-- The Gaussian mean of a cosine. -/
theorem Eg_cos (s : ℝ) : (∫ x : ℝ, cos (s * |x|) * Noise.phi x) = exp (-s ^ 2 / 2) := by
  have h := integral_comp_abs (f := fun x => cos (s * x) * (k0 / 2 * exp (-x ^ 2 / 2)))
  simp only [sq_abs] at h
  simp only [Noise.phi]
  rw [h]
  have h2 : ∀ x : ℝ, cos (s * x) * (k0 / 2 * exp (-x ^ 2 / 2)) = k0 / 2 * (cos (x * s) * exp (-x ^ 2 / 2)) := fun x => by rw [mul_comm s x]; ring
  simp only [h2]
  rw [integral_const_mul, cos_gauss_int]
  have h3 := k0_half
  have h4 := k0_sq
  have h5 : k0 * √(π / 2) = 1 := by
    have : k0 * (k0 * √(π / 2)) = k0 * 1 := by rw [← mul_assoc, ← sq, h4, h3, mul_one]
    exact mul_left_cancel₀ k0_pos.ne' this
  calc _ = k0 * √(π / 2) * exp (-s ^ 2 / 2) := by ring
    _ = _ := by rw [h5, one_mul]

theorem Q1_scaled {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) : IntegrableOn (fun t => (1 - cos (t * (σ * |u|))) / t ^ 2 * (1 - Wt t)) (Set.Ioi 0) ∧
    Q1 (σ * |u|) = k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * (σ * |u|))) / t ^ 2 * (1 - Wt t)) := Q1_mult (mul_nonneg hσ (abs_nonneg u))

/-- The Gaussian mean of the smoothed sign. -/
theorem G_mult (hp : 0 < p) (hp1 : p < 1) : IntegrableOn (fun t => (1 - exp (-(√p / √(1 - p) * t) ^ 2 / 2)) / t ^ 2 * (1 - Wt t)) (Set.Ioi 0) ∧
    G √p = k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-(√p / √(1 - p) * t) ^ 2 / 2)) / t ^ 2 * (1 - Wt t)) := by
  set σ := √p / √(1 - p) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hs : √p < 1 := by rw [sqrt_lt' one_pos]; linarith
  have h0 : G √p = ∫ x : ℝ, Q1 (σ * |x|) * Noise.phi x := by
    have h := sign_arcsin √p (sqrt_nonneg p) hs
    have e : G √p = Noise.G √p := rfl
    rw [e, ← h, signCurve, Eg]
    congr 1; funext x; congr 1
    rw [Noise.H, sub_zero, sub_zero, sq_sqrt hp.le, mul_div_right_comm, ← hσ]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg, Q1_odd, neg_one_mul]
    · simp [h, Q1_zero]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  set F : ℝ → ℝ → ℝ := fun x t => (1 - cos (t * (σ * |x|))) / t ^ 2 * (1 - Wt t) * Noise.phi x with hF
  have ph0 : ∀ x, 0 ≤ Noise.phi x := fun x => by have := k0_pos; unfold Noise.phi; positivity
  have F0 : ∀ x t, 0 ≤ F x t := fun x t => mul_nonneg (mul_nonneg (div_nonneg (by linarith [cos_le_one (t * (σ * |x|))]) (sq_nonneg _)) (by linarith [(abs_le.1 (abs_Wt_le t)).2])) (ph0 x)
  have phi_i : Integrable Noise.phi := by
    have : Integrable fun x : ℝ => k0 / 2 * exp (-x ^ 2 / 2) := gauss_integrable.const_mul _
    exact this
  have e1 : ∀ x, ∫ t in Set.Ioi (0 : ℝ), F x t = 1 / (k0 * (2 / π)) * (Q1 (σ * |x|) * Noise.phi x) := fun x => by
    have := k0_pos; have := pi_pos
    simp only [hF]
    rw [integral_mul_const, (Q1_scaled hσ0 x).2]
    generalize ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * (σ * |x|))) / t ^ 2 * (1 - Wt t) = J
    field_simp
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have hm : Measurable (Function.uncurry F) := by
      have := continuous_Wt.measurable
      have : Measurable Noise.phi := by unfold Noise.phi; fun_prop
      simp only [hF, Function.uncurry_def]; fun_prop
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have := (Q1_scaled hσ0 x).1.mul_const (Noise.phi x)
      exact this
    have h1 : Integrable fun x => 1 / (k0 * (2 / π)) * (Q1 (σ * |x|) * Noise.phi x) :=
      (phi_i.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => by rw [norm_eq_abs]; exact Q1_bound _)).const_mul _
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← e1]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [norm_eq_abs]; exact (abs_of_nonneg (F0 x t)).symm)
  have e2 : ∀ t, ∫ x : ℝ, F x t = (1 - exp (-(σ * t) ^ 2 / 2)) / t ^ 2 * (1 - Wt t) := fun t => by
    have e3 : ∀ x, F x t = (1 - Wt t) / t ^ 2 * (Noise.phi x - cos (t * σ * |x|) * Noise.phi x) := fun x => by simp only [hF]; rw [mul_assoc t σ]; ring
    simp only [e3]
    have i2 : Integrable fun x => cos (t * σ * |x|) * Noise.phi x :=
      phi_i.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => by rw [norm_eq_abs]; exact abs_cos_le_one _)
    rw [integral_const_mul, integral_sub phi_i i2, Eg_cos, mul_comm t σ]
    have : ∫ x, Noise.phi x = 1 := by have := Eg_cos 0; simpa using this
    rw [this]; ring
  have sw := integral_integral_swap (f := F) hint
  simp only [e1, e2] at sw
  rw [integral_const_mul, ← h0] at sw
  constructor
  · have := hint.integral_prod_right
    simp only [Function.uncurry_apply_pair, e2] at this
    exact this
  · rw [← sw]; have := k0_pos; field_simp

/-- The mean of the smoothed sign over the masks. -/
theorem T_mult {σ : ℝ} (hσ : 0 ≤ σ) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 - OP.phi p v (σ * t)) / t ^ 2 * (1 - Wt t)) (Set.Ioi 0) ∧
    (EQ p fun I x => Q1 (σ * |zq p v I x|)) = k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - OP.phi p v (σ * t)) / t ^ 2 * (1 - Wt t)) := by
  have h := EQ_integral (p := p) (f := fun I x t => (1 - cos (t * (σ * |zq p v I x|))) / t ^ 2 * (1 - Wt t)) fun I x => (Q1_scaled hσ (zq p v I x)).1
  have e : ∀ t, (EQ p fun I x => (1 - cos (t * (σ * |zq p v I x|))) / t ^ 2 * (1 - Wt t)) = (1 - OP.phi p v (σ * t)) / t ^ 2 * (1 - Wt t) := fun t => by
    have e1 : ∀ I x, (1 - cos (t * (σ * |zq p v I x|))) / t ^ 2 * (1 - Wt t) = (1 - Wt t) / t ^ 2 * (1 + -1 * cos (σ * t * zq p v I x)) := fun I x => by
      have h1 : cos (t * (σ * |zq p v I x|)) = cos (σ * t * zq p v I x) := by
        rcases abs_choice (zq p v I x) with h | h <;> rw [h]
        · congr 1; ring
        · rw [← cos_neg]; congr 1; ring
      rw [h1]; ring
    rw [EQ_congr e1, EQ_mul_left, EQ_add, EQ_const, EQ_mul_left, ← phi_eq]; ring
  simp only [e] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2, ← EQ_mul_left, ← EQ_mul_left]
  exact EQ_congr fun I x => (Q1_scaled hσ _).2

/-- Lemma 4.3 with the constant `k0 (2 / π) (3/64) p² / ((1 - p)² √p)`. -/
theorem smooth_of {c : Consts} (h : Char c) (h20 : c.p0 ≤ 1 / 20)
    (h4 : ∀ p, 0 < p → p ≤ c.p0 → 0.79789 * 0.63662 * (3 / 64) * (√p / √(1 - p)) ^ 4 ≤ c.c4 * √p) : Smooth c := fun n v p hp hp1 hd => by
  have hq : 0 < 1 - p := by linarith
  have hd0 := sqrt_pos.2 hp
  have he := sqrt_pos.2 hq
  set σ := √p / √(1 - p) with hσ
  have hσ0 : 0 < σ := div_pos hd0 he
  set b := B4 v / p with hb
  have hb0 : 0 ≤ b := div_nonneg (sum_nonneg fun i _ => by positivity) hp.le
  obtain ⟨i1, e1⟩ := T_mult (p := p) hσ0.le v
  obtain ⟨i2, e2⟩ := G_mult hp (by linarith)
  rw [← hσ] at i2 e2
  obtain ⟨i3, e3⟩ := del_eq (p := p) v
  set F : ℝ → ℝ := fun t => (OP.phi p v (σ * t) - exp (-(σ * t) ^ 2 / 2)) / t ^ 2 with hF
  have F1 : ∀ t : ℝ, F t = σ ^ 2 * ((OP.phi p v (σ * t) - exp (-(σ * t) ^ 2 / 2)) / (σ * t) ^ 2) := fun t => by
    simp only [hF, mul_pow]; field_simp
  have i4 : IntegrableOn F (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun t => (OP.phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) 0 hσ0).2 (by rw [mul_zero]; exact i3)
    exact (this.const_mul (σ ^ 2)).congr (Eventually.of_forall fun t => (F1 t).symm)
  have e4 : 2 / π * ∫ t in Set.Ioi (0 : ℝ), F t = σ * del p v := by
    simp only [F1]
    have := integral_comp_mul_left_Ioi (fun t => (OP.phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) 0 hσ0
    rw [mul_zero, smul_eq_mul] at this
    rw [integral_const_mul, this, e3]; field_simp
  have i5 : IntegrableOn (fun t => F t * Wt t) (Set.Ioi 0) :=
    i4.mul_bdd (c := 1) continuous_Wt.aestronglyMeasurable (Eventually.of_forall fun r => by rw [norm_eq_abs]; exact abs_Wt_le _)
  have e5 : (∫ t in Set.Ioi (0 : ℝ), (1 - exp (-(σ * t) ^ 2 / 2)) / t ^ 2 * (1 - Wt t)) - ∫ t in Set.Ioi (0 : ℝ), (1 - OP.phi p v (σ * t)) / t ^ 2 * (1 - Wt t) =
      (∫ t in Set.Ioi (0 : ℝ), F t) - ∫ t in Set.Ioi (0 : ℝ), F t * Wt t := by
    rw [← integral_sub i2 i1, ← integral_sub i4 i5]; congr 1; funext t; simp only [hF]; ring
  -- the only loss is below 1.5
  have h5 : ∫ t in Set.Ioi (0 : ℝ), F t * Wt t ≤ b * σ ^ 4 * (3 / 64) := by
    have h6 : ∫ t in Set.Ioi (0 : ℝ), F t * Wt t ≤ ∫ t in Set.Ioi (0 : ℝ), (Set.Iic (1.5 : ℝ)).indicator (fun t => b * σ ^ 4 / 24 * t ^ 2) t := by
      refine setIntegral_mono_on i5 ?_ measurableSet_Ioi fun t ht => ?_
      · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
        exact ((continuous_const.mul (continuous_pow 2)).integrableOn_Icc (μ := volume) (a := 0) (b := 1.5)).mono_set Set.Ioc_subset_Icc_self
      · have ht : (0 : ℝ) < t := ht
        have h7 := h n v p (σ * t) hp hp1 hd
        have F0 : 0 ≤ F t := div_nonneg h7.1 (sq_nonneg _)
        rcases le_or_gt t 1.5 with h8 | h8
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 h8)]
          refine (mul_le_of_le_one_right F0 (abs_le.1 (abs_Wt_le t)).2).trans ?_
          simp only [hF]
          rw [div_le_iff₀ (by positivity)]
          refine h7.2.1.trans (le_of_eq ?_); rw [← hb]; ring
        · rw [Set.indicator_of_notMem (by simpa using h8)]
          exact mul_nonpos_of_nonneg_of_nonpos F0 (Wt_nonpos h8.le)
    refine h6.trans (le_of_eq ?_)
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have h6 : k0 / √(1 - p) * (EQ p fun I x => |hn p (zq p v I x)|) = (EQ p fun I x => Q1 (σ * |zq p v I x|)) / √p := by
    rw [div_eq_inv_mul (EQ p fun I x => Q1 (σ * |zq p v I x|)), ← EQ_mul_left, ← EQ_mul_left]
    exact EQ_congr fun I x => by rw [hn_eq hp (by linarith), div_eq_inv_mul]
  have h7 : (EQ p fun I x => Q1 (σ * |zq p v I x|)) ≤ G √p - k0 * (σ * del p v) + k0 * (2 / π) * (b * σ ^ 4 * (3 / 64)) := by
    have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg k0_pos.le (by positivity : 0 ≤ 2 / π))
    have h9 : (EQ p fun I x => Q1 (σ * |zq p v I x|)) = G √p - k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), F t) + k0 * (2 / π) * ∫ t in Set.Ioi (0 : ℝ), F t * Wt t := by
      rw [e1, e2]; linear_combination -(k0 * (2 / π)) * e5
    rw [h9, e4]; linarith
  have h8 : k0 * (2 / π) * (b * σ ^ 4 * (3 / 64)) ≤ c.c4 * √p * b := by
    have hK : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
    calc _ = k0 * (2 / π) * (3 / 64) * σ ^ 4 * b := by ring
      _ ≤ 0.79789 * 0.63662 * (3 / 64) * σ ^ 4 * b := by gcongr; exact k0_num.2.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (h4 p hp hp1) hb0
  rw [h6, div_le_iff₀ hd0]
  refine (h7.trans (add_le_add_right h8 _)).trans (le_of_eq ?_)
  rw [hσ]; field_simp

theorem smoothO : Smooth rowO := smooth_of charO (by simp only [rowO]; norm_num) fun p hp hp1 => by
  have hp1 : p ≤ 1 / 20 := hp1
  have h1 : √p ^ 2 = p := sq_sqrt hp.le
  have h2 : √(1 - p) ^ 2 = 1 - p := sq_sqrt (by linarith)
  have h3 : √p ≤ 0.2237 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have h0 := sqrt_nonneg p
  have h4 : (√p / √(1 - p)) ^ 4 = √p * √p ^ 3 / (1 - p) ^ 2 := by rw [div_pow, show √(1 - p) ^ 4 = (√(1 - p) ^ 2) ^ 2 by ring, h2]; ring
  have h5 : √p ^ 3 ≤ 0.2237 ^ 3 := by gcongr
  have h6 : (0.95 : ℝ) ^ 2 ≤ (1 - p) ^ 2 := by gcongr; linarith
  have h7 : √p ^ 3 / (1 - p) ^ 2 ≤ 0.2237 ^ 3 / 0.95 ^ 2 := by gcongr
  simp only [rowO]
  calc _ = 0.79789 * 0.63662 * (3 / 64) * (√p ^ 3 / (1 - p) ^ 2) * √p := by rw [h4]; ring
    _ ≤ 0.79789 * 0.63662 * (3 / 64) * (0.2237 ^ 3 / 0.95 ^ 2) * √p := by gcongr
    _ ≤ _ := by gcongr; norm_num

theorem smoothB : Smooth rowB := smooth_of charB (by simp only [rowB]; norm_num) fun p hp hp1 => by
  have hp1 : p ≤ 1 / 50 := hp1
  have h2 : √(1 - p) ^ 2 = 1 - p := sq_sqrt (by linarith)
  have h3 : √p ≤ 0.1415 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have h0 := sqrt_nonneg p
  have h4 : (√p / √(1 - p)) ^ 4 = √p * √p ^ 3 / (1 - p) ^ 2 := by rw [div_pow, show √(1 - p) ^ 4 = (√(1 - p) ^ 2) ^ 2 by ring, h2]; ring
  have h5 : √p ^ 3 ≤ 0.1415 ^ 3 := by gcongr
  have h6 : (0.95 : ℝ) ^ 2 ≤ (1 - p) ^ 2 := by gcongr; linarith
  have h7 : √p ^ 3 / (1 - p) ^ 2 ≤ 0.1415 ^ 3 / 0.95 ^ 2 := by gcongr
  simp only [rowB]
  calc _ = 0.79789 * 0.63662 * (3 / 64) * (√p ^ 3 / (1 - p) ^ 2) * √p := by rw [h4]; ring
    _ ≤ 0.79789 * 0.63662 * (3 / 64) * (0.1415 ^ 3 / 0.95 ^ 2) * √p := by gcongr
    _ ≤ _ := by gcongr; norm_num

end
end Halfspace.Erasure.Wide

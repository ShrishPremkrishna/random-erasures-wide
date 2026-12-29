import Wide.Signed.Hidden
import Common.Pieces

/-! # The low and the high frequencies of the signed term (Section 6) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- The integrand with the sign in place of the predictor. -/
def S1 (p : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := EQ p fun I x => wI v I t * sc |lin (restr v I) x| t

theorem continuous_S1 (v : Fin n → ℝ) : Continuous (S1 p v) :=
  EQ_continuous (f := fun I x t => wI v I t * sc |lin (restr v I) x| t) fun I _ => (continuous_wI v I).mul (continuous_sc _)

theorem sc_sign (V t : ℝ) : sc V t = Real.sign V * sc |V| t := by
  rcases lt_trichotomy V 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, sc, sc, mul_neg, sinc_neg]; ring
  · simp [sc, h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

theorem low_part (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (hB : B4 v ≤ 0.09) {t0 : ℝ} (h5 : 5 ≤ t0) (ht0 : ∀ i, t0 * v i ≤ 1.5)
    {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) :
    2 / π / √p * ∫ t in (0 : ℝ)..t0, Sg p g v t ≤ 2 / π / √p * (∫ t in (0 : ℝ)..t0, S1 p v t) - 0.6 * capQ p g v := by
  have hd := sqrt_pos.2 hp
  have hd1 : √p ≤ 1 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have pt : ∀ I x, 2 / π / √p * ∫ t in (0 : ℝ)..t0, g I x * (wI v I t * sc (lin (restr v I) x) t) ≤
      2 / π / √p * (∫ t in (0 : ℝ)..t0, wI v I t * sc |lin (restr v I) x| t) - 0.6 * ((1 - g I x * Real.sign (zq p v I x)) * min |zq p v I x| 2) := fun I x => by
    set z := zq p v I x with hz
    set V := lin (restr v I) x with hV
    have hVz : V = √p * z := by rw [hz, zq, ← hV]; field_simp
    have hs : Real.sign V = Real.sign z := by rw [hVz]; exact sign_smul hd z
    set X := ∫ t in (0 : ℝ)..t0, wI v I t * sc |V| t with hX
    have e : ∫ t in (0 : ℝ)..t0, g I x * (wI v I t * sc V t) = g I x * Real.sign z * X := by
      rw [hX, ← intervalIntegral.integral_const_mul]; congr 1; funext t; rw [sc_sign V t, hs]; ring
    obtain ⟨w', c1, c2, c3⟩ := wI_deriv h0 ht0 I
    have m0 : 0 ≤ min |z| 2 := le_min (abs_nonneg z) zero_le_two
    have h1 := weight_sine (w := wI v I) (w' := w') (t0 := t0) (x := |V|) (m := √p * min |z| 2) (by linarith) (fun t _ => c2 t) c1 c3 (fun t ht => wI_nonneg h0 ht0 ht I)
      (mul_nonneg hd.le m0) (by rw [hVz, abs_mul, abs_of_pos hd]; gcongr; exact min_le_left _ _)
      (by calc √p * min |z| 2 ≤ 1 / 4 * 2 := mul_le_mul hd1 (min_le_right _ _) m0 (by norm_num)
            _ = _ := by norm_num)
    have h2 := wI_mass h0 ht0 hv h5 hB I
    have h3 : 0.9 * (√p * min |z| 2) * 1.1 ≤ X := le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    have hK : 0.63661 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d6]
    have h4 : 0.6 * min |z| 2 ≤ 2 / π / √p * X := by
      calc 0.6 * min |z| 2 ≤ 0.63661 * (0.9 * min |z| 2 * 1.1) := by linarith
        _ ≤ 2 / π * (0.9 * min |z| 2 * 1.1) := by gcongr
        _ = 2 / π / √p * (0.9 * (√p * min |z| 2) * 1.1) := by field_simp
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ 1 - g I x * Real.sign z := by
      have := abs_mul (g I x) (Real.sign z)
      have h7 : |g I x| * |Real.sign z| ≤ 1 * 1 := mul_le_mul (hg I x) (Halfspace.Erasure.Scalar.abs_sign_le z) (abs_nonneg _) zero_le_one
      linarith [le_abs_self (g I x * Real.sign z)]
    have h7 := mul_le_mul_of_nonneg_left h4 h6
    rw [e]; linarith
  have h := EQ_mono hp.le (by linarith : p ≤ 1) pt
  rw [EQ_sub, EQ_mul_left, EQ_mul_left, EQ_mul_left, EQ_ii (f := fun I x t => g I x * (wI v I t * sc (lin (restr v I) x) t)) fun I x => continuous_sc_comp v I (g I x) _,
    EQ_ii (f := fun I x t => wI v I t * sc |lin (restr v I) x| t) fun I x => (continuous_wI v I).mul (continuous_sc _)] at h
  exact h

/-! ## High frequencies -/

theorem abs_sc_le (V : ℝ) {t : ℝ} (ht : 0 < t) : |sc V t| ≤ 1 / t := by
  rw [sc_eq V ht, abs_div, abs_of_pos ht]; gcongr; exact abs_sin_le_one _

theorem abs_Sg_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) {t : ℝ} (ht : 0 < t) :
    Sg p g v t ≤ exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) / t ∨ exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) > 1 := by
  rcases le_or_gt 0 (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)) with hm | hm
  swap
  · right; rw [gt_iff_lt, one_lt_exp_iff]; linarith
  left
  have h1 : Sg p g v t ≤ EQ p fun I _ => (∏ i, if i ∈ I then 1 else |cos (t * v i)|) * (1 / t) := by
    refine EQ_mono hp.le (by linarith) fun I x => ?_
    have e : ∏ i, (if i ∈ I then 1 else |cos (t * v i)|) = |wI v I t| := by
      rw [wI, abs_prod, ← prod_mul_prod_compl I, prod_congr rfl fun i hi => ite_eq_left hi, prod_const_one, one_mul, ← compl_eq_univ_sdiff]
      exact prod_congr rfl fun i hi => ite_eq_right (mem_compl.1 hi)
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * (|wI v I t| * (1 / t)) := by gcongr; exacts [hg I x, abs_sc_le _ ht]
      _ = _ := one_mul _
  have h2 : (EQ p fun I (_ : Cube n) => (∏ i, if i ∈ I then 1 else |cos (t * v i)|) * (1 / t)) = (∏ i, (p * 1 + (1 - p) * |cos (t * v i)|)) * (1 / t) := by
    simp only [EQ, Ex_const]; rw [EI_mul_right, EI_prod]
  rw [h2] at h1
  refine h1.trans ?_
  rw [mul_one_div]; gcongr
  have h3 : ∏ i, (p * 1 + (1 - p) * |cos (t * v i)|) ≤ ∏ i, exp (-((1 - p) * ((t * v i) ^ 2 / 2 - 0.09 * (t * v i) ^ 4))) := by
    refine prod_le_prod₀ (fun i _ => add_nonneg (by linarith) (mul_nonneg (by linarith) (abs_nonneg _))) fun i _ => ?_
    have h4 := mul_le_mul_of_nonneg_left (abs_cos_up (t * v i)) (by linarith : 0 ≤ 1 - p)
    have h5 := add_one_le_exp (-((1 - p) * ((t * v i) ^ 2 / 2 - 0.09 * (t * v i) ^ 4)))
    linarith
  refine h3.trans ?_
  rw [← exp_sum]
  have h4 : ∑ i, -((1 - p) * ((t * v i) ^ 2 / 2 - 0.09 * (t * v i) ^ 4)) = -((1 - p) * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4))) := by
    rw [sum_neg_distrib, ← mul_sum, sum_sub_distrib]
    congr 3
    · rw [show t ^ 2 / 2 = t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
    · rw [B4, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h4]
  exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hm))

theorem exp_up (k m : ℕ) {x y r : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxy : k + x ≤ y) (h : 1 ≤ r * (2.7182818283 ^ k * (1 + x / m) ^ m)) : exp (-y) ≤ r := by
  have h1 : (1 + x / m) ^ m ≤ exp x := by
    have h2 := add_one_le_exp (x / m)
    have h3 : (0 : ℝ) < m := by exact_mod_cast hm
    calc _ ≤ exp (x / m) ^ m := by gcongr; linarith
      _ = _ := by rw [← exp_natCast_mul]; congr 1; field_simp
  have h2 : (2.7182818283 : ℝ) ^ k ≤ exp k := by
    have h3 : exp (k : ℝ) = exp 1 ^ k := by rw [← exp_natCast_mul, mul_one]
    rw [h3]; gcongr; exact exp_one_gt_d9.le
  have h3 : 0 < (2.7182818283 : ℝ) ^ k * (1 + x / m) ^ m := by positivity
  have h4 : 0 ≤ r := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc h3; linarith
  have h5 : 1 ≤ r * exp y := by
    calc _ ≤ _ := h
      _ ≤ r * (exp k * exp x) := by gcongr
      _ = r * exp (k + x) := by rw [exp_add]
      _ ≤ _ := by gcongr
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; exact h5

theorem TI_three {c : ℝ} (hc : 0 < c) (L : ℝ) : TI 3 c L = exp (-(c * L ^ 2)) * (c * L ^ 2 + 1) / (2 * c ^ 2) := by
  have := TI_step 1 hc L
  rw [TI_one hc] at this
  rw [this]; push_cast; field_simp; ring

/-- The high part under a majorant. -/
theorem high_of (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) {t0 : ℝ} (h5 : 0 < t0) (hL : t0 ≤ LB v)
    {F : ℝ → ℝ} {J h : ℝ} (hF : IntegrableOn F (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), F t = J) (F0 : ∀ t, 0 < t → 0 ≤ F t)
    (hb : ∀ t, t0 < t → B4 v * t ^ 2 ≤ 2.89 → √p / B4 v * (exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) / t) ≤ F t) (hJ : 0.63662 * J ≤ h) :
    2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ h * (B4 v / p) := by
  have hd := sqrt_pos.2 hp
  have h1 : ∫ t in t0..LB v, √p / B4 v * Sg p g v t ≤ J := by
    rw [intervalIntegral.integral_of_le hL, ← hF.2]
    refine le_trans ?_ (setIntegral_mono_set hF.1 ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall F0)) (Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc t0 (LB v)) => (h5.trans ht.1 : t ∈ Set.Ioi (0 : ℝ)))))
    refine setIntegral_mono_on (((continuous_const.mul (continuous_Sg g v)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (hF.1.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi h5.le))) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := h5.trans ht.1
    have h2 : B4 v * t ^ 2 ≤ 2.89 := by
      have h3 : t ^ 2 ≤ LB v ^ 2 := by gcongr; exact ht.2
      have h4 : B4 v * LB v ^ 2 = 2.89 := by rw [LB, div_pow, sq_sqrt hB.le]; field_simp; norm_num
      calc _ ≤ B4 v * LB v ^ 2 := by gcongr
        _ = _ := h4
    refine le_trans ?_ (hb t ht.1 h2)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases abs_Sg_le hp hp1 hv hg ht0 with h3 | h3
    · exact h3
    · exfalso
      rw [gt_iff_lt, one_lt_exp_iff] at h3
      have : 0.09 * (B4 v * t ^ 4) ≤ 0.09 * 2.89 * t ^ 2 := by
        calc _ = 0.09 * (B4 v * t ^ 2) * t ^ 2 := by ring
          _ ≤ _ := by gcongr
      nlinarith [sq_pos_of_pos ht0]
  rw [intervalIntegral.integral_const_mul] at h1
  have hJ0 : 0 ≤ J := by rw [← hF.2]; exact setIntegral_nonneg measurableSet_Ioi F0
  have hK : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
  have e : 2 / π / √p * ∫ t in t0..LB v, Sg p g v t = 2 / π * (√p / B4 v * ∫ t in t0..LB v, Sg p g v t) * (B4 v / p) := by
    have : p = √p * √p := (mul_self_sqrt hp.le).symm
    nth_rw 5 [this]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hJ) (by positivity)
  calc _ ≤ 2 / π * J := by gcongr
    _ ≤ _ := by gcongr

/-- The exponent on the band. -/
theorem band_exp {B t c H : ℝ} (ht : 0 < t) (h : 0.09 * (B * t ^ 2) ≤ H) (hc : c ≤ 0.95 * (0.5 - H)) : exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B * t ^ 4)))) ≤ exp (-(c * t ^ 2)) := by
  refine exp_le_exp.2 (neg_le_neg ?_)
  calc c * t ^ 2 ≤ 0.95 * (0.5 - H) * t ^ 2 := by gcongr
    _ ≤ 0.95 * (0.5 - 0.09 * (B * t ^ 2)) * t ^ 2 := by gcongr
    _ = _ := by ring

section cases
variable (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) {t0 : ℝ} (hL : t0 ≤ LB v)
include hp hv hB hg hL

/-- Large fourth sum. -/
theorem high_big (hp1 : p ≤ 1 / 20) (h5 : 5 ≤ t0) (hB1 : 0.045 ≤ B4 v) : 2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ 0.001 * (B4 v / p) := by
  have hd1 : √p ≤ 0.22361 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have hi := tp_int 1 (c := 0.2279) (L := 5) (by norm_num) (by norm_num)
  refine high_of hp hp1 hv hB hg (by linarith) hL (F := fun t => 0.22361 / 0.045 / 25 * tp 1 0.2279 5 t) (J := 0.22361 / 0.045 / 25 * TI 1 0.2279 5)
    ⟨hi.1.const_mul _, by rw [integral_const_mul, hi.2]⟩ (fun t ht => mul_nonneg (by norm_num) (tp_nonneg _ _ _ ht.le)) (fun t ht hb => ?_) ?_
  · have h5t : 5 < t := by linarith
    rw [tp_of_lt h5t, pow_one]
    have h1 := band_exp (B := B4 v) (c := 0.2279) (H := 0.2601) (by linarith) (by linarith) (by norm_num)
    have h2 : 1 / t ≤ t / 25 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    calc _ = √p / B4 v * (1 / t) * exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) := by ring
      _ ≤ 0.22361 / 0.045 * (t / 25) * exp (-(0.2279 * t ^ 2)) := by gcongr
      _ = _ := by ring
  · rw [TI_one (by norm_num)]
    have : exp (-(0.2279 * (5 : ℝ) ^ 2)) ≤ 0.00339 := exp_up 5 64 (x := 0.6975) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith

/-- Small fourth sum: two Gaussian tails. -/
theorem high_small {D s a H r1 r2 h : ℝ} (hp1 : p ≤ 1 / 20) (hD : √p ≤ D) (hs : 0 < s) (hst : s ≤ t0) (hsH : 0 ≤ H) (hm : 1 ≤ B4 v * (t0 / 1.5) ^ 4) {B0 : ℝ} (hB0 : B4 v ≤ B0)
    (ha : 0 < a) (ha' : a ≤ 0.95 * (0.5 - 0.09 * (B0 * H ^ 2))) (e1 : exp (-(a * s ^ 2)) ≤ r1) (e2 : exp (-(0.2279 * H ^ 2)) ≤ r2)
    (hh : 0.63662 * (D / 1.5 ^ 4 * (r1 * (a * s ^ 2 + 1) / (2 * a ^ 2) + r2 * (0.2279 * H ^ 2 + 1) / (2 * 0.2279 ^ 2))) ≤ h) :
    2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ h * (B4 v / p) := by
  have hD0 : 0 ≤ D := (sqrt_nonneg p).trans hD
  have i1 := tp_int 3 ha hs.le
  have i2 := tp_int 3 (c := 0.2279) (L := H) (by norm_num) hsH
  refine high_of hp hp1 hv hB hg (by linarith) hL (F := fun t => D / 1.5 ^ 4 * (tp 3 a s t + tp 3 0.2279 H t)) (J := D / 1.5 ^ 4 * (TI 3 a s + TI 3 0.2279 H))
    ⟨(i1.1.add i2.1).const_mul _, by rw [integral_const_mul, integral_add i1.1 i2.1, i1.2, i2.2]⟩
    (fun t ht => mul_nonneg (by positivity) (add_nonneg (tp_nonneg _ _ _ ht.le) (tp_nonneg _ _ _ ht.le))) (fun t ht hb => ?_) ?_
  · have ht0 : 0 < t := by linarith
    have hst' : s < t := by linarith
    have t00 : 0 < t0 := by linarith
    have hB00 : 0 ≤ B0 := hB.le.trans hB0
    have h1 : 1 / B4 v ≤ t ^ 4 / 1.5 ^ 4 := by
      rw [div_le_iff₀ hB]
      calc (1 : ℝ) ≤ B4 v * (t0 / 1.5) ^ 4 := hm
        _ ≤ B4 v * (t / 1.5) ^ 4 := by gcongr
        _ = _ := by rw [div_pow]; ring
    have h2 : √p / B4 v * (exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) / t) ≤ D / 1.5 ^ 4 * (t ^ 3 * exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4))))) := by
      calc _ = √p * (1 / B4 v) * (exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) / t) := by ring
        _ ≤ D * (t ^ 4 / 1.5 ^ 4) * (exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) / t) := by gcongr
        _ = _ := by field_simp
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_or_gt t H with h3 | h3
    · have h4 := band_exp (B := B4 v) (c := a) (H := 0.09 * (B0 * H ^ 2)) ht0 (by gcongr) ha'
      have := tp_nonneg 3 0.2279 H ht0.le
      rw [tp_of_lt hst']
      have h5 : t ^ 3 * exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) ≤ t ^ 3 * exp (-(a * t ^ 2)) := by gcongr
      linarith
    · have h4 := band_exp (B := B4 v) (c := 0.2279) (H := 0.2601) ht0 (by linarith) (by norm_num)
      have := tp_nonneg 3 a s ht0.le
      rw [tp_of_lt h3]
      have h5 : t ^ 3 * exp (-(0.95 * (t ^ 2 / 2 - 0.09 * (B4 v * t ^ 4)))) ≤ t ^ 3 * exp (-(0.2279 * t ^ 2)) := by gcongr
      linarith
  · rw [TI_three ha, TI_three (by norm_num)]
    refine le_trans ?_ hh
    gcongr

theorem highO1 (hp1 : p ≤ 1 / 20) (h5 : 5 ≤ t0) (hm : 1 ≤ B4 v * (t0 / 1.5) ^ 4) : 2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ 0.001 * (B4 v / p) := by
  rcases le_total 0.045 (B4 v) with h | h
  · exact high_big hp hv hB hg hL hp1 h5 h
  · exact high_small hp hv hB hg hL (D := 0.22361) (s := 5) (a := 0.3364) (H := 6) (r1 := 0.000224) (r2 := 0.000275) hp1 (by rw [sqrt_le_left (by norm_num)]; norm_num; linarith)
      (by norm_num) h5 (by norm_num) hm h (by norm_num) (by norm_num) (exp_up 8 16 (x := 0.41) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (exp_up 8 16 (x := 0.2044) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

theorem highO2 (hp1 : p ≤ 1 / 20) (h5 : 5 ≤ t0) (hm : 1 ≤ B4 v * (t0 / 1.5) ^ 4) (hB1 : B4 v ≤ 0.02) : 2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ 0.00011 * (B4 v / p) :=
  high_small hp hv hB hg hL (D := 0.22361) (s := 5) (a := 0.3912) (H := 7) (r1 := 0.000058) (r2 := 0.0000143) hp1 (by rw [sqrt_le_left (by norm_num)]; norm_num; linarith)
      (by norm_num) h5 (by norm_num) hm hB1 (by norm_num) (by norm_num) (exp_up 9 16 (x := 0.78) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (exp_up 11 16 (x := 0.1671) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

theorem highB (hp1 : p ≤ 1 / 50) (h5 : 7.5 ≤ t0) (hm : 1 ≤ B4 v * (t0 / 1.5) ^ 4) (hB1 : B4 v ≤ 0.04) : 2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ 0.00005 * (B4 v / p) :=
  high_small hp hv hB hg hL (D := 0.15) (s := 7.5) (a := 0.2279) (H := 7.5) (r1 := 0.000003) (r2 := 0.000003) (by linarith) (by rw [sqrt_le_left (by norm_num)]; norm_num; linarith)
      (by norm_num) h5 (by norm_num) hm hB1 (by norm_num) (by norm_num) (exp_up 12 16 (x := 0.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (exp_up 12 16 (x := 0.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

end cases
end
end Halfspace.Erasure.Wide

import Wide.Signed.Moment
import Wide.Signed.Eight
import Wide.Signed.CharSp
import Wide.Signed.HI
import Common.Pieces
import Common.Lemma1

/-! # The saving in (6.6): the end of Section 6 -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- `E sin (t |V|)`. -/
def S0 (p : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := EQ p fun I x => sin (t * |lin (restr v I) x|)

/-- The ratio of the two products. -/
def Rr (p : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := ∏ i, cos (t * v i) / (1 - p + p * cos (t * v i))

theorem lin_zq (hp : 0 < p) (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : |lin (restr v I) x| = √p * |zq p v I x| := by
  have hd := sqrt_pos.2 hp
  rw [zq, abs_div, abs_of_pos hd]; field_simp

theorem continuous_S0 : Continuous (S0 p v) := by
  unfold S0 EQ EI Ex
  exact continuous_finsetSum _ fun I _ => continuous_const.mul ((continuous_finsetSum _ fun x _ => by fun_prop).div_const _)

theorem S0_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (h0 : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) (hs : ∀ i, t * v i ≤ π) : 0 ≤ S0 p v t := by
  have h1 := ev_masks (Fs t) v (fun _ => 1) p
  simp only [mul_one, prod_const_one, one_mul] at h1
  have := ev_Fs_nonneg hp hp1 h0 ht hs univ
  rw [h1] at this; exact this

theorem S0_abs (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) : -(t * √p) ≤ S0 p v t := by
  have h1 := EQ_mono (F := fun I x => -(t * √p) * |zq p v I x|) (K := fun I x => sin (t * |lin (restr v I) x|)) hp.le hp1 fun I x => by
    rw [lin_zq hp]
    have h2 : 0 ≤ t * (√p * |zq p v I x|) := by positivity
    have h3 := neg_abs_le (sin (t * (√p * |zq p v I x|)))
    have h4 := abs_sin_le_abs (x := t * (√p * |zq p v I x|))
    rw [abs_of_nonneg h2] at h4; linarith
  rw [EQ_mul_left] at h1
  have h3 := mul_le_mul_of_nonneg_left (zq_one hp hp1 hv) (by positivity : 0 ≤ t * √p)
  unfold S0; linarith

theorem S0_low (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) {M y : ℝ} (hM : 0 < M) (h : 3 + B4 v / p ≤ M ^ 2) (hy : y ≤ EQ p fun I x => |zq p v I x|) {t : ℝ} (ht : 0 < t) :
    y - p * t ^ 2 * M / 6 ≤ S0 p v t / (t * √p) := by
  have hd := sqrt_pos.2 hp
  have h1 := EQ_mono (F := fun I x => t * √p * |zq p v I x| - (t * √p) ^ 3 / 6 * |zq p v I x| ^ 3) (K := fun I x => sin (t * |lin (restr v I) x|)) hp.le hp1 fun I x => by
    rw [lin_zq hp]
    have := sin_ge_sub_cube (by positivity : 0 ≤ t * (√p * |zq p v I x|))
    refine le_trans (le_of_eq (by ring)) this
  rw [EQ_sub, EQ_mul_left, EQ_mul_left] at h1
  have h2 : (t * √p) ^ 3 / 6 * (EQ p fun I x => |zq p v I x| ^ 3) ≤ (t * √p) ^ 3 / 6 * M := by gcongr; exact zq_three hp hp1 hv hM h
  have h3 : t * √p * y ≤ t * √p * EQ p fun I x => |zq p v I x| := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have e : (y - p * t ^ 2 * M / 6) * (t * √p) = t * √p * y - (t * √p) ^ 3 / 6 * M := by
    have : p = √p * √p := (mul_self_sqrt hp.le).symm
    nth_rw 1 [this]; ring
  rw [e]; unfold S0; linarith

/-- The mean of the smoothed sign as a sine integral. -/
theorem S0_smooth (hp : 0 < p) (hp1 : p < 1) (v : Fin n → ℝ) :
    HI (fun t => exp (-((1 - p) / 2 * t ^ 2)) * (S0 p v t / (t * √p))) (π / 2 * ((EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) / √p)) := by
  have hd := sqrt_pos.2 hp
  have hq : 0 < 1 - p := by linarith
  have h := EQ_integral (p := p) (f := fun I x t => sin (t * |lin (restr v I) x|) / t * exp (-((1 - p) / 2) * t ^ 2)) fun I x => (Halfspace.Erasure.Scalar.Q1_scale hq |lin (restr v I) x|).1
  have e1 : ∀ t : ℝ, (EQ p fun I x => sin (t * |lin (restr v I) x|) / t * exp (-((1 - p) / 2) * t ^ 2)) = √p * (exp (-((1 - p) / 2 * t ^ 2)) * (S0 p v t / (t * √p))) := fun t => by
    have e2 : ∀ I x, sin (t * |lin (restr v I) x|) / t * exp (-((1 - p) / 2) * t ^ 2) = exp (-((1 - p) / 2 * t ^ 2)) / t * sin (t * |lin (restr v I) x|) := fun I x => by rw [neg_mul]; ring
    rw [EQ_congr e2, EQ_mul_left]; change _ * S0 p v t = _
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · field_simp
  simp only [e1] at h
  have h3 : HI (fun t => √p * (exp (-((1 - p) / 2 * t ^ 2)) * (S0 p v t / (t * √p)))) (π / 2 * EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) := by
    refine ⟨h.1, ?_⟩
    rw [← h.2, ← EQ_mul_left]
    refine EQ_congr fun I x => ?_
    have h4 := (Halfspace.Erasure.Scalar.Q1_scale hq |lin (restr v I) x|).2
    have e3 : |lin (restr v I) x| / √(1 - p) = √p / √(1 - p) * |zq p v I x| := by rw [lin_zq hp]; ring
    rw [e3] at h4
    rw [h4]
    generalize ∫ t in Set.Ioi (0 : ℝ), sin (t * |lin (restr v I) x|) / t * exp (-((1 - p) / 2) * t ^ 2) = J
    have := pi_pos.ne'
    field_simp
  have h4 := h3.mul (1 / √p)
  refine (show 1 / √p * (π / 2 * EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) = π / 2 * ((EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) / √p) by ring) ▸ h4.congr fun t _ => ?_
  field_simp

theorem exp_neg_quad {w : ℝ} (hw : 0 ≤ w) : exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg hw
  rw [exp_neg]
  refine (inv_le_iff_one_le_mul₀' (exp_pos _)).2 ?_
  have h2 : 0 ≤ 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
  calc (1 : ℝ) ≤ (1 + w + w ^ 2 / 2) * (1 - w + w ^ 2 / 2) := by nlinarith [sq_nonneg (w ^ 2)]
    _ ≤ _ := by gcongr

/-- The ratio of the products. -/
theorem Rr_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (hs : ∀ i, 0 ≤ t * v i ∧ t * v i ≤ 1.5) :
    0 ≤ Rr p v t ∧ Rr p v t ≤ exp (-((1 - p) / 2 * t ^ 2)) * exp (-(B4 v * t ^ 4 / 12)) := by
  have hd := sqrt_pos.2 hp
  have hC : ∀ i, 0 ≤ cos (t * v i) := fun i => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(hs i).1, pi_pos]) (by linarith [(hs i).2, pi_gt_three])
  have hP : ∀ i, exp (-(p * (t * v i) ^ 2 / 2)) ≤ 1 - p + p * cos (t * v i) := fun i => by
    have h := ph_low0 hp hp1 (√p * (t * v i))
    rw [ph, mul_pow, sq_sqrt hp.le, mul_div_cancel_left₀ _ hd.ne'] at h
    refine h.trans (le_of_eq (by ring))
  refine ⟨prod_nonneg fun i _ => div_nonneg (hC i) ((exp_pos _).le.trans (hP i)), ?_⟩
  have h1 : Rr p v t ≤ ∏ i, exp (-((1 - p) * (t * v i) ^ 2 / 2) - (t * v i) ^ 4 / 12) := by
    refine prod_le_prod₀ (fun i _ => div_nonneg (hC i) ((exp_pos _).le.trans (hP i))) fun i _ => ?_
    rw [div_le_iff₀ ((exp_pos _).trans_le (hP i))]
    have h2 := cos_le_quartic (y := t * v i) (by rw [abs_of_nonneg (hs i).1]; linarith [(hs i).2, pi_gt_d2])
    refine h2.trans ?_
    calc _ = exp (-((1 - p) * (t * v i) ^ 2 / 2) - (t * v i) ^ 4 / 12) * exp (-(p * (t * v i) ^ 2 / 2)) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := by gcongr; exact hP i
  refine h1.trans (le_of_eq ?_)
  rw [← exp_sum, ← exp_add]; congr 1
  rw [sum_sub_distrib, sub_eq_add_neg]; congr 1
  · rw [show -((1 - p) / 2 * t ^ 2) = -((1 - p) / 2 * t ^ 2) * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  · rw [B4, sum_mul, sum_div]; congr 1; exact sum_congr rfl fun i _ => by ring

/-- One frequency up to 4. -/
theorem save_point {s w P y γ β c t B : ℝ} (hw : w = B * t ^ 4 / 12) (hB : 0 ≤ B) (hw2 : w ≤ 2) (hP : P ≤ exp (-((1 - c) / 2 * t ^ 2)) * exp (-w)) (hs : 0 ≤ s)
    {M : ℝ} (hs1 : y - c * t ^ 2 * M / 6 ≤ s) (hr : 0 ≤ y - c * t ^ 2 * M / 6) (hγ : 0 ≤ γ) (hγ' : c * (M / 6 - y / 2) ≤ γ) (hβ : 0 ≤ β) (hβ' : c ^ 2 * M / 12 ≤ β) :
    P * s ≤ exp (-((1 - c) / 2 * t ^ 2)) * s - B / 12 * (y * Mo 4 t - γ * Mo 6 t - (β + y * B / 24) * Mo 8 t) := by
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have h1 := mul_le_mul_of_nonneg_right hP hs
  have h2 := exp_neg_quad hw0
  have h3 : 0 ≤ w * (1 - w / 2) := mul_nonneg hw0 (by linarith)
  have h4 : 1 + c * t ^ 2 / 2 ≤ exp (c * t ^ 2 / 2) := by linarith [add_one_le_exp (c * t ^ 2 / 2)]
  have h5 : y - γ * t ^ 2 - β * t ^ 4 ≤ exp (c * t ^ 2 / 2) * s := by
    calc _ ≤ (1 + c * t ^ 2 / 2) * (y - c * t ^ 2 * M / 6) := by
          have h6 := mul_le_mul_of_nonneg_right hγ' (sq_nonneg t)
          have h7 := mul_le_mul_of_nonneg_right hβ' (by positivity : 0 ≤ t ^ 4)
          nlinarith
      _ ≤ _ := mul_le_mul h4 hs1 hr (exp_pos _).le
  have h6 : w * (y - γ * t ^ 2 - (β + y * B / 24) * t ^ 4) ≤ (1 - exp (-w)) * (exp (c * t ^ 2 / 2) * s) := by
    calc _ ≤ w * (1 - w / 2) * (y - γ * t ^ 2 - β * t ^ 4) := by
          have : 0 ≤ w * (w / 2 * (γ * t ^ 2 + β * t ^ 4)) := by positivity
          have e : B / 24 * t ^ 4 = w / 2 := by rw [hw]; ring
          have e2 : (β + y * B / 24) * t ^ 4 = β * t ^ 4 + y * (w / 2) := by rw [← e]; ring
          rw [e2]; linarith
      _ ≤ w * (1 - w / 2) * (exp (c * t ^ 2 / 2) * s) := mul_le_mul_of_nonneg_left h5 h3
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (exp_pos _).le hs)
  have h7 := mul_le_mul_of_nonneg_left h6 (exp_pos (-t ^ 2 / 2)).le
  have e1 : exp (-((1 - c) / 2 * t ^ 2)) = exp (-t ^ 2 / 2) * exp (c * t ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
  have e2 : B / 12 * (y * Mo 4 t - γ * Mo 6 t - (β + y * B / 24) * Mo 8 t) = exp (-t ^ 2 / 2) * (w * (y - γ * t ^ 2 - (β + y * B / 24) * t ^ 4)) := by simp only [Mo]; rw [hw]; ring
  rw [e2]; rw [e1] at h1 ⊢
  refine h1.trans ?_
  have e3 : exp (-t ^ 2 / 2) * exp (c * t ^ 2 / 2) * exp (-w) * s = exp (-t ^ 2 / 2) * exp (c * t ^ 2 / 2) * s - exp (-t ^ 2 / 2) * ((1 - exp (-w)) * (exp (c * t ^ 2 / 2) * s)) := by ring
  rw [e3]; linarith

/-- The saving before the numbers. -/
theorem saving (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (hB : B4 v ≤ 0.09) {t0 : ℝ} (h5 : 5 ≤ t0) (ht0 : ∀ i, t0 * v i ≤ 1.5)
    {M y γ β : ℝ} (hM : 0 < M) (h : 3 + B4 v / p ≤ M ^ 2) (hy : y ≤ EQ p fun I x => |zq p v I x|) (hy0 : 0 ≤ y) (hr : p * 16 * M / 6 ≤ y)
    (hγ : 0 ≤ γ) (hγ' : p * (M / 6 - y / 2) ≤ γ) (hβ : 0 ≤ β) (hβ' : p ^ 2 * M / 12 ≤ β) :
    IntegrableOn (fun t => Rr p v t * S0 p v t / t) (Set.Ioc 0 t0) ∧
    2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, Rr p v t * S0 p v t / t ≤ (EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) / √p + 2 / π * TI 0 ((1 - p) / 2) t0
      - B4 v / 12 * (k0 * (3 * y - 15 * γ - 105 * (β + y * B4 v / 24)) - 2 / π * y * TI 4 (1 / 2) 4) := by
  have hd := sqrt_pos.2 hp
  have hB0 : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  have ang : ∀ t, 0 ≤ t → t ≤ t0 → ∀ i, 0 ≤ t * v i ∧ t * v i ≤ 1.5 := fun t a b i => ⟨mul_nonneg a (h0 i), (mul_le_mul_of_nonneg_right b (h0 i)).trans (ht0 i)⟩
  have pos : ∀ t, 0 ≤ t → t ≤ t0 → 0 ≤ S0 p v t := fun t a b => S0_nonneg hp.le (by linarith) h0 a fun i => by linarith [(ang t a b i).2, pi_gt_three]
  have i0 := S0_smooth hp (by linarith) v
  have i1 : HI (tp 0 ((1 - p) / 2) t0) (TI 0 ((1 - p) / 2) t0) := tp_int 0 (by linarith) (by linarith)
  have i2 : HI (tp 4 (1 / 2) 4) (TI 4 (1 / 2) 4) := tp_int 4 (by norm_num) (by norm_num)
  have i3 := ((Mo4.mul y).sub (Mo6.mul γ)).sub (Mo8.mul (β + y * B4 v / 24))
  have i4 := ((i0.add i1).sub (i3.mul (B4 v / 12))).add (i2.mul (B4 v / 12 * y))
  set F : ℝ → ℝ := (Set.Iic t0).indicator fun t => Rr p v t * (S0 p v t / (t * √p)) with hF
  have mR : Measurable (Rr p v) := by unfold Rr; fun_prop
  have mS := continuous_S0 (p := p) (v := v) |>.measurable
  have E0 : ∀ t : ℝ, 0 < exp (-((1 - p) / 2 * t ^ 2)) := fun t => exp_pos _
  have F0 : ∀ t, 0 < t → 0 ≤ F t := fun t ht => Set.indicator_apply_nonneg fun h => mul_nonneg (Rr_le hp hp1 hv (ang t ht.le h)).1 (div_nonneg (pos t ht.le h) (by positivity))
  have key : ∀ t, 0 < t → F t ≤ exp (-((1 - p) / 2 * t ^ 2)) * (S0 p v t / (t * √p)) + tp 0 ((1 - p) / 2) t0 t - B4 v / 12 * (y * Mo 4 t - γ * Mo 6 t - (β + y * B4 v / 24) * Mo 8 t)
      + B4 v / 12 * y * tp 4 (1 / 2) 4 t := fun t ht => by
    have n0 := tp_nonneg 0 ((1 - p) / 2) t0 ht.le
    have n4 := tp_nonneg 4 (1 / 2) 4 ht.le
    have m4 : 0 ≤ Mo 4 t := by unfold Mo; positivity
    have m6 : 0 ≤ Mo 6 t := by unfold Mo; positivity
    have m8 : 0 ≤ Mo 8 t := by unfold Mo; positivity
    have hBy : 0 ≤ B4 v / 12 * y := by positivity
    have big : 4 < t → -(B4 v / 12 * (y * Mo 4 t - γ * Mo 6 t - (β + y * B4 v / 24) * Mo 8 t)) + B4 v / 12 * y * tp 4 (1 / 2) 4 t ≥ 0 := fun h4 => by
      rw [tp_of_lt h4]
      have e : t ^ 4 * exp (-(1 / 2 * t ^ 2)) = Mo 4 t := by rw [Mo]; congr 2; ring
      rw [e]
      have : 0 ≤ B4 v / 12 * (γ * Mo 6 t + (β + y * B4 v / 24) * Mo 8 t) := by positivity
      linarith
    rcases le_or_gt t t0 with h1 | h1
    · have hRr := Rr_le hp hp1 hv (ang t ht.le h1)
      have s0 : 0 ≤ S0 p v t / (t * √p) := div_nonneg (pos t ht.le h1) (by positivity)
      rw [hF, Set.indicator_of_mem (Set.mem_Iic.2 h1)]
      rcases le_or_gt t 4 with h4 | h4
      · have t2 : t ^ 2 ≤ 16 := by nlinarith
        have t4 : t ^ 4 ≤ 256 := by nlinarith [sq_nonneg t]
        have hr' : 0 ≤ y - p * t ^ 2 * M / 6 := by
          have : p * t ^ 2 * M / 6 ≤ p * 16 * M / 6 := by gcongr
          linarith
        have h6 := save_point (B := B4 v) (w := B4 v * t ^ 4 / 12) rfl hB0 (by nlinarith [mul_nonneg hB0 (by positivity : 0 ≤ t ^ 4)]) hRr.2 s0 (S0_low hp (by linarith) hv hM h hy ht) hr' hγ hγ' hβ hβ'
        have := mul_nonneg hBy n4
        linarith
      · have h6 : Rr p v t ≤ exp (-((1 - p) / 2 * t ^ 2)) := hRr.2.trans (mul_le_of_le_one_right (E0 t).le (exp_le_one_iff.2 (by linarith [show 0 ≤ B4 v * t ^ 4 / 12 by positivity])))
        have h7 := mul_le_mul_of_nonneg_right h6 s0
        have := big h4
        linarith
    · rw [hF, Set.indicator_of_notMem (by simpa using h1)]
      have h2 : -1 ≤ S0 p v t / (t * √p) := by
        rw [le_div_iff₀ (by positivity)]; linarith [S0_abs hp (by linarith) hv ht.le (v := v)]
      have h3 := mul_le_mul_of_nonneg_left h2 (E0 t).le
      have := big (by linarith)
      rw [tp_of_lt h1, pow_zero, one_mul]
      linarith
  have hFi : IntegrableOn F (Set.Ioi 0) := by
    refine Integrable.mono' i4.1 ((Measurable.indicator (by fun_prop) measurableSet_Iic).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [norm_eq_abs, abs_of_nonneg (F0 t ht)]; exact key t ht
  have hle := HI.le ⟨hFi, rfl⟩ i4 key
  have eF : ∀ t, √p * (Rr p v t * (S0 p v t / (t * √p))) = Rr p v t * S0 p v t / t := fun t => by
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · field_simp
  have hI : IntegrableOn (fun t => Rr p v t * (S0 p v t / (t * √p))) (Set.Ioc 0 t0) := by
    rw [hF, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic] at hFi; exact hFi
  have e5 : ∫ t in Set.Ioi (0 : ℝ), F t = ∫ t in Set.Ioc (0 : ℝ) t0, Rr p v t * (S0 p v t / (t * √p)) := by rw [hF, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  constructor
  · have := hI.const_mul √p
    simp only [eF] at this; exact this
  · rw [e5] at hle
    have h6 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / π)
    have e6 : 2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, Rr p v t * S0 p v t / t = 2 / π * ∫ t in Set.Ioc (0 : ℝ) t0, Rr p v t * (S0 p v t / (t * √p)) := by
      simp only [← eF]; rw [integral_const_mul]; field_simp
    rw [e6]
    refine h6.trans (le_of_eq ?_)
    have := pi_pos.ne'
    rw [← k0_half2]
    field_simp; ring

end
end Halfspace.Erasure.Wide

import Wide.Delta
import Common.Tails

/-! # (5.8): the boundary term and the tail -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem gauss_form (t : ℝ) : exp (-t ^ 2 / 2) = exp (-(1 / 2 * t ^ 2)) := by congr 1; ring

/-- The tail in terms of `δ`: `K ∫_z^∞ φ_T / t² ≤ δ - cs b + K N(z) (z⁻³ + a4 b (z + 1/z))`. -/
theorem tail_le {c : Consts} (C : Char c) (hcs : c.cs ≤ k0 * (c.a4 - 3 * c.a6)) (h4 : 0 ≤ c.a4) (h6 : 0 ≤ c.a6) (hp : 0 < p) (hp0 : p ≤ c.p0) {v : Fin n → ℝ} (hv : Dir c p v) {z : ℝ} (hz : 0 < z) :
    2 / π * ∫ t in Set.Ioi z, phi p v t / t ^ 2 ≤ del p v - c.cs * (B4 v / p) + 2 / π * (exp (-(1 / 2 * z ^ 2)) * (1 / z ^ 3 + c.a4 * (B4 v / p) * (z + 1 / z))) := by
  set b := B4 v / p with hb
  have hb0 : 0 ≤ b := div_nonneg (B4_nonneg v) hp.le
  obtain ⟨i1, e1⟩ := del_int p v
  have sub : Set.Ioi z ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hz.le
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  -- the tail of `N / t²`
  have ph0 : ∀ t, 0 < t → 0 ≤ phi p v t / t ^ 2 := fun t _ => by
    have := (C n v p t hp hp0 hv).1; have := exp_pos (-t ^ 2 / 2); exact div_nonneg (by linarith) (sq_nonneg _)
  have T1 := TI_integrable 1 (L := z) half
  have iN : IntegrableOn (fun t => exp (-t ^ 2 / 2) / t ^ 2) (Set.Ioi z) := by
    refine (T1.const_mul (1 / z ^ 3)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    have ht : z < t := ht
    have ht0 := hz.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), gauss_form, pow_one, div_le_iff₀ (by positivity)]
    have : 1 ≤ 1 / z ^ 3 * t * t ^ 2 := by
      rw [show 1 / z ^ 3 * t * t ^ 2 = (t / z) ^ 3 by field_simp]; exact one_le_pow₀ (by rw [le_div_iff₀ hz]; linarith)
    calc _ ≤ exp (-(1 / 2 * t ^ 2)) * (1 / z ^ 3 * t * t ^ 2) := le_mul_of_one_le_right (exp_pos _).le this
      _ = _ := by ring
  have nN : ∫ t in Set.Ioi z, exp (-t ^ 2 / 2) / t ^ 2 ≤ 1 / z ^ 3 * exp (-(1 / 2 * z ^ 2)) := by
    have := setIntegral_mono_on iN (T1.const_mul (1 / z ^ 3)) measurableSet_Ioi fun t ht => by
      have ht : z < t := ht
      have ht0 := hz.trans ht
      rw [gauss_form, pow_one, div_le_iff₀ (by positivity)]
      have : 1 ≤ 1 / z ^ 3 * t * t ^ 2 := by
        rw [show 1 / z ^ 3 * t * t ^ 2 = (t / z) ^ 3 by field_simp]; exact one_le_pow₀ (by rw [le_div_iff₀ hz]; linarith)
      calc _ ≤ exp (-(1 / 2 * t ^ 2)) * (1 / z ^ 3 * t * t ^ 2) := le_mul_of_one_le_right (exp_pos _).le this
        _ = _ := by ring
    rw [integral_const_mul] at this
    refine this.trans (le_of_eq ?_)
    have h := TI_one half z
    rw [TI] at h; rw [h]; norm_num
  -- the polynomial lower bound, less its positive part above `z`
  set F : ℝ → ℝ := fun t => b * (c.a4 * tp 2 (1 / 2) 0 t + -c.a6 * tp 4 (1 / 2) 0 t + -c.a4 * tp 2 (1 / 2) z t) with hF
  have h2 := HI_tp 2 half le_rfl
  have h4' := HI_tp 4 half le_rfl
  have hF1 := (((h2.mul c.a4).add (h4'.mul (-c.a6))).add ((HI_tp 2 half hz.le).mul (-c.a4))).mul b
  set G : ℝ → ℝ := fun t => (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2 - (Set.Ioi z).indicator (fun t => (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) t with hG
  have iG : IntegrableOn G (Set.Ioi 0) := i1.sub (i1.indicator measurableSet_Ioi)
  have key := setIntegral_mono_on hF1.1 iG measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h3 := (C n v p t hp hp0 hv).2.2
    have e2 : tp 2 (1 / 2) 0 t = t ^ 2 * exp (-t ^ 2 / 2) := by rw [tp_of_lt ht, gauss_form]
    have e4 : tp 4 (1 / 2) 0 t = t ^ 4 * exp (-t ^ 2 / 2) := by rw [tp_of_lt ht, gauss_form]
    have hN := exp_pos (-t ^ 2 / 2)
    by_cases h : z < t
    · have e3 : tp 2 (1 / 2) z t = t ^ 2 * exp (-t ^ 2 / 2) := by rw [tp_of_lt h, gauss_form]
      rw [hG]; simp only
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), sub_self, e2, e3, e4]
      have : 0 ≤ b * (c.a6 * (t ^ 4 * exp (-t ^ 2 / 2))) := by positivity
      linarith
    · have e3 : tp 2 (1 / 2) z t = 0 := Set.indicator_of_notMem (by simpa using h) _
      rw [hG]; simp only
      rw [Set.indicator_of_notMem (by simpa using h), sub_zero, e2, e3, e4, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h3; ring
  rw [hF1.2, hG] at key
  rw [integral_sub i1 (i1.indicator measurableSet_Ioi), setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 sub] at key
  -- the split of the tail
  have i2 := i1.mono_set sub
  have e5 : ∫ t in Set.Ioi z, phi p v t / t ^ 2 = (∫ t in Set.Ioi z, (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) + ∫ t in Set.Ioi z, exp (-t ^ 2 / 2) / t ^ 2 := by
    rw [← integral_add i2 iN]; exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)
  have m2 : 2 / π * TI 2 (1 / 2) 0 = k0 ∧ TI 4 (1 / 2) 0 = 3 * TI 2 (1 / 2) 0 := by
    constructor
    · rw [show TI 2 (1 / 2) 0 = √(π / 2) by rw [TI, ← sq_gauss_int]; simp only [gauss_form], k0_eq_int, one_sub_gauss_int]
    · rw [TI_step0 2 half]; norm_num
  have m3 : TI 2 (1 / 2) z ≤ (z + 1 / z) * exp (-(1 / 2 * z ^ 2)) := by
    have h1 := TI_step 0 half z
    have h2 := TI0_tail half hz le_rfl
    norm_num at h1 h2 ⊢
    rw [h1]; have : exp (-(1 / 2 * z ^ 2)) / z = z⁻¹ * exp (-(1 / 2 * z ^ 2)) := by ring
    rw [this] at h2; linarith
  have hK : 0 < 2 / π := by positivity
  have k1 := mul_le_mul_of_nonneg_left key hK.le
  have k2 := mul_le_mul_of_nonneg_left nN hK.le
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m3 (mul_nonneg h4 hb0)) hK.le
  have k4 := mul_le_mul_of_nonneg_right hcs hb0
  rw [mul_sub, ← e1, m2.2] at k1
  have e6 : 2 / π * (b * (c.a4 * TI 2 (1 / 2) 0 + -c.a6 * (3 * TI 2 (1 / 2) 0) + -c.a4 * TI 2 (1 / 2) z)) =
      2 / π * TI 2 (1 / 2) 0 * (c.a4 - 3 * c.a6) * b - 2 / π * (c.a4 * b * TI 2 (1 / 2) z) := by ring
  rw [e6, m2.1] at k1
  rw [e5, mul_add]
  linarith

/-- (5.8) from numbers: `s ≥ √b₁`, `r ≥ √(p₀ b₁)`, `E ≥ e^(-5.78 / b₁)`, `E' ≥ e^(-.6097 / (p₀ b₁))`. -/
theorem tail_of {c : Consts} {s : Stage} (C : Char c) (S : Sparse c) (hcs : c.cs ≤ k0 * (c.a4 - 3 * c.a6)) (h4 : 0 ≤ c.a4) (h6 : 0 ≤ c.a6) (hcm : 0 ≤ c.cm) (h0 : 0 < c.p0) (hb1 : 0 < s.b1)
    {d q r E E' : ℝ} (hd : √c.p0 ≤ d) (hdt : 2 * d * c.cm ≤ s.td) (hq : √s.b1 ≤ q) (hr : √(c.p0 * s.b1) ≤ r)
    (h1 : s.b1 ≤ 5.78) (h2 : c.p0 * s.b1 ≤ 0.6097) (hE : exp (-(5.78 / s.b1)) ≤ E) (hE' : exp (-(0.6097 / (c.p0 * s.b1))) ≤ E')
    (fin : 0.63664 * c.cm * (r / 1.7) * E' + s.td * (0.63664 * (E * (q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4)))) ≤ s.tb * s.b1) : Tail c s := by
  intro n v p k hp hp0 hv hb hk hk1
  have hB := B4_pos' hv.unit
  set b := B4 v / p with hbd
  have hb0 : 0 < b := div_pos hB hp
  have hBb : B4 v = p * b := by rw [hbd]; field_simp
  obtain ⟨hL, hL2, hL1⟩ := LB_sq hB
  have hs := S n v p hp hp0 hv
  have hsp := sqrt_pos.2 hp
  have hsb := sqrt_pos.2 hb0
  have E0 : 0 < E := (exp_pos _).trans_le hE
  have E0' : 0 < E' := (exp_pos _).trans_le hE'
  have hK := K_lt
  have hK0 : 0 < 2 / π := by positivity
  have hd0 : 0 < d := (sqrt_pos.2 h0).trans_le hd
  have hpd : √p ≤ d := (sqrt_le_sqrt hp0).trans hd
  have hq0 : √b ≤ q := (sqrt_le_sqrt hb.2).trans hq
  have hq1 : 0 < q := hsb.trans_le hq0
  have hz : 2 * √p * LB v = 3.4 / √b := by
    rw [LB, hBb, sqrt_mul hp.le]; field_simp; norm_num
  have z0 : 0 < 3.4 / √b := by positivity
  have sb := sq_sqrt hb0.le
  have tl := tail_le C hcs h4 h6 hp hp0 hv z0
  rw [← hbd] at tl
  -- the exponentials
  have x1 : exp (-(1 / 2 * (3.4 / √b) ^ 2)) ≤ b / s.b1 * E := by
    have := exp_inv 1 hb0 hb.2 (by push_cast; linarith) hE
    rw [pow_one] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; rw [div_pow, sb]; ring
  have x2 : |cosP v (LB v)| ≤ b / s.b1 * E' := by
    have hbb : p * b ≤ c.p0 * s.b1 := mul_le_mul hp0 hb.2 hb0.le h0.le
    have := exp_inv 1 (mul_pos hp hb0) hbb (by push_cast; linarith) hE'
    rw [pow_one] at this
    refine (cosP_le hv.unit _).trans (le_trans (exp_le_exp.2 ?_) (this.trans ?_))
    · have e1 : B4 v * LB v ^ 4 = 2.89 * LB v ^ 2 := by rw [← hL2]; ring
      have e2 : LB v ^ 2 = 2.89 / (p * b) := by rw [← hBb, eq_div_iff hB.ne', mul_comm]; exact hL2
      rw [e1, e2]; refine le_of_sub_nonneg (le_of_le_of_eq (?_ : 0 ≤ (2.89 / 2 - 2.89 ^ 2 / 10 - 0.6097) / (p * b)) (by ring))
      have := mul_pos hp hb0; apply div_nonneg (by norm_num) this.le
    · refine mul_le_mul_of_nonneg_right ?_ E0'.le
      rw [div_le_div_iff₀ (mul_pos h0 hb1) hb1]
      have := mul_le_mul_of_nonneg_right hp0 (mul_pos hb0 hb1).le; linarith
  -- the algebraic factor of the tail
  have x3 : 1 / (3.4 / √b) ^ 3 + c.a4 * b * (3.4 / √b + 1 / (3.4 / √b)) ≤ q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4) := by
    have e : 1 / (3.4 / √b) ^ 3 + c.a4 * b * (3.4 / √b + 1 / (3.4 / √b)) = √b ^ 3 / 39.304 + c.a4 * (3.4 * √b + √b ^ 3 / 3.4) := by
      nth_rw 2 [← sb]; field_simp; ring
    rw [e]; gcongr
  have hR0 : 0 ≤ q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4) := by positivity
  have Rr : 2 / π * (exp (-(1 / 2 * (3.4 / √b) ^ 2)) * (1 / (3.4 / √b) ^ 3 + c.a4 * b * (3.4 / √b + 1 / (3.4 / √b)))) ≤
      b / s.b1 * (0.63664 * (E * (q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4)))) := by
    calc _ ≤ 0.63664 * (b / s.b1 * E * (q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4))) := by gcongr
      _ = _ := by ring
  have hdk : 2 * √p * k ≤ s.td := le_trans (by gcongr) hdt
  have hdk0 : 0 ≤ 2 * √p * k := by positivity
  set X := q ^ 3 / 39.304 + c.a4 * (3.4 * q + q ^ 3 / 3.4)
  have rest0 : 0 ≤ b / s.b1 * (0.63664 * (E * X)) := by positivity
  have part2 : 2 * √p * k * (2 / π) * ∫ t in Set.Ioi (2 * √p * LB v), phi p v t / t ^ 2 ≤ s.td * (del p v - c.cs * b) + s.td * (b / s.b1 * (0.63664 * (E * X))) := by
    rw [hz, mul_assoc, ← mul_add]
    refine (mul_le_mul_of_nonneg_left (tl.trans (by linarith)) hdk0).trans (mul_le_mul_of_nonneg_right hdk ?_)
    linarith
  have part1 : 2 / π * k * cosP v (LB v) / LB v ≤ b / s.b1 * (0.63664 * c.cm * (r / 1.7) * E') := by
    have hr0 : √(B4 v) ≤ r := by
      rw [hBb]; exact (sqrt_le_sqrt (mul_le_mul hp0 hb.2 hb0.le h0.le)).trans hr
    calc _ = 2 / π * k * cosP v (LB v) * (√(B4 v) / 1.7) := by rw [← hL1]; ring
      _ ≤ 2 / π * k * (b / s.b1 * E') * (√(B4 v) / 1.7) := by gcongr; exact (le_abs_self _).trans x2
      _ ≤ 0.63664 * c.cm * (b / s.b1 * E') * (r / 1.7) := by gcongr
      _ = _ := by ring
  have f := mul_le_mul_of_nonneg_left fin (div_pos hb0 hb1).le
  have e7 : b / s.b1 * (s.tb * s.b1) = s.tb * b := by field_simp
  rw [bdry]; rw [e7] at f; linarith

end
end Halfspace.Erasure.Wide

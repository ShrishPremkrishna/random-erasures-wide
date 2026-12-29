import Wide.StarThird
import Wide.StarHI

/-! # The third error at one frequency, by the four ranges of `u = t √b` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem cos_mid {u : ℝ} (h1 : 2 ≤ u) (h2 : u ≤ 4) : 1.4 ≤ 1 - cos u := by
  have h := cos_lower6 (u - π)
  rw [cos_sub_pi] at h
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  obtain ⟨y, hy⟩ : ∃ y, y = (u - π) ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 1.3034 := by rw [hy]; refine (sq_le_sq' (b := 1.1416) (by linarith) (by linarith)).trans (by norm_num)
  have h3 : 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 ≤ -cos u := by rw [hy]; refine le_trans (le_of_eq (by ring)) h
  have h4 : 0 ≤ y ^ 2 * (1.3034 - y) := mul_nonneg (sq_nonneg y) (by linarith)
  have h5 : 0 ≤ (1.3034 - y) * (0.5 - 0.0398 * (1.3034 + y)) := mul_nonneg (by linarith) (by linarith)
  norm_num at h4 h5 y1 ⊢; nlinarith only [h3, h4, h5, sq_nonneg y]

theorem cos_mid' {u : ℝ} (h1 : 4 ≤ u) (h2 : u ≤ 4.5) : 1.2 ≤ 1 - cos u := by
  have h := cos_lower6 (u - π)
  rw [cos_sub_pi] at h
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  obtain ⟨y, hy⟩ : ∃ y, y = (u - π) ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 1.8456 := by rw [hy]; refine (sq_le_sq' (b := 1.3585) (by linarith) (by linarith)).trans (by norm_num)
  have h3 : 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 ≤ -cos u := by rw [hy]; refine le_trans (le_of_eq (by ring)) h
  have h4 : 0 ≤ y ^ 2 * (1.8456 - y) := mul_nonneg (sq_nonneg y) (by linarith)
  have h5 : 0 ≤ (1.8456 - y) * (0.5 - 0.0391 * (1.8456 + y)) := mul_nonneg (by linarith) (by linarith)
  norm_num at h4 h5 y1 ⊢; nlinarith only [h3, h4, h5, sq_nonneg y]

theorem cos_small {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : 0.35 * u ^ 2 ≤ 1 - cos u := by
  have h := cos_up8 h0
  obtain ⟨y, hy⟩ : ∃ y, y = u ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 4 := by rw [hy]; nlinarith
  have h3 : cos u ≤ 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 := by rw [hy]; exact h.trans (le_of_eq (by ring))
  have h4 : 0 ≤ y ^ 3 * (4 - y) := mul_nonneg (by positivity) (by linarith)
  have h5 : 0 ≤ y * ((4 - y) * (0.0416 - 0.0012 * (4 + y))) := mul_nonneg y0 (mul_nonneg (by linarith) (by linarith))
  rw [← hy]; norm_num at h5 ⊢
  nlinarith only [h3, h4, h5, sq_nonneg y, y0, pow_nonneg y0 3]

/-- The multiplier near the end of the band. -/
theorem kk_end {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 0.892) : kk (π - w) ≤ w * (π - w) / 2.99 := by
  have p1 := pi_gt_d4
  refine (kk_up' h0 (by linarith)).trans ?_
  rw [le_div_iff₀ (by norm_num)]
  have : 0 ≤ w * (w * (0.892 - w)) := by have : 0 ≤ 0.892 - w := by linarith
                                         positivity
  have h2 := mul_pos h0 h0
  have h3 : w * 3.1415 ≤ w * π := by gcongr
  norm_num at *; nlinarith only [this, h2, h3, h0]

/-- The bound for the third error, divided by `√b`. -/
def hD (s : ℝ) : ℝ := s * (1 + 0.2202 * s ^ 2) * exp (-(0.2202 * s ^ 2))

def Bth (b t : ℝ) : ℝ := 0.00722 * (tp 6 0.428 0 t - tp 6 0.428 3.5 t) + 0.03452 * tp 4 0.322 3.5 t
  + (0.04634 * lp (2 / √b) (4 / √b) t + 0.10207 * lp (4 / √b) (4.5 / √b) t) + 0.0294 * rp hD (TS b) t

theorem hD_nn (s : ℝ) (hs : 0 < s) : 0 ≤ hD s := by unfold hD; positivity

theorem Bth_parts {b t : ℝ} (ht : 0 < t) : 0 ≤ tp 6 0.428 0 t - tp 6 0.428 3.5 t ∧ 0 ≤ tp 4 0.322 3.5 t ∧ 0 ≤ lp (2 / √b) (4 / √b) t ∧ 0 ≤ lp (4 / √b) (4.5 / √b) t ∧ 0 ≤ rp hD (TS b) t := by
  refine ⟨?_, tp_nonneg _ _ _ ht.le, lp_nn _ (by positivity) _, lp_nn _ (by positivity) _, rp_nn hD_nn _ _⟩
  rw [tp_of_lt ht, sub_nonneg]
  exact Set.indicator_le_self' (fun _ _ => by positivity) t

theorem Bth_nn {b t : ℝ} (ht : 0 < t) : 0 ≤ Bth b t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Bth_parts (b := b) ht
  unfold Bth; positivity

variable {v : Fin n → ℝ}

/-- `μ ≥ t²/2 - b t⁴/24`, and `μ ≤ t²/2`. -/
theorem damp_two (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : damp p v t ≤ t ^ 2 / 2 ∧ t ^ 2 / 2 - B4 v / p * t ^ 4 / 24 ≤ damp p v t := by
  have e : ∑ i, (t * v i) ^ 2 / 2 = t ^ 2 / 2 := by
    rw [show t ^ 2 / 2 = t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  constructor
  · rw [damp, ← e]; exact sum_le_sum fun i _ => (ph_range hp (by linarith) _).2.2
  · have h : ∀ i, (t * v i) ^ 2 / 2 - (t * v i) ^ 4 / (24 * p) ≤ 1 - |ph p (t * v i)| := fun i => by
      have h0 := fc_range hp hp1 (t * v i / √p)
      have e1 : ph p (t * v i) = fc p (t * v i / √p) := rfl
      rw [e1, abs_of_nonneg (by linarith), fc]
      have h1 := mul_le_mul_of_nonneg_left (cos_upper4 (t * v i / √p)) hp.le
      have h2 : p * ((t * v i / √p) ^ 2) = (t * v i) ^ 2 := by rw [div_pow, sq_sqrt hp.le]; field_simp
      have h3 : p * ((t * v i / √p) ^ 4) = (t * v i) ^ 4 / p := by
        rw [div_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, sq_sqrt hp.le]; field_simp
      have h4 : (t * v i) ^ 4 / (24 * p) = (t * v i) ^ 4 / p / 24 := by field_simp
      rw [h4]; linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
    rw [sum_sub_distrib, e, B4]; congr 1
    rw [sum_div, sum_mul, sum_div]; exact sum_congr rfl fun i _ => by field_simp

theorem third_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (pos : ∀ i, 0 ≤ v i) (hb : 0 < B4 v / p) (hb1 : B4 v / p ≤ 0.18) {t : ℝ} (ht : 0 < t) :
    km (t / TS (B4 v / p)) * (phi p v t - exp (-t ^ 2 / 2)) * (√((2 * damp p v t) ^ 3 / 6) * exp (2 / 25 * damp p v t)) ≤ t * (√(B4 v / p) * Bth (B4 v / p) t) := by
  have hd := damp_two hp hp1 hv t
  have hc := damp_ge hp (by linarith) hv pos hb ht.le
  have hph := (le_abs_self _).trans (phi_abs_le v p t)
  set b := B4 v / p with hbd
  have hT := TS_pos hb
  obtain ⟨P1, P2, P3, P4, P5⟩ := Bth_parts (b := b) ht
  set q := √b with hq
  have q0 : 0 < q := sqrt_pos.2 hb
  have qq : b = q ^ 2 := (sq_sqrt hb.le).symm
  have q1 : q ≤ 0.42427 := by rw [hq, sqrt_le_left (by norm_num)]; refine hb1.trans ?_; norm_num
  have hTq : TS b = 2 * π / q := rfl
  set k := km (t / TS b) with hk
  have k0 : 0 ≤ k := km_nn _
  have k1 : k ≤ 1 := km_le _
  rcases le_or_gt (TS b) t with ho | ho
  · rw [hk, km_out ((one_le_div hT).2 ho), zero_mul, zero_mul]; have := Bth_nn (b := b) ht; positivity
  have hu : t * q < 2 * π := by rw [hTq, lt_div_iff₀ q0] at ho; exact ho
  replace hc := hc hu.le
  set μ := damp p v t with hμ
  have μ0 : 0 ≤ μ := sum_nonneg fun i _ => (ph_range hp (by linarith) _).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = t ^ 2 / 2 - μ := ⟨_, rfl⟩
  have Δ0 : 0 ≤ Δ := by linarith
  have Δ1 : Δ ≤ b * t ^ 4 / 24 := by linarith
  set W := 1 - exp (-Δ) with hW
  have W0 : 0 ≤ W := by have := exp_le_one_iff.2 (neg_nonpos.2 Δ0); linarith
  have W1 : W ≤ 1 := by have := exp_pos (-Δ); linarith
  have g0 := gS_nn μ
  have H0 : k * (phi p v t - exp (-t ^ 2 / 2)) * (√((2 * μ) ^ 3 / 6) * exp (2 / 25 * μ)) ≤ k * W * (0.40825 * gS μ) := by
    have a1 : phi p v t - exp (-t ^ 2 / 2) ≤ exp (-μ) * W := by
      have : exp (-t ^ 2 / 2) = exp (-μ) * exp (-Δ) := by rw [← exp_add]; congr 1; rw [hΔ]; ring
      rw [this, hW]; linarith
    have a2 : √((2 * μ) ^ 3 / 6) = √((2 * μ) ^ 3) * √(1 / 6) := by rw [← sqrt_mul (by positivity)]; congr 1; ring
    have a3 : exp (-μ) * exp (2 / 25 * μ) = exp (-(23 / 25 * μ)) := by rw [← exp_add]; congr 1; ring
    calc _ ≤ k * (exp (-μ) * W) * (√((2 * μ) ^ 3) * √(1 / 6) * exp (2 / 25 * μ)) := by rw [a2]; gcongr
      _ = k * W * (√(1 / 6) * (√((2 * μ) ^ 3) * (exp (-μ) * exp (2 / 25 * μ)))) := by ring
      _ ≤ _ := by rw [a3, ← gS]; gcongr; exact s6
  refine H0.trans ?_
  unfold Bth
  rcases le_or_gt t 3.5 with hA | hA
  · -- low frequencies
    have t2 : 0 < t ^ 2 := by positivity
    have t12 : t ^ 2 ≤ 12.25 := by refine (pow_le_pow_left₀ ht.le hA 2).trans (by norm_num)
    have D2 : Δ ≤ 0.0075 * t ^ 4 := by
      have : b * t ^ 4 ≤ 0.18 * t ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    have a1 : √((2 * μ) ^ 3) ≤ t ^ 3 * exp (-(3 * Δ / t ^ 2)) := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h1 : 2 * μ ≤ t ^ 2 * exp (-(2 * Δ / t ^ 2)) := by
        have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2 * Δ / t ^ 2))) t2.le
        refine le_trans (le_of_eq ?_) this; rw [hΔ]; field_simp; ring
      calc _ ≤ (t ^ 2 * exp (-(2 * Δ / t ^ 2))) ^ 3 := by gcongr
        _ = _ := by rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]; congr 1
                    · ring
                    · congr 1; push_cast; ring
    have a2 := one_sub_exp_le Δ0 (by
      have : t ^ 4 ≤ 12.25 ^ 2 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; gcongr
      norm_num at this D2 ⊢; linarith)
    have a3 : W * gS μ ≤ b * t ^ 4 / 24 * (t ^ 3 * exp (-(0.428 * t ^ 2))) := by
      calc _ ≤ (Δ * exp (-(Δ / 3))) * (t ^ 3 * exp (-(3 * Δ / t ^ 2)) * exp (-(23 / 25 * μ))) := by unfold gS; gcongr
        _ = Δ * (t ^ 3 * (exp (-(Δ / 3)) * exp (-(3 * Δ / t ^ 2)) * exp (-(23 / 25 * μ)))) := by ring
        _ ≤ _ := by
          rw [← exp_add, ← exp_add]; gcongr
          rw [show μ = t ^ 2 / 2 - Δ by rw [hΔ]; ring]
          have h1 : (0.587 - 3 / t ^ 2) * Δ ≤ 0.032 * t ^ 2 := by
            have e1 : (0.587 - 3 / t ^ 2) * Δ = (0.587 * t ^ 2 - 3) * Δ / t ^ 2 := by field_simp
            rw [e1, div_le_iff₀ t2]
            have : (0.587 * t ^ 2 - 3) * Δ ≤ 4.2 * Δ := by gcongr; norm_num at t12 ⊢; linarith
            norm_num at this D2 ⊢; nlinarith only [this, D2, pow_pos t2 2]
          have e2 : 3 * Δ / t ^ 2 = 3 / t ^ 2 * Δ := by ring
          rw [e2]; norm_num at h1 ⊢; linarith
    rw [tp_of_lt ht, show tp 6 0.428 3.5 t = 0 from Set.indicator_of_notMem (Set.notMem_Ioi.2 hA) _, sub_zero]
    set E := exp (-(0.428 * t ^ 2))
    have E0 : 0 < E := exp_pos _
    have a4 : k * W * (0.40825 * gS μ) ≤ t * (q * (0.00722 * (t ^ 6 * E))) := by
      calc _ = k * (0.40825 * (W * gS μ)) := by ring
        _ ≤ 1 * (0.40825 * (b * t ^ 4 / 24 * (t ^ 3 * E))) := by gcongr
        _ = 0.40825 / 24 * q * (q * (t ^ 7 * E)) := by rw [qq]; ring
        _ ≤ 0.40825 / 24 * 0.42427 * (q * (t ^ 7 * E)) := by gcongr
        _ ≤ 0.00722 * (q * (t ^ 7 * E)) := by gcongr; norm_num
        _ = _ := by ring
    refine a4.trans ?_
    gcongr
    have : 0 ≤ 0.03452 * tp 4 0.322 3.5 t + (0.04634 * lp (2 / q) (4 / q) t + 0.10207 * lp (4 / q) (4.5 / q) t) + 0.0294 * rp hD (TS b) t := by positivity
    linarith
  rcases le_or_gt (t * q) 2 with hB | hB
  · -- small angles
    have a0 : 0.35 * t ^ 2 ≤ μ := by
      refine le_trans ?_ hc
      rw [le_div_iff₀ hb]; have := cos_small (by positivity) hB
      rw [qq]; refine le_trans (le_of_eq (by ring)) this
    have t12 : 12.25 ≤ t ^ 2 := by refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hA.le 2)
    have a1 := gS_anti (by norm_num at t12 ⊢; linarith) a0
    have a2 : gS (0.35 * t ^ 2) ≤ 0.5857 * t ^ 3 * exp (-(0.322 * t ^ 2)) := by
      unfold gS
      have : √((2 * (0.35 * t ^ 2)) ^ 3) ≤ 0.5857 * t ^ 3 := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [show (2 * (0.35 * t ^ 2)) ^ 3 = 0.343 * t ^ 6 by ring, show (0.5857 * t ^ 3) ^ 2 = 0.5857 ^ 2 * t ^ 6 by ring]; gcongr; norm_num
      rw [show 23 / 25 * (0.35 * t ^ 2) = 0.322 * t ^ 2 by ring]; gcongr
    have a3 : W ≤ 0.14434 * q * t ^ 2 := by
      refine (one_sub_exp_sqrt Δ0).trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      have e1 : (0.14434 * q * t ^ 2) ^ 2 = 0.14434 ^ 2 * (b * t ^ 4) := by rw [qq]; ring
      have : 0 < b * t ^ 4 := by positivity
      rw [e1]; norm_num; linarith
    rw [show tp 4 0.322 3.5 t = _ from tp_of_lt hA]
    set E := exp (-(0.322 * t ^ 2))
    have E0 : 0 < E := exp_pos _
    have a4 : k * W * (0.40825 * gS μ) ≤ t * (q * (0.03452 * (t ^ 4 * E))) := by
      calc _ ≤ 1 * (0.14434 * q * t ^ 2) * (0.40825 * (0.5857 * t ^ 3 * E)) := by gcongr; exact a1.trans a2
        _ = 0.14434 * 0.40825 * 0.5857 * (q * (t ^ 5 * E)) := by ring
        _ ≤ 0.03452 * (q * (t ^ 5 * E)) := by gcongr; norm_num
        _ = _ := by ring
    refine a4.trans ?_
    gcongr
    have : 0 ≤ 0.00722 * (tp 6 0.428 0 t - tp 6 0.428 3.5 t) + (0.04634 * lp (2 / q) (4 / q) t + 0.10207 * lp (4 / q) (4.5 / q) t) + 0.0294 * rp hD (TS b) t := by positivity
    linarith
  have mid : ∀ {c : ℝ}, 0 ≤ c → gS μ ≤ c * q → k * W * (0.40825 * gS μ) ≤ t * (q * (0.40825 * c * (1 / t))) := fun {c} hc h => by
    calc _ ≤ 1 * 1 * (0.40825 * (c * q)) := by gcongr
      _ = _ := by field_simp
  rcases le_or_gt (t * q) 4 with hC | hC
  · have a1 := gS_mid (h := 1.4) (c := 0.1135) (s := μ) (by norm_num) (by norm_num) hb hb1 (le_trans (by gcongr; exact cos_mid hB.le hC) hc) mid1
    refine (mid (by norm_num) a1).trans ?_
    have l1 : lp (2 / q) (4 / q) t = 1 / t := lp_of ((div_lt_iff₀ q0).2 hB) ((le_div_iff₀ q0).2 hC)
    rw [l1]
    gcongr
    have : 0 ≤ 0.00722 * (tp 6 0.428 0 t - tp 6 0.428 3.5 t) + 0.03452 * tp 4 0.322 3.5 t + 0.10207 * lp (4 / q) (4.5 / q) t + 0.0294 * rp hD (TS b) t := by positivity
    have h1 : 0 < 1 / t := by positivity
    generalize 1 / t = r at h1 ⊢
    norm_num at this ⊢; linarith
  rcases le_or_gt (t * q) 4.5 with hD' | hD'
  · have a1 := gS_mid (h := 1.2) (c := 0.25) (s := μ) (by norm_num) (by norm_num) hb hb1 (le_trans (by gcongr; exact cos_mid' hC.le hD') hc) mid2
    refine (mid (by norm_num) a1).trans ?_
    have l1 : lp (4 / q) (4.5 / q) t = 1 / t := lp_of ((div_lt_iff₀ q0).2 hC) ((le_div_iff₀ q0).2 hD')
    rw [l1]
    gcongr
    have : 0 ≤ 0.00722 * (tp 6 0.428 0 t - tp 6 0.428 3.5 t) + 0.03452 * tp 4 0.322 3.5 t + 0.04634 * lp (2 / q) (4 / q) t + 0.0294 * rp hD (TS b) t := by positivity
    have h1 : 0 < 1 / t := by positivity
    generalize 1 / t = r at h1 ⊢
    norm_num at this ⊢; linarith
  · -- the end of the band
    have p2 := pi_lt_d4
    obtain ⟨s, hs⟩ : ∃ s, s = TS b - t := ⟨_, rfl⟩
    have s0 : 0 < s := by linarith
    have e1 : s * q = 2 * π - t * q := by rw [hs, hTq]; field_simp
    have x1 : s * q ≤ 1.784 := by rw [e1]; norm_num at hD' ⊢; linarith
    have a0 : 0.367 * s ^ 2 ≤ μ := by
      refine le_trans ?_ hc
      have h1 := cos_upper4 (s * q)
      rw [show cos (t * q) = cos (s * q) by rw [e1, cos_two_pi_sub], le_div_iff₀ hb]
      have h2 : (s * q) ^ 2 ≤ 3.1827 := (pow_le_pow_left₀ (by positivity) x1 2).trans (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s * q))
      have e2 : 0.367 * s ^ 2 * b = 0.367 * (s * q) ^ 2 := by rw [qq]; ring
      rw [e2]; norm_num at h3 ⊢; nlinarith only [h1, h3, sq_nonneg (s * q)]
    have a1 : gS μ ≤ 2.03 * ((1 + 0.2202 * s ^ 2) * exp (-(0.2202 * s ^ 2))) := by
      refine (gS_le μ0).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (maj_anti (by positivity) a0).trans (le_of_eq ?_)
      congr 1
      · ring
      · congr 1; ring
    have a2 : k ≤ b * t * s / 11.96 := by
      have h1 : k = kk (π - s * q / 2) := by
        rw [hk, km_in (by positivity) ((div_lt_one hT).2 ho)]; congr 1; rw [e1, hTq]; field_simp; ring
      rw [h1]
      refine (kk_end (by positivity) (by norm_num at x1 ⊢; linarith)).trans (le_of_eq ?_)
      rw [show π - s * q / 2 = t * q / 2 by rw [e1]; ring, qq]; ring
    rw [rp_of ht ho, ← hs, hD]
    set E := exp (-(0.2202 * s ^ 2))
    have E0 : 0 < E := exp_pos _
    have a4 : k * W * (0.40825 * gS μ) ≤ t * (q * (0.0294 * (s * (1 + 0.2202 * s ^ 2) * E))) := by
      calc _ ≤ b * t * s / 11.96 * 1 * (0.40825 * (2.03 * ((1 + 0.2202 * s ^ 2) * E))) := by gcongr
        _ = 0.40825 * 2.03 / 11.96 * q * (t * (q * (s * (1 + 0.2202 * s ^ 2) * E))) := by rw [qq]; ring
        _ ≤ 0.40825 * 2.03 / 11.96 * 0.42427 * (t * (q * (s * (1 + 0.2202 * s ^ 2) * E))) := by gcongr
        _ ≤ 0.0294 * (t * (q * (s * (1 + 0.2202 * s ^ 2) * E))) := by gcongr; norm_num
        _ = _ := by ring
    refine a4.trans ?_
    gcongr
    have : 0 ≤ 0.00722 * (tp 6 0.428 0 t - tp 6 0.428 3.5 t) + 0.03452 * tp 4 0.322 3.5 t + (0.04634 * lp (2 / q) (4 / q) t + 0.10207 * lp (4 / q) (4.5 / q) t) := by positivity
    linarith

end
end Halfspace.Erasure.Wide

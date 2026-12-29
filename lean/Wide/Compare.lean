import Wide.Tensor
import Wide.Cost
import Erasure.Scalar.Poly

/-! # The comparison of `H(U)` with the polynomial with the coefficients `d ^ (|S| - 1) H_S` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Scalar
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- A product of `a j + b j sg i` as a Walsh series. -/
theorem prod_walsh (a b : Fin n → ℝ) (x : Cube n) :
    (∏ j, ((a j : ℂ) + (b j * sg (x j) : ℝ) * Complex.I)).im = synth (fun S => ((Complex.I : ℂ) ^ S.card).im * ten univ a b S) x := by
  have h : ∏ j, ((a j : ℂ) + (b j * sg (x j) : ℝ) * Complex.I) = ∑ S : Finset (Fin n), Complex.I ^ S.card * ((ten univ a b S * walsh S x : ℝ) : ℂ) := by
    rw [prod_congr rfl fun j _ => add_comm _ _, prod_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    have e : ten univ a b S = (∏ j ∈ S, b j) * ∏ j ∈ univ \ S, a j := by
      rw [ten, ← prod_sdiff (subset_univ S), mul_comm]
      congr 1
      · exact prod_congr rfl fun j hj => by rw [ite_eq_left hj]
      · exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_sdiff.1 hj).2]
    rw [e, prod_mul_distrib, prod_const, walsh]; push_cast; rw [prod_mul_distrib]; ring
  rw [h, Complex.im_sum, synth]
  refine sum_congr rfl fun S _ => ?_
  rw [Complex.im_mul_ofReal]; ring

theorem gf_split (a s : ℝ) (hs : s = 1 ∨ s = -1) : gf (a * s) = ((exp (a ^ 2 / 2) * cos a : ℝ) : ℂ) + (exp (a ^ 2 / 2) * sin a * s : ℝ) * Complex.I := by
  apply Complex.ext
  · rw [gf_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rcases hs with rfl | rfl
    · rw [mul_one]
    · rw [mul_neg_one, neg_sq, cos_neg]
  · rw [gf_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rcases hs with rfl | rfl
    · rw [mul_one, mul_one]
    · rw [mul_neg_one, neg_sq, sin_neg]; ring

/-- The difference of the two products as a Walsh series. -/
theorem Dw_synth (w : Fin n → ℝ) (x : Cube n) :
    (Scalar.Dw w x).im = synth (fun S => ((Complex.I : ℂ) ^ S.card).im * (ten univ (fun _ => 1) w S - ten univ (fun j => exp (w j ^ 2 / 2) * cos (w j)) (fun j => exp (w j ^ 2 / 2) * sin (w j)) S)) x := by
  have h1 := prod_walsh (fun _ => 1) w x
  have h2 := prod_walsh (fun j => exp (w j ^ 2 / 2) * cos (w j)) (fun j => exp (w j ^ 2 / 2) * sin (w j)) x
  rw [Scalar.Dw, Complex.sub_im, prod_congr rfl fun j _ => gf_split (w j) (sg (x j)) (by cases x j <;> simp [sg]), h2]
  simp only [Complex.ofReal_one] at h1
  rw [h1, synth, synth, synth, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring

set_option maxHeartbeats 800000 in
/-- The weighted norm of the difference, `β = 5/4`. -/
theorem Dw_norm2 (w : Fin n → ℝ) : ∑ S : Finset (Fin n), (25 / 16 : ℝ) ^ S.card *
    (((Complex.I : ℂ) ^ S.card).im * (ten univ (fun _ => 1) w S - ten univ (fun j => exp (w j ^ 2 / 2) * cos (w j)) (fun j => exp (w j ^ 2 / 2) * sin (w j)) S)) ^ 2 ≤
      ((∑ j, 5 / 12 * |w j| ^ 3) * exp (25 / 32 * ∑ j, w j ^ 2)) ^ 2 := by
  set u : Fin n → ℝ := fun j => exp (w j ^ 2 / 2) * cos (w j)
  set u' : Fin n → ℝ := fun j => exp (w j ^ 2 / 2) * sin (w j)
  have hM : ∀ a : ℝ, exp (25 / 32 * a ^ 2) ^ 2 = exp (25 / 16 * a ^ 2) := fun a => by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have key := ten_diff (univ : Finset (Fin n)) (u0 := fun _ => 1) (u1 := fun j => 5 / 4 * w j) (w0 := u) (w1 := fun j => 5 / 4 * u' j) (M := fun j => exp (25 / 32 * w j ^ 2)) (δ := fun j => 5 / 12 * |w j| ^ 3)
    (fun j => (exp_pos _).le) (fun j => by positivity) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have es : ∑ j, 25 / 32 * w j ^ 2 = 25 / 32 * ∑ j, w j ^ 2 := (mul_sum _ _ _).symm
    rw [powerset_univ, ← exp_sum, es] at key
    refine le_trans (sum_le_sum fun S _ => ?_) key
    rw [ten_smul, ten_smul, ← mul_sub, mul_pow, mul_pow, ← pow_mul, mul_comm S.card, pow_mul, show ((5 : ℝ) / 4) ^ 2 = 25 / 16 by norm_num]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (by positivity)
    have := im_I_pow S.card
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  · rw [hM]; have := add_one_le_exp (25 / 16 * w j ^ 2); linarith
  · rw [hM]
    have e : u j ^ 2 + (5 / 4 * u' j) ^ 2 = exp (w j ^ 2) * (1 + 9 / 16 * sin (w j) ^ 2) := by
      have : exp (w j ^ 2 / 2) ^ 2 = exp (w j ^ 2) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
      simp only [u, u', mul_pow, this]; rw [cos_sq']; ring
    have h1 : sin (w j) ^ 2 ≤ w j ^ 2 := sq_le_sq.2 abs_sin_le_abs
    have h2 := add_one_le_exp (9 / 16 * w j ^ 2)
    rw [e, show 25 / 16 * w j ^ 2 = w j ^ 2 + 9 / 16 * w j ^ 2 by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  · have h1 := change_norm (w j)
    have h2 : ‖(1 + w j * Complex.I : ℂ) - gf (w j)‖ ^ 2 = (1 - u j) ^ 2 + (w j - u' j) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, gf_re, gf_im]; simp [u, u']; ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [h2] at h3
    have h4 : exp (w j ^ 2 / 2) ≤ exp (25 / 32 * w j ^ 2) := exp_le_exp.2 (by linarith [sq_nonneg (w j)])
    calc _ ≤ 25 / 16 * ((1 - u j) ^ 2 + (w j - u' j) ^ 2) := by nlinarith [sq_nonneg (1 - u j)]
      _ ≤ 25 / 16 * (|w j| ^ 3 / 3 * exp (w j ^ 2 / 2)) ^ 2 := by gcongr
      _ = (5 / 12 * |w j| ^ 3 * exp (w j ^ 2 / 2)) ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- `H(U) = Q1 (d U / √(1 - p)) / d`. -/
theorem hn_Q1 (hp : 0 < p) (hp1 : p < 1) (u : ℝ) : √p * (k0 / √(1 - p) * hn p u) = Q1 (√p * u / √(1 - √p ^ 2)) := by
  rw [sq_sqrt hp.le]
  have he : 0 < √(1 - p) := sqrt_pos.2 (by linarith)
  have hd : ∀ x, HasDerivAt (fun u => √p * (k0 / √(1 - p) * hn p u) - Q1 (√p * u / √(1 - p))) 0 x := fun x => by
    have h1 : HasDerivAt (hn p) (exp (-(p / (1 - p) * x ^ 2 / 2))) x :=
      intervalIntegral.integral_hasDerivAt_right (hn_int p 0 x) (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (Continuous.continuousAt (by fun_prop))
    have h2 := (Q1_deriv (√p * x / √(1 - p))).comp x (((hasDerivAt_id x).const_mul √p).div_const √(1 - p))
    refine (((h1.const_mul (k0 / √(1 - p))).const_mul √p).sub h2).congr_deriv ?_
    have : -(√p * x / √(1 - p)) ^ 2 / 2 = -(p / (1 - p) * x ^ 2 / 2) := by
      rw [div_pow, mul_pow, sq_sqrt hp.le, sq_sqrt (by linarith)]; ring
    simp only [this]; ring
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) u 0
  simp only [hn_zero, mul_zero, zero_div, Q1_zero, sub_zero] at this; linarith

/-- The comparison. -/
theorem compare_of {c : Consts} (h0 : c.p0 ≤ 1 / 4) {d e : ℝ} (hd : √c.p0 ≤ d) (he : 0 < e) (hd2 : e ^ 2 ≤ 1 - 25 / 16 * d ^ 2) (hc : 5 / 12 * 0.798 * d ≤ c.cH * e ^ 3) : Compare c := by
  intro n v p hp hp0 hv
  have hp1 : p < 1 := by linarith
  have sp := sqrt_pos.2 hp
  have sp2 := sq_sqrt hp.le
  have sp1 : √p < 1 := by rw [sqrt_lt' one_pos]; linarith
  have hpd : √p ≤ d := (sqrt_le_sqrt hp0).trans hd
  set F : Cube n → ℝ := fun x => k0 / √(1 - p) * hn p (lin v x) with hF
  set co : ℝ → Finset (Fin n) → ℝ := fun t S => ((Complex.I : ℂ) ^ S.card).im * (ten univ (fun _ => 1) (tw √p v t) S -
    ten univ (fun j => exp (tw √p v t j ^ 2 / 2) * cos (tw √p v t j)) (fun j => exp (tw √p v t j ^ 2 / 2) * sin (tw √p v t j)) S) with hco
  -- the coefficients of the error
  have cR : ∀ S, coeff (Rz √p v) S = -√p * (coeff F S - √p ^ (S.card - 1) * Hc v S) := fun S => by
    have e : ∀ x, Rz √p v x = H (fun i => √p * v i) x - √p * F x := fun x => by rw [Rz, ← hn_Q1 hp hp1]
    have e2 : coeff (fun x => √p * F x) S = √p * coeff F S := by rw [coeff, coeff, ← Ex_mul_left]; exact Ex_congr fun x => by ring
    rw [show Rz √p v = fun x => H (fun i => √p * v i) x - √p * F x from funext e, coeff_sub, e2, coeff_H, Hc_mul]
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [Hc, h, gam]; ring
    · nth_rw 1 [show S.card = S.card - 1 + 1 by omega]; rw [pow_succ]; ring
  have cI : ∀ S, IntegrableOn (fun t => co t S / t * exp (-t ^ 2 / 2)) (Set.Ioi 0) ∧ coeff (Rz √p v) S = 2 / π * ∫ t in Set.Ioi (0 : ℝ), co t S / t * exp (-t ^ 2 / 2) := fun S => by
    have h := Ex_integral (f := fun x t => Ri √p v x t * walsh S x) fun x => (R_eq sp sp1 hv.unit x).1.mul_const _
    have e : ∀ t, (Ex fun x => Ri √p v x t * walsh S x) = co t S / t * exp (-t ^ 2 / 2) := fun t => by
      have e1 : ∀ x, Ri √p v x t * walsh S x = (1 / t * exp (-t ^ 2 / 2)) * (synth (co t) x * walsh S x) := fun x => by rw [Ri, Dw_synth]; ring
      have e2 := coeff_synth (co t) S
      rw [coeff] at e2
      rw [Ex_congr e1, Ex_mul_left, e2]; ring
    simp only [e] at h
    refine ⟨h.1, ?_⟩
    rw [← h.2, coeff, ← Ex_mul_left]
    exact Ex_congr fun x => by rw [(R_eq sp sp1 hv.unit x).2, integral_mul_const]; ring
  -- the bound at one frequency
  have hv3 := cube_sum v hv.unit
  have a0 : 0 < 1 - 25 / 16 * p := by linarith
  set a := 1 - 25 / 16 * p with ha
  have pt : ∀ t, 0 < t → ∑ S : Finset (Fin n), (25 / 16 : ℝ) ^ S.card * co t S ^ 2 ≤ (5 / 12 * √p ^ 3 * √(B4 v) * t ^ 3 * exp (25 / 32 * (p * t ^ 2))) ^ 2 := fun t ht => by
    refine (Dw_norm2 (tw √p v t)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have e1 : ∑ j, 5 / 12 * |tw √p v t j| ^ 3 = 5 / 12 * √p ^ 3 * t ^ 3 * ∑ j, |v j| ^ 3 := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [tw, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos sp]; ring
    have e2 : ∑ j, tw √p v t j ^ 2 = p * t ^ 2 := by
      have : ∀ j, tw √p v t j ^ 2 = p * t ^ 2 * v j ^ 2 := fun j => by rw [tw, mul_pow, mul_pow, sp2]; ring
      rw [sum_congr rfl fun j _ => this j, ← mul_sum, hv.unit, mul_one]
    rw [e1, e2]
    calc _ ≤ 5 / 12 * √p ^ 3 * t ^ 3 * √(B4 v) * exp (25 / 32 * (p * t ^ 2)) := by gcongr
      _ = _ := by ring
  -- duality
  set ω : Finset (Fin n) → ℝ := fun S => (25 / 16 : ℝ) ^ (S.card - 3)
  set X := ∑ S : Finset (Fin n), ω S * coeff (Rz √p v) S ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun S _ => by positivity
  have hωc : ∀ S, ω S ≤ (25 / 16 : ℝ) ^ S.card := fun S => pow_le_pow_right₀ (by norm_num) (by omega)
  have m2 := second a0
  have i2 : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-(a / 2) * t ^ 2)) (Set.Ioi 0) := by
    have := TI_integrable 2 (L := 0) (show 0 < a / 2 by linarith)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  have main : X ≤ √X * (5 / 12 * √p ^ 3 * √(B4 v) * (k0 / √a ^ 3)) := by
    have e1 : X = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ∑ S : Finset (Fin n), ω S * coeff (Rz √p v) S * (co t S / t * exp (-t ^ 2 / 2)) := by
      rw [integral_finsetSum _ fun S _ => (cI S).1.const_mul _, mul_sum, hX]
      refine sum_congr rfl fun S _ => ?_
      rw [integral_const_mul]; nth_rw 1 [sq, (cI S).2]; ring
    have e2 : 2 / π * ∫ t in Set.Ioi (0 : ℝ), ∑ S : Finset (Fin n), ω S * coeff (Rz √p v) S * (co t S / t * exp (-t ^ 2 / 2)) ≤
        2 / π * ∫ t in Set.Ioi (0 : ℝ), √X * (5 / 12 * √p ^ 3 * √(B4 v)) * (t ^ 2 * exp (-(a / 2) * t ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_finsetSum _ fun S _ => (cI S).1.const_mul _) (i2.const_mul _) measurableSet_Ioi fun t ht => ?_) (by positivity)
      have ht : (0 : ℝ) < t := ht
      have c1 := sum_mul_le_sqrt_mul_sqrt univ (fun S : Finset (Fin n) => √(ω S) * coeff (Rz √p v) S) fun S => √(ω S) * co t S
      have w0 : ∀ S, 0 ≤ ω S := fun S => by positivity
      have f1 : ∀ S : Finset (Fin n), (√(ω S) * coeff (Rz √p v) S) ^ 2 = ω S * coeff (Rz √p v) S ^ 2 := fun S => by rw [mul_pow, sq_sqrt (w0 S)]
      have f2 : ∀ S : Finset (Fin n), (√(ω S) * co t S) ^ 2 = ω S * co t S ^ 2 := fun S => by rw [mul_pow, sq_sqrt (w0 S)]
      simp only [f1, f2] at c1
      have c2 : √(∑ S : Finset (Fin n), ω S * co t S ^ 2) ≤ 5 / 12 * √p ^ 3 * √(B4 v) * t ^ 3 * exp (25 / 32 * (p * t ^ 2)) := by
        rw [sqrt_le_left (by positivity)]
        exact (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hωc S) (sq_nonneg _)).trans (pt t ht)
      have c3 := c1.trans (mul_le_mul_of_nonneg_left c2 (sqrt_nonneg _))
      have e3 : ∑ S : Finset (Fin n), ω S * coeff (Rz √p v) S * (co t S / t * exp (-t ^ 2 / 2)) = (∑ S : Finset (Fin n), √(ω S) * coeff (Rz √p v) S * (√(ω S) * co t S)) * (1 / t * exp (-t ^ 2 / 2)) := by
        rw [sum_mul]; refine sum_congr rfl fun S _ => ?_
        have := mul_self_sqrt (w0 S)
        calc _ = (√(ω S) * √(ω S)) * coeff (Rz √p v) S * (co t S / t * exp (-t ^ 2 / 2)) := by rw [this]
          _ = _ := by ring
      rw [← hX] at c3
      rw [e3]
      refine (mul_le_mul_of_nonneg_right c3 (by positivity)).trans (le_of_eq ?_)
      have e4 : exp (-(a / 2) * t ^ 2) = exp (25 / 32 * (p * t ^ 2)) * exp (-t ^ 2 / 2) := by rw [← exp_add]; congr 1; rw [ha]; ring
      rw [e4]; field_simp
    rw [integral_const_mul] at e2
    calc X = _ := e1
      _ ≤ _ := e2
      _ = √X * (5 / 12 * √p ^ 3 * √(B4 v)) * (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-(a / 2) * t ^ 2)) := by ring
      _ = _ := by rw [m2]; ring
  have sX : √X ≤ 5 / 12 * √p ^ 3 * √(B4 v) * (k0 / √a ^ 3) := by
    have hk := k0_pos
    rcases (sqrt_nonneg X).eq_or_lt with h | h
    · rw [← h]; have := sqrt_pos.2 a0; positivity
    · refine le_of_mul_le_mul_left ?_ h; rw [mul_self_sqrt X0]; exact main
  -- back to `H(U)`
  have eX : √(∑ S : Finset (Fin n), (25 / 16 : ℝ) ^ (S.card - 3) * (coeff F S - √p ^ (S.card - 1) * Hc v S) ^ 2) = √X / √p := by
    rw [← sqrt_div X0, hX, sum_div]; congr 1
    refine sum_congr rfl fun S _ => ?_
    have hω : ω S = (25 / 16 : ℝ) ^ (S.card - 3) := rfl
    rw [cR, mul_pow, neg_sq, sp2, hω]; field_simp
  rw [eX, div_le_iff₀ sp]
  refine sX.trans ?_
  have hBb : √(B4 v) = √p * √(B4 v / p) := by rw [← sqrt_mul hp.le]; congr 1; field_simp
  have sa : 0 < √a := sqrt_pos.2 a0
  have hpd2 : p ≤ d ^ 2 := by rw [← sp2]; exact pow_le_pow_left₀ sp.le hpd 2
  have fin : 5 / 12 * √p * (k0 / √a ^ 3) ≤ c.cH := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have d0 : 0 < d := sp.trans_le hpd
    have b1 : e ^ 3 ≤ √a ^ 3 := pow_le_pow_left₀ he.le (le_sqrt_of_sq_le (by rw [ha]; linarith)) 3
    have c0 : 0 ≤ c.cH := by
      by_contra h; push Not at h
      have : c.cH * e ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      have : 0 < 5 / 12 * 0.798 * d := by positivity
      linarith
    calc 5 / 12 * √p * k0 ≤ 5 / 12 * d * 0.798 := by have := k0_pos; gcongr; exact k0_lt.le
      _ ≤ c.cH * e ^ 3 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 c0
  rw [hBb]
  have r0 : 0 ≤ √p ^ 3 * √(B4 v / p) := by positivity
  calc _ = 5 / 12 * √p * (k0 / √a ^ 3) * (√p ^ 3 * √(B4 v / p)) := by ring
    _ ≤ c.cH * (√p ^ 3 * √(B4 v / p)) := mul_le_mul_of_nonneg_right fin r0
    _ = _ := by rw [show √p ^ 3 = √p ^ 2 * √p by ring, sp2]; ring

theorem compareO : Compare rowO :=
  compare_of (d := 0.22361) (e := 0.9601) (by norm_num [rowO]) (by rw [sqrt_le_left (by norm_num)]; norm_num [rowO]) (by norm_num) (by norm_num) (by norm_num [rowO])

theorem compareB : Compare rowB :=
  compare_of (d := 0.141422) (e := 0.984) (by norm_num [rowB]) (by rw [sqrt_le_left (by norm_num)]; norm_num [rowB]) (by norm_num) (by norm_num) (by norm_num [rowB])

end
end Halfspace.Erasure.Wide

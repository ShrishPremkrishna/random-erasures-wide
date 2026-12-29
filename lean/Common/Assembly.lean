import Common.Interfaces

/-! # The identity and the main bound. No oddness here: the level 2 stays as a term. -/
namespace Halfspace.Erasure.OP
open Real Finset Noise ErasureStatement
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem residual_star {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 10) (L M : Finset (Fin n) → ℝ) :
    ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), d ^ A.card * (L A * M A) ≤ d ^ 3 * (starA L * starA M) := by
  set t := univ.filter fun A : Finset (Fin n) => 3 ≤ A.card
  have h2 : ∑ A ∈ t, d ^ A.card * (L A * M A) ≤ d ^ 3 * ∑ A ∈ t, (1 / 10 : ℝ) ^ (A.card - 3) * (|L A| * |M A|) := by
    rw [mul_sum]; refine sum_le_sum fun A hA => ?_
    have hA := (mem_filter.1 hA).2
    have h3 : d ^ A.card = d ^ 3 * d ^ (A.card - 3) := by rw [← pow_add]; congr 1; omega
    have h5 : L A * M A ≤ |L A| * |M A| := by rw [← abs_mul]; exact le_abs_self _
    calc _ ≤ d ^ A.card * (|L A| * |M A|) := by gcongr
      _ = d ^ 3 * (d ^ (A.card - 3) * (|L A| * |M A|)) := by rw [h3]; ring
      _ ≤ _ := by gcongr
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [starA, starA, ← sqrt_mul (sum_nonneg fun A _ => by positivity)]
  refine le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun A _ => by positivity) (fun A _ => by positivity) fun A _ => ?_)
  rw [mul_pow, mul_pow, sq_abs, sq_abs]; exact le_of_eq (by ring)

/-- The first moment of the predictor against `zq`. -/
theorem EQ_zq (hp : 0 < p) {g : Finset (Fin n) → Cube n → ℝ} (dep : ∀ I, Dep I (g I)) (v : Fin n → ℝ) :
    (EQ p fun I x => g I x * zq p v I x) = ∑ i, v i * qc p g {i} := by
  have hd := sqrt_pos.2 hp
  have e : ∀ I, (Ex fun x => g I x * zq p v I x) = ∑ i, v i * (coeff (g I) {i} / √p) := fun I => by
    have h1 : (Ex fun x => g I x * zq p v I x) = 1 / √p * Ex fun x => g I x * lin (restr v I) x := by
      rw [← Ex_mul_left]; exact Ex_congr fun x => by rw [zq]; ring
    rw [h1, Ex_mul_lin, dot, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← coeff_single, restr]
    split_ifs with h
    · ring
    · rw [coeff_dep (dep I) (by simpa using h)]; ring
  rw [EQ, EI_congr e, EI_sum]
  exact sum_congr rfl fun i _ => by rw [EI_mul_left, EI_div, qc, card_singleton, pow_one]

theorem Ex_lin (f : Cube n → ℝ) (v : Fin n → ℝ) : (Ex fun x => f x * lin v x) = ∑ i, v i * coeff f {i} := by
  rw [Ex_mul_lin, dot]; exact sum_congr rfl fun i _ => by rw [← coeff_single]

/-- The sum over the levels 0, 1, 2 and the rest. -/
theorem sum_lev3 (F : Finset (Fin n) → ℝ) :
    ∑ A, F A = F ∅ + ∑ i, F {i} + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), F A + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), F A := by
  rw [sum_sets, ← sum_filter_add_sum_filter_not (univ.filter fun A : Finset (Fin n) => 2 ≤ A.card) (fun A : Finset (Fin n) => A.card = 2), filter_filter, filter_filter, ← add_assoc]
  congr 1
  · congr 1; refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl; omega
  · refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl; omega

/-- The decomposition with coefficient one on `H`, and Cauchy's inequality from level 3. -/
theorem identity (hp : 0 < p) (hp1 : p ≤ 1 / 100) {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} (dep : ∀ I, Dep I (g I)) {v : Fin n → ℝ}
    (hv : ∑ i, v i ^ 2 = 1) {y : ℝ} (hq : ∀ i, qc p g {i} = y * v i) (h0 : coeff f ∅ = 0) :
    (EQ p fun I x => f x * g I x) ≤ (Ex fun x => f x * H (fun i => √p * v i) x) + (EQ p fun I x => g I x * H (restr v I) x) - J v √p
      + √p * (((Ex fun x => f x * lin v x) - k0) * (y - k0))
      + p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A
      + √p ^ 3 * (starA (fun A => coeff f A - Hc v A) * starA fun A => qc p g A - Hc v A) := by
  have hd := sqrt_pos.2 hp
  have e1 : (Ex fun x => f x * H (fun i => √p * v i) x) = ∑ A, √p ^ A.card * (coeff f A * Hc v A) := by
    rw [parseval]; exact sum_congr rfl fun A _ => by rw [coeff_H, Hc_mul]; ring
  have e2 : (EQ p fun I x => g I x * H (restr v I) x) = ∑ A, √p ^ A.card * (Hc v A * qc p g A) := by
    simp only [EQ, parseval, coeff_H]; rw [EI_sum]
    refine sum_congr rfl fun A _ => ?_
    have h1 : ∀ I, coeff (g I) A * Hc (restr v I) A = Hc v A * coeff (g I) A := fun I => by
      rw [Hc_restr]; split_ifs with h
      · ring
      · rw [coeff_dep (dep I) h]; ring
    rw [EI_congr h1, EI_mul_left, ← qc_mul hp]; ring
  set R : Finset (Fin n) → ℝ := fun A => √p ^ A.card * ((coeff f A - Hc v A) * (qc p g A - Hc v A)) with hR
  have e3 : (EQ p fun I x => f x * g I x) = (Ex fun x => f x * H (fun i => √p * v i) x) + (EQ p fun I x => g I x * H (restr v I) x)
      - J v √p + ∑ A, R A := by
    rw [EQ, corr_eq hp, e1, e2, J, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun A _ => by rw [hR]; ring
  have e4 := sum_lev3 R
  have e0 : R ∅ = 0 := by simp [hR, h0, Hc, gam]
  have e1' : ∑ i, R {i} = √p * (((Ex fun x => f x * lin v x) - k0) * (y - k0)) := by
    have h1 : ∀ i, R {i} = √p * (y - k0) * (v i * coeff f {i} - k0 * v i ^ 2) := fun i => by
      rw [hR]; simp only [card_singleton, pow_one, hq, Hc_single]; ring
    simp only [h1]; rw [← mul_sum, sum_sub_distrib, ← mul_sum, hv, Ex_lin]; ring
  have e5 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), R A = p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A := by
    rw [mul_sum]; refine sum_congr rfl fun A hA => ?_
    have hA := (mem_filter.1 hA).2
    rw [hR]; simp only; rw [Hc_even v (by rw [hA]; exact even_two), hA, sq_sqrt hp.le]; ring
  have e6 := residual_star hd.le (by rw [sqrt_le_left (by norm_num)]; linarith) (fun A => coeff f A - Hc v A) fun A => qc p g A - Hc v A
  rw [e3, e4, e5, e0, e1']; linarith

/-! ## The capped losses -/

theorem loss_nonneg {F z : ℝ} (hF : |F| ≤ 1) : 0 ≤ (1 - F * Real.sign z) * min |z| 2 ∧ (1 - F * Real.sign z) * min |z| 2 ≤ |z| - F * z := by
  have h := abs_le.1 hF
  have h2 : 0 ≤ min |z| 2 := le_min (abs_nonneg _) zero_le_two
  have h3 := min_le_left |z| 2
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [Real.sign_of_neg hz, abs_of_neg hz] at *
    constructor
    · exact mul_nonneg (by linarith [h.1]) h2
    · nlinarith [h.1]
  · subst hz; simp
  · rw [Real.sign_of_pos hz, abs_of_pos hz] at *
    constructor
    · exact mul_nonneg (by linarith [h.2]) h2
    · nlinarith [h.2]

theorem cap_nonneg {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (v : Fin n → ℝ) : 0 ≤ cap f v := Ex_nonneg fun x => (loss_nonneg (hf x)).1

theorem cap_le {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (v : Fin n → ℝ) : cap f v ≤ (Ex fun x => |lin v x|) - Ex fun x => f x * lin v x := by
  rw [← Ex_sub]; exact Ex_mono fun x => (loss_nonneg (hf x)).2

theorem EQ_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {F K : Finset (Fin n) → Cube n → ℝ} (h : ∀ I x, F I x ≤ K I x) : EQ p F ≤ EQ p K :=
  EI_mono h0 h1 fun I => Ex_mono fun x => h I x

theorem EQ_sub (F K : Finset (Fin n) → Cube n → ℝ) : (EQ p fun I x => F I x - K I x) = EQ p F - EQ p K := by
  simp only [EQ]; rw [← EI_sub]; exact EI_congr fun I => Ex_sub _ _

theorem capQ_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) (v : Fin n → ℝ) : 0 ≤ capQ p g v :=
  EI_nonneg h0 h1 fun I => Ex_nonneg fun x => (loss_nonneg (hg I x)).1

theorem capQ_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) (v : Fin n → ℝ) :
    capQ p g v ≤ (EQ p fun I x => |zq p v I x|) - EQ p fun I x => g I x * zq p v I x := by
  rw [← EQ_sub]; exact EQ_mono h0 h1 fun I x => (loss_nonneg (hg I x)).2

/-! ## The main bound -/

/-- What a counterexample provides: `x`, `y` are the lengths on level one. -/
structure Ctx (c : Consts) (p : ℝ) (f : Cube n → ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (y δ : ℝ) : Prop where
  hp : 0 < p
  hp0 : p ≤ c.p0
  hf : ∀ x, |f x| ≤ 1
  fmono : Monotone f
  f0 : coeff f ∅ = 0
  pred : Pred g
  dir : Dir p v
  hq : ∀ i, qc p g {i} = y * v i
  hb : B4 v / p ≤ c.b0
  hx : k0 + c.ca * B4 v - (Ex fun x => f x * lin v x) ≤ δ
  hy : k0 - y ≤ δ

/-- The main bound, with the level 2 as a term. Here `√b, √D, √D'` stand for the fourth sum and the two deficits. -/
theorem main_bound {c : Consts} {e δ : ℝ} (N : Numbers c e δ) (S : Steps c) {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {y : ℝ}
    (h : Ctx c p f g v y δ) :
    let b := B4 v / p; let β := √(Df c f v); let γ := √(Dg c p g v)
    0 < b ∧ 0 ≤ Df c f v ∧ 0 ≤ Dg c p g v ∧ (EQ p fun I x => f x * g I x) ≤ G √p + √p * (-(2 / π * c.cs) * b - c.cA * (β ^ 2 + γ ^ 2)
      + p * (k0 * c.ca + c.w) * b + (c.w1 + 1) * p ^ 2 * b + e * β * (e * γ + c.cs * k0 * b)
      + p * ((c.xB * (√p * √b) + c.xD * β) * (c.yb * √b + c.yD * γ))
      + √p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A) := by
  intro b β γ
  have hp := h.hp
  have hp0 := h.hp0
  have hp1 : p ≤ 1 / 100 := hp0.trans N.p0_le
  have hple : p ≤ 1 := by linarith
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hv := h.dir.unit
  have dir0 : Dir c.p0 v := ⟨hv, h.dir.pos, fun i => (h.dir.small i).trans (by linarith)⟩
  have hB : 0 < B4 v := by
    have := B4_pos hv
    refine lt_of_le_of_ne (B4_nonneg v) fun h0 => ?_
    rw [← h0, mul_zero] at this; linarith
  have hb : 0 < b := div_pos hB hp
  have hBb : B4 v = p * b := by simp only [b]; field_simp
  have hk := k0_pos
  have hk1 := k0_gt
  set X := Ex fun x => f x * lin v x with hX
  have hy1 : (EQ p fun I x => g I x * zq p v I x) = y := by
    rw [EQ_zq hp h.pred.dep]; simp only [h.hq]
    rw [show ∑ i, v i * (y * v i) = y * ∑ i, v i ^ 2 by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, hv, mul_one]
  have m1 := S.mean n v dir0
  have m2 := S.meanQ n v p hp hp0 h.dir
  have a0 := cap_nonneg h.hf v
  have a1 := cap_le h.hf v
  have c0 := capQ_nonneg hp.le hple h.pred.le v
  have c1 := capQ_le hp.le hple h.pred.le v
  have l1 := S.linear.1 n f v h.hf dir0
  have l2 := S.linear.2 n g v p hp hp0 h.pred h.dir h.hb
  rw [hy1] at c1 l2
  have Dfd : Df c f v = k0 + c.ca * B4 v - (Ex fun x => |lin v x|) + cap f v := rfl
  have Dgd : Dg c p g v = k0 * (1 - c.cs * b) - (EQ p fun I x => |zq p v I x|) + capQ p g v := rfl
  have bc : 0 ≤ k0 * (c.cs * b) := mul_nonneg hk.le (mul_nonneg N.cs_nn hb.le)
  set D := Df c f v with hDf
  set E := Dg c p g v with hDg
  have D0 : cap f v ≤ D := by linarith
  have E0 : capQ p g v ≤ E := by linarith
  have D1 : 0 ≤ D := a0.trans D0
  have E1 : 0 ≤ E := c0.trans E0
  have D2 : D ≤ δ := by linarith [h.hx]
  have E2 : E ≤ δ := by linarith [h.hy]
  refine ⟨hb, D1, E1, ?_⟩
  have sD := sq_sqrt D1
  have sE := sq_sqrt E1
  have hβ : 0 ≤ β := sqrt_nonneg _
  have hγ : 0 ≤ γ := sqrt_nonneg _
  have small : ∀ {A D : ℝ}, 0 ≤ D → A ≤ D → D ≤ δ → D + c.cL * √A ≤ e * √D := fun {A D} h0 h1 h2 => by
    have h3 : √A ≤ √D := sqrt_le_sqrt h1
    have h4 : √D ≤ √δ := sqrt_le_sqrt h2
    have h5 := sqrt_nonneg D
    calc D + c.cL * √A ≤ √δ * √D + c.cL * √D := by
          have : D = √D * √D := (mul_self_sqrt h0).symm
          have h6 : √D * √D ≤ √δ * √D := by gcongr
          have h7 := mul_le_mul_of_nonneg_left h3 N.cL_nn
          linarith
      _ = (√δ + c.cL) * √D := by ring
      _ ≤ e * √D := by gcongr; exact N.linear
  have q1 : k0 - X ≤ e * β := by
    have := small D1 D0 D2
    have h2 : 0 ≤ c.ca * B4 v := mul_nonneg N.ca_nn hB.le
    simp only [β]; linarith
  have q2 : k0 - y ≤ e * γ + c.cs * k0 * b := by
    have := small E1 E0 E2
    simp only [γ]; linarith
  have q0 : 0 ≤ k0 - y := by linarith
  have q3 : (X - k0) * (y - k0) ≤ e * β * (e * γ + c.cs * k0 * b) := by
    have h1 : 0 ≤ e * β := mul_nonneg N.e_nn hβ
    calc (X - k0) * (y - k0) = (k0 - X) * (k0 - y) := by ring
      _ ≤ e * β * (k0 - y) := by gcongr
      _ ≤ _ := by gcongr
  have t0 := identity hp hp1 (f := f) h.pred.dep hv h.hq h.f0
  have t1 := S.product n f v p hp hp0 h.hf h.fmono h.dir
  have t2 := S.productQ n g v p hp hp0 h.pred h.dir h.hb
  have t3 := S.collision n v √p hv hd (by rw [hd2]; exact hp0)
  have r1 := S.norm n f v h.hf dir0 (by
    rw [hBb, mul_comm]; have := h.hb; have hb0 : 0 ≤ c.b0 := hb.le.trans this; gcongr)
  have r2 := S.normQ n g v p hp hp0 h.pred h.dir h.hb
  have hsB : √(B4 v) = √p * √b := by rw [hBb, sqrt_mul hp.le]
  rw [hsB] at r1
  have r3 : starA (fun A => coeff f A - Hc v A) * starA (fun A => qc p g A - Hc v A) ≤ (c.xB * (√p * √b) + c.xD * β) * (c.yb * √b + c.yD * γ) := by
    refine mul_le_mul r1 r2 (sqrt_nonneg _) (add_nonneg (mul_nonneg N.xB_nn (by positivity)) (mul_nonneg N.xD_nn hβ))
  set st := starA (fun A => coeff f A - Hc v A) * starA (fun A => qc p g A - Hc v A)
  set T2 := ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A
  have e1 : √p ^ 3 * st = √p * (p * st) := by rw [show √p ^ 3 = √p * √p ^ 2 by ring, hd2]; ring
  have e2 : p * T2 = √p * (√p * T2) := by rw [← mul_assoc, mul_self_sqrt hp.le]
  have e3 : √p ^ 3 * B4 v = √p * (p ^ 2 * b) := by rw [show √p ^ 3 = √p * √p ^ 2 by ring, hd2, hBb]; ring
  rw [e1, e2, hX.symm] at t0
  rw [e3] at t3
  have r4 := mul_le_mul_of_nonneg_left r3 hp.le
  -- everything inside the bracket
  have hcA := N.cA_le
  have K1 : k0 ^ 2 = 2 / π := k0_sq
  have main : k0 * ((Ex fun x => |lin v x|) - k0) - c.cA * cap f v + c.w1 * p * B4 v
      + (k0 * ((EQ p fun I x => |zq p v I x|) - k0) - c.cA * capQ p g v + c.w * p * b) + p ^ 2 * b
      ≤ -(2 / π * c.cs) * b - c.cA * (β ^ 2 + γ ^ 2) + p * (k0 * c.ca + c.w) * b + (c.w1 + 1) * p ^ 2 * b := by
    have u1 : (Ex fun x => |lin v x|) = k0 + c.ca * (p * b) + cap f v - D := by rw [← hBb]; linarith
    have u2 : (EQ p fun I x => |zq p v I x|) = k0 * (1 - c.cs * b) + capQ p g v - E := by linarith
    have u3 : (k0 - c.cA) * cap f v ≤ (k0 - c.cA) * D := mul_le_mul_of_nonneg_left D0 (by linarith)
    have u4 : (k0 - c.cA) * capQ p g v ≤ (k0 - c.cA) * E := mul_le_mul_of_nonneg_left E0 (by linarith)
    simp only [β, γ]
    rw [u1, u2, sD, sE, hBb, ← K1]
    linarith
  have fin := mul_le_mul_of_nonneg_left (add_le_add (add_le_add main q3) r4) hd.le
  linarith

end
end Halfspace.Erasure.OP

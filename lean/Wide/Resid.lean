import Wide.Core
import Wide.Delta
import Common.Scalar.Means

/-! # (3.4): the residual `P = W - y / √q hn(U)` off the level 2, from the sparse norm (7.1) and the comparison of `H(U)` with its polynomial -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ} {c : Consts} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ}

/-- The fourth moment of `T`. -/
theorem fourth (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : (EI p fun I => Ex fun x => zq p v I x ^ 4) ≤ 3 + 3 * (B4 v / p) := by
  have h3 (I : Finset (Fin n)) : (Ex fun x => zq p v I x ^ 4) ≤ 3 * (uu p v I ^ 2 - 1) ^ 2 + 6 * uu p v I ^ 2 - 3 := by
    have e (x : Cube n) : zq p v I x ^ 4 = lin (restr v I) x ^ 4 / p ^ 2 := by
      rw [zq, div_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, sq_sqrt hp.le]
    have h4 := Ex_four (restr v I)
    have h5 : dot (restr v I) (restr v I) = msq v I := by rw [dot_self_eq, sum_restr v I two_ne_zero]; rfl
    have h6 : 0 ≤ ∑ i, restr v I i ^ 4 := sum_nonneg fun i _ => by positivity
    rw [h5] at h4
    rw [Ex_congr e, Ex_div, div_le_iff₀ (by positivity), uu_sq hp, h4]
    have : (3 * (msq v I / p - 1) ^ 2 + 6 * (msq v I / p) - 3) * p ^ 2 = 3 * msq v I ^ 2 := by field_simp; ring
    linarith
  refine (EI_mono hp.le hp1 h3).trans ?_
  rw [EI_sub, EI_add, EI_mul_left, EI_mul_left, EI_const, EI_uu_sq hp hv]
  linarith [EI_dev hp hp1 hv]

/-- The loss in the linear part. -/
theorem loss (hp : 0 < p) (hp1 : p ≤ 1) (hg : ∀ I x, |g I x| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (hb : B4 v / p ≤ 0.18) :
    (EQ p fun I x => |zq p v I x|) - (EQ p fun I x => g I x * zq p v I x) ≤ capQ p g v + 0.236 * √(capQ p g v) := by
  have A0 := capQ_nonneg hp.le hp1 hg v
  have fam : ∀ θ : ℝ, 0 < θ → (EQ p fun I x => |zq p v I x|) - (EQ p fun I x => g I x * zq p v I x) ≤ (1 + 16 * θ) * capQ p g v + 1 / (4096 * θ) * 3.54 := fun θ hθ => by
    have h1 := EI_mono hp.le hp1 fun I => linear_cube (hg I) (zq p v I) hθ
    rw [EI_sub, EI_add, EI_mul_left, EI_mul_left] at h1
    have h2 := fourth hp hp1 hv
    have h3 : 1 / (4096 * θ) * (EI p fun I => Ex fun x => zq p v I x ^ 4) ≤ 1 / (4096 * θ) * 3.54 := by gcongr; linarith
    unfold EQ capQ EQ; linarith
  set A := capQ p g v
  set X := (EQ p fun I x => |zq p v I x|) - (EQ p fun I x => g I x * zq p v I x)
  have h1 : X - A ≤ 2 * √(A * (0.118 ^ 2)) := le_two_sqrt (by positivity) fun θ hθ => by
    have := fam (θ * 0.118 ^ 2 / 16) (by positivity)
    have e : 1 / (4096 * (θ * 0.118 ^ 2 / 16)) * 3.54 ≤ 1 / θ := by
      rw [show 1 / (4096 * (θ * 0.118 ^ 2 / 16)) * 3.54 = 1 / θ * (3.54 / (256 * 0.118 ^ 2)) by field_simp; norm_num]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    linarith
  rw [sqrt_mul A0, sqrt_sq (by norm_num)] at h1; linarith

/-- `(κ - y)² ≤ (ρ + .236)² (D + cs b)` when `κ - y ≤ ρ²`. -/
theorem normal (hp : 0 < p) (hp1 : p ≤ 1) (hg : ∀ I x, |g I x| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (hb : B4 v / p ≤ 0.18) {y ρ : ℝ} (hρ : 0 ≤ ρ)
    (hy : (EQ p fun I x => g I x * zq p v I x) = y) (hs : 0 ≤ del p v) (hyn : k0 - y ≤ ρ ^ 2) :
    0 ≤ k0 - y ∧ (k0 - y) ^ 2 ≤ (ρ + 0.236) ^ 2 * (Dw c p g v + c.cs * (B4 v / p)) := by
  have A0 := capQ_nonneg hp.le hp1 hg v
  have h1 := capQ_le hp.le hp1 hg v
  have h2 := loss hp hp1 hg hv hb
  rw [hy] at h1 h2
  have e : Dw c p g v + c.cs * (B4 v / p) = del p v + capQ p g v := by rw [Dw]; ring
  have ed : del p v = k0 - EQ p fun I x => |zq p v I x| := rfl
  rw [e]
  set A := capQ p g v
  set δ := del p v
  have s0 := sqrt_nonneg (δ + A)
  have s2 := sq_sqrt (add_nonneg hs A0)
  have s3 : √A ≤ √(δ + A) := sqrt_le_sqrt (by linarith)
  have s4 : √(δ + A) ≤ ρ := by rw [sqrt_le_left hρ]; linarith
  have k : k0 - y ≤ (ρ + 0.236) * √(δ + A) := by
    have := mul_le_mul_of_nonneg_right s4 s0
    have e2 : √(δ + A) * √(δ + A) = δ + A := by rw [← sq]; exact s2
    linarith
  have k1 : 0 ≤ k0 - y := by linarith
  refine ⟨k1, (pow_le_pow_left₀ k1 k 2).trans (le_of_eq ?_)⟩
  rw [mul_pow, s2]

theorem cauchy3 {a b c w1 w2 w3 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (h : w1 + w2 + w3 = 1) : (a + b + c) ^ 2 ≤ a ^ 2 / w1 + b ^ 2 / w2 + c ^ 2 / w3 := by
  have e : a ^ 2 / w1 + b ^ 2 / w2 + c ^ 2 / w3 - (a + b + c) ^ 2 =
      w1 * w2 * (a / w1 - b / w2) ^ 2 + w1 * w3 * (a / w1 - c / w3) ^ 2 + w2 * w3 * (b / w2 - c / w3) ^ 2 := by
    have e1 : w1 = 1 - w2 - w3 := by linarith
    field_simp; rw [e1]; ring
  have : 0 ≤ w1 * w2 * (a / w1 - b / w2) ^ 2 + w1 * w3 * (a / w1 - c / w3) ^ 2 + w2 * w3 * (b / w2 - c / w3) ^ 2 := by positivity
  linarith

/-- The star norm of `H` with the weights of this proof. -/
theorem sqt_H (hv : ∑ i, v i ^ 2 = 1) : sqt (Hc v) ≤ 0.16 := by
  have h := H_star hv.le
  rw [star, sqrt_le_left (by norm_num)] at h
  refine le_trans (sum_le_sum fun S _ => ?_) (h.trans (by norm_num))
  rw [pow_mul]; gcongr; norm_num

/-- The square of (7.1). -/
theorem star_sq (hnn : 0 ≤ c.n1 ∧ 0 ≤ c.n2 ∧ 0 ≤ c.n3) {b D α : ℝ} (hb0 : 0 ≤ b) (D0 : 0 ≤ D)
    (st : √(sqt fun S => qc p g S - Hc v S) ≤ c.n1 * √b + 2 * √(c.n2 * (D + c.n3 * b))) (ha : 0 < α) (ha1 : α < 1) :
    sqt (fun A => qc p g A - Hc v A) ≤ c.n1 ^ 2 / α * b + 4 * c.n2 / (1 - α) * (D + c.n3 * b) := by
  obtain ⟨n1, n2, n3⟩ := hnn
  have q0 : 0 ≤ sqt (fun A => qc p g A - Hc v A) := sum_nonneg fun _ _ => by positivity
  have hE : 0 ≤ c.n2 * (D + c.n3 * b) := by positivity
  have b1 : 0 < 1 - α := by linarith
  rw [← sq_sqrt q0]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) st 2).trans ?_
  have e : c.n1 ^ 2 / α * b + 4 * c.n2 / (1 - α) * (D + c.n3 * b) = (c.n1 * √b) ^ 2 / α + (2 * √(c.n2 * (D + c.n3 * b))) ^ 2 / (1 - α) := by
    rw [mul_pow, mul_pow, sq_sqrt hb0, sq_sqrt hE]; ring
  rw [e]
  set A := c.n1 * √b
  set B := 2 * √(c.n2 * (D + c.n3 * b))
  have h1 : A ^ 2 / α + B ^ 2 / (1 - α) - (A + B) ^ 2 = α * (1 - α) * (A / α - B / (1 - α)) ^ 2 := by
    have := b1.ne'; field_simp; ring
  have h2 : 0 ≤ α * (1 - α) * (A / α - B / (1 - α)) ^ 2 := by positivity
  linarith

set_option maxHeartbeats 600000 in
/-- (3.4). The weights `w`, `α` are those of Cauchy's inequality. -/
theorem residual_of (T : Star c) (M : Compare c) (S : Sparse c) (h0 : c.p0 ≤ 0.0512) (hbn : c.bn ≤ 0.18) (hcs : 0 ≤ c.cs) (hnn : 0 ≤ c.n1 ∧ 0 ≤ c.n2 ∧ 0 ≤ c.n3)
    {ρ w1 w2 w3 α : ℝ} (hρ : 0 ≤ ρ) (hyn : c.yn ≤ ρ ^ 2) (hyn1 : c.yn ≤ 0.79) (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (hw : w1 + w2 + w3 = 1) (ha : 0 < α) (ha1 : α < 1)
    (r1 : (c.n1 ^ 2 / α + 4 * c.n2 * c.n3 / (1 - α)) / w1 + 0.16 * 1.571 * (ρ + 0.236) ^ 2 * c.cs / w2 + c.cH ^ 2 / w3 ≤ c.r1)
    (r2 : 4 * c.n2 / (1 - α) / w1 + 0.16 * 1.571 * (ρ + 0.236) ^ 2 / w2 ≤ c.r2) : Residual c := by
  intro n g v p y hp hp0 hg hv hb hq hy
  have hp1 : p ≤ 1 := by linarith
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hk := k0_pos
  have hk2 : k0 ^ 2 = 2 / π := k0_sq
  have hb0 : 0 < B4 v / p := div_pos (B4_pos' hv.unit) hp
  have y1 := EQ_zq' hp hg hv.unit hq
  have sp := S n v p hp hp0 hv
  have cb := mul_nonneg hcs hb0.le
  obtain ⟨z0, z1⟩ := normal (c := c) hp hp1 hg.le hv.unit (hb.trans hbn) hρ y1 (by linarith) (hy.trans hyn)
  have st := T n g v p hp hp0 hg hv hb
  have cm := M n v p hp hp0 hv
  set b := B4 v / p with hbd
  set D := Dw c p g v with hD
  have D0 : 0 ≤ D := by have := capQ_nonneg hp.le hp1 hg.le v; rw [hD, Dw]; linarith
  set F : Cube n → ℝ := fun x => k0 / √(1 - p) * hn p (lin v x) with hF
  set t : Finset (Fin n) → ℝ := fun A => coeff F A - √p ^ (A.card - 1) * Hc v A with ht
  set l := y / k0 with hl
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hk]; linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith [k0_gt]) hk.le
  have cP : ∀ A, coeff (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) A = coeff (Wm p g) A - l * coeff F A := fun A => by
    rw [coeff_sub]; congr 1
    rw [coeff, coeff, ← Ex_mul_left]; refine Ex_congr fun x => ?_
    rw [hF, hl]; field_simp
  -- one coefficient
  have one : ∀ A : Finset (Fin n), A.card ≠ 2 → (25 / 16 : ℝ) ^ (A.card - 3) * coeff (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) A ^ 2 ≤
      p ^ 2 / w1 * (if 3 ≤ A.card then (2 / 25 : ℝ) ^ (A.card - 3) * (qc p g A - Hc v A) ^ 2 else 0) +
      p ^ 2 * (1 - l) ^ 2 / w2 * (if 3 ≤ A.card then (2 / 25 : ℝ) ^ (A.card - 3) * Hc v A ^ 2 else 0) + 1 / w3 * ((25 / 16 : ℝ) ^ (A.card - 3) * t A ^ 2) := fun A hA => by
    have w0 : (0 : ℝ) < (25 / 16) ^ (A.card - 3) := by positivity
    have tl : (l * t A) ^ 2 ≤ t A ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hl0 hl1)
    rcases Nat.lt_or_ge A.card 3 with h | h
    · -- levels 0 and 1
      have e : coeff (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) A = -(l * t A) := by
        rw [cP, coeff_Wm hp]
        rcases Nat.lt_or_ge A.card 1 with h' | h'
        · have : A = ∅ := card_eq_zero.1 (by omega)
          subst this; simp only [ht, ite_true, Hc, card_empty, gam]; ring
        · obtain ⟨i, rfl⟩ := card_eq_one.1 (show A.card = 1 by omega)
          have ne : ({i} : Finset (Fin n)) ≠ ∅ := by simp
          simp only [ht, card_singleton, Hc_single, ne, ite_false, hq, hl]; field_simp; ring
      rw [e, neg_sq, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero, zero_add, zero_add]
      have w31 : w3 ≤ 1 := by linarith
      calc _ ≤ (25 / 16 : ℝ) ^ (A.card - 3) * t A ^ 2 := by gcongr
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ h3]; linarith)
    · have hne : A ≠ ∅ := fun h' => by rw [h'] at h; simp at h
      have e : coeff (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) A =
          √p ^ (A.card - 1) * (qc p g A - Hc v A) + √p ^ (A.card - 1) * ((1 - l) * Hc v A) + -(l * t A) := by
        rw [cP, coeff_Wm hp, ite_eq_right hne]; simp only [ht]; ring
      have pw : (25 / 16 : ℝ) ^ (A.card - 3) * (√p ^ (A.card - 1)) ^ 2 ≤ p ^ 2 * (2 / 25) ^ (A.card - 3) := by
        rw [← pow_mul, mul_comm (A.card - 1), pow_mul, hd2, show A.card - 1 = A.card - 3 + 2 by omega, pow_add, ← mul_assoc, ← mul_pow, mul_comm]
        gcongr; linarith
      rw [e, ite_eq_left h, ite_eq_left h]
      have c3 := cauchy3 (a := √p ^ (A.card - 1) * (qc p g A - Hc v A)) (b := √p ^ (A.card - 1) * ((1 - l) * Hc v A)) (c := -(l * t A)) h1 h2 h3 hw
      refine (mul_le_mul_of_nonneg_left c3 w0.le).trans ?_
      have q1 := mul_le_mul_of_nonneg_right pw (show 0 ≤ (qc p g A - Hc v A) ^ 2 / w1 by positivity)
      have q2 := mul_le_mul_of_nonneg_right pw (show 0 ≤ ((1 - l) * Hc v A) ^ 2 / w2 by positivity)
      have q3 := mul_le_mul_of_nonneg_left tl (show 0 ≤ (25 / 16 : ℝ) ^ (A.card - 3) / w3 by positivity)
      refine le_trans (le_of_eq ?_) (add_le_add (add_le_add q1 q2) q3 |>.trans (le_of_eq ?_))
      · ring
      · ring
  -- the sums
  have s0 : sqp (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) ≤ p ^ 2 / w1 * sqt (fun A => qc p g A - Hc v A) + p ^ 2 * (1 - l) ^ 2 / w2 * sqt (Hc v)
      + 1 / w3 * ∑ A : Finset (Fin n), (25 / 16 : ℝ) ^ (A.card - 3) * t A ^ 2 := by
    rw [sqp, sqt, sqt, sum_filter _ (fun A : Finset (Fin n) => (2 / 25 : ℝ) ^ (A.card - 3) * (qc p g A - Hc v A) ^ 2), sum_filter _ (fun A : Finset (Fin n) => (2 / 25 : ℝ) ^ (A.card - 3) * Hc v A ^ 2),
      mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine (sum_le_sum fun A hA => one A (mem_filter.1 hA).2).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => ?_)
    have : 0 ≤ p ^ 2 / w1 := by positivity
    have : 0 ≤ p ^ 2 * (1 - l) ^ 2 / w2 := by positivity
    split_ifs <;> positivity
  have s1 := star_sq (g := g) (v := v) (p := p) hnn hb0.le D0 st ha ha1
  have s2 : (1 - l) ^ 2 * sqt (Hc v) ≤ 0.16 * 1.571 * (ρ + 0.236) ^ 2 * (D + c.cs * b) := by
    have e : (1 - l) ^ 2 = (k0 - y) ^ 2 * (π / 2) := by
      have : π / 2 = 1 / k0 ^ 2 := by rw [hk2]; field_simp
      rw [this, hl]; field_simp
    have hpi : π / 2 ≤ 1.571 := by linarith [pi_lt_d4]
    have q0 : 0 ≤ sqt (Hc v) := sum_nonneg fun _ _ => by positivity
    have q1 : 0 ≤ D + c.cs * b := by linarith
    calc _ ≤ (ρ + 0.236) ^ 2 * (D + c.cs * b) * 1.571 * 0.16 := by rw [e]; gcongr; exact sqt_H hv.unit
      _ = _ := by ring
  have s3 : ∑ A : Finset (Fin n), (25 / 16 : ℝ) ^ (A.card - 3) * t A ^ 2 ≤ c.cH ^ 2 * p ^ 2 * b := by
    have q0 : 0 ≤ ∑ A : Finset (Fin n), (25 / 16 : ℝ) ^ (A.card - 3) * t A ^ 2 := sum_nonneg fun _ _ => by positivity
    rw [← sq_sqrt q0]
    have q1 := pow_le_pow_left₀ (sqrt_nonneg _) cm 2
    rw [mul_pow, mul_pow, sq_sqrt hb0.le] at q1; exact q1
  refine s0.trans ?_
  have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ p ^ 2 / w1 by positivity)
  have t2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ p ^ 2 / w2 by positivity)
  have t3 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ 1 / w3 by positivity)
  have u1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r1 hb0.le) (sq_nonneg p)
  have u2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r2 D0) (sq_nonneg p)
  calc _ ≤ p ^ 2 / w1 * (c.n1 ^ 2 / α * b + 4 * c.n2 / (1 - α) * (D + c.n3 * b)) + p ^ 2 / w2 * (0.16 * 1.571 * (ρ + 0.236) ^ 2 * (D + c.cs * b)) + 1 / w3 * (c.cH ^ 2 * p ^ 2 * b) := by
        refine add_le_add (add_le_add t1 (le_trans (le_of_eq (by ring)) t2)) t3
    _ = p ^ 2 * (((c.n1 ^ 2 / α + 4 * c.n2 * c.n3 / (1 - α)) / w1 + 0.16 * 1.571 * (ρ + 0.236) ^ 2 * c.cs / w2 + c.cH ^ 2 / w3) * b)
        + p ^ 2 * ((4 * c.n2 / (1 - α) / w1 + 0.16 * 1.571 * (ρ + 0.236) ^ 2 / w2) * D) := by ring
    _ ≤ _ := by linarith

theorem residualO (T : Star rowO) (M : Compare rowO) (S : Sparse rowO) : Residual rowO :=
  residual_of (ρ := 0.145) (w1 := 0.923) (w2 := 0.0201) (w3 := 0.0569) (α := 0.493) T M S (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO])
    (by norm_num) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rowO]) (by norm_num [rowO])

theorem residualB (T : Star rowB) (M : Compare rowB) (S : Sparse rowB) : Residual rowB :=
  residual_of (ρ := 0.274) (w1 := 0.916) (w2 := 0.0275) (w3 := 0.0565) (α := 0.493) T M S (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB])
    (by norm_num) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rowB]) (by norm_num [rowB])

end
end Halfspace.Erasure.Wide

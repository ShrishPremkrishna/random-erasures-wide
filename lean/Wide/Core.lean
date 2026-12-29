import Wide.Dual

/-! # The assembly: `E|W| < Γ` from the steps, for constants that satisfy `Numbers` (Sections 2 and 3) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ} {c : Consts} {g : Finset (Fin n) → Cube n → ℝ}

/-- The constants of the first two rounds: `v i ^ 2 ≤ sA`, then `≤ sB`. -/
structure Rounds where
  /-- `x + y ≥ S` -/
  S : ℝ
  /-- `y² ≥ q0` -/
  q0 : ℝ
  sA : ℝ
  CA : ℝ
  sB : ℝ
  CB : ℝ
  yA : ℝ
  yB : ℝ

/-- What the numbers must satisfy. `k1` is an upper bound for `κ`. -/
structure Numbers (c : Consts) (r : Rounds) (k1 : ℝ) (l : List Stage) (z : Stage) : Prop where
  k1_ge : k0 ≤ k1
  p0_pos : 0 < c.p0
  p0_le : c.p0 ≤ 1 / 2
  cs_nn : 0 ≤ c.cs
  c12_nn : 0 ≤ c.c12
  ε_nn : 0 ≤ c.ε
  /-- the level one is large -/
  first : ∀ p, 0 < p → p ≤ c.p0 → r.q0 * (1 - ee c p ^ 2) + ee c p ^ 2 < (2 / π * (1 + p / 6)) ^ 2
  sum : ∀ p, 0 < p → p ≤ c.p0 → (1 - ee c p) * (r.S / 2) ^ 2 < 2 / π * (1 + p / 6) - ee c p
  q0_pos : 0 < r.q0
  hA : c.p0 ≤ r.sA * r.q0
  CA_nn : 0 ≤ r.CA
  yA : r.yA ≤ r.S - k1 - r.CA * r.sA
  yA_pos : 0 < r.yA
  hB : c.p0 ≤ r.sB * r.yA ^ 2
  CB_nn : 0 ≤ r.CB
  yB : r.yB ≤ r.S - k1 - r.CB * r.sB
  yB_pos : 0 < r.yB
  hmb : 1 ≤ c.mb * r.yB ^ 2
  /-- the largest `c` -/
  cm : k1 ≤ c.cm * √(1 - c.p0)
  /-- every `b` is in one of the ranges -/
  cover : ∀ b, 0 ≤ b → b ≤ c.mb → (∃ s ∈ l, s.In b) ∨ z.In b
  /-- the lower bounds for `y` -/
  y_pos : ∀ s ∈ z :: l, 0 < s.y1 ∧ 0 ≤ s.J2 ∧ 0 ≤ s.J3 ∧ 0 ≤ s.z2 ∧ 0 ≤ s.e2
  y_le : ∀ s ∈ z :: l, s.y1 + k1 + r.CB * (c.p0 * s.b1) ≤ r.S
  /-- the ranges before the last one are empty: the coefficient of `D`, and that of `b` against the constant -/
  stageD : ∀ s ∈ l, c.p0 * s.J2 * s.z2 ≤ c.lD * s.y1
  stageB : ∀ s ∈ l, 0 < s.b0 ∧ c.p0 ^ 2 * s.J3 * (1 - s.y1 ^ 2) < (s.lb * s.y1 - c.p0 * s.J2 * s.z2 * s.e2) * s.b0
  /-- the last range -/
  bn : z.b1 ≤ c.bn
  yn : k1 - z.y1 ≤ c.yn
  r1_nn : 0 ≤ c.r1
  r2_nn : 0 ≤ c.r2
  lastD : c.p0 * (z.J2 + c.ε) * z.z2 + c.p0 ^ 2 * (z.J3 + c.ε) * c.r2 ≤ c.lD * z.y1
  lastB : c.p0 * (z.J2 + c.ε) * z.z2 * z.e2 + c.p0 ^ 2 * (z.J3 + c.ε) * c.r1 < (z.lb - c.c12) * z.y1

theorem EQ_zq' (hp : 0 < p) (hg : Pred c g) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {y : ℝ} (hq : ∀ i, qc p g {i} = y * v i) :
    (EQ p fun I x => g I x * zq p v I x) = y := by
  rw [EQ_zq hp hg.dep]; simp only [hq]
  rw [show ∑ i, v i * (y * v i) = y * ∑ i, v i ^ 2 by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, hv, mul_one]

theorem B4_le {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {s : ℝ} (h : ∀ i, v i ^ 2 ≤ s) : B4 v ≤ s := by
  calc B4 v = ∑ i, v i ^ 2 * v i ^ 2 := sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, s * v i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    _ = s := by rw [← mul_sum, hv, mul_one]

theorem sL_neg (L u : ℝ) : sL L (-u) = -sL L u := by
  simp only [sL, mul_neg, sin_neg, neg_div, intervalIntegral.integral_neg]

theorem hn_neg (p u : ℝ) : hn p (-u) = -hn p u := by
  have h := intervalIntegral.integral_comp_neg (fun s : ℝ => exp (-(p / (1 - p) * s ^ 2 / 2))) (a := 0) (b := u)
  simp only [neg_zero, even_two.neg_pow] at h
  rw [hn, hn, h, intervalIntegral.integral_symm]

theorem lin_opp' (v : Fin n → ℝ) (x : Cube n) : lin v (opp x) = -lin v x := lin_opp v x

/-- `E W s_L(U)` in terms of the predictor. -/
theorem Ex_W_sL (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (L : ℝ) :
    (Ex fun x => Wm p g x * sL L (lin v x)) = (EQ p fun I x => g I x * sL L (lin v x)) / √p := by
  have h0 : (Ex fun x => sL L (lin v x)) = 0 := by
    have := Ex_equiv oppE fun x => sL L (lin v x)
    rw [Ex_congr (G := fun x => -sL L (lin v x)) fun x => by rw [← sL_neg, ← lin_opp']; rfl, Ex_neg] at this; linarith
  have e : ∀ x, Wm p g x * sL L (lin v x) = ((EI p fun I => g I x * sL L (lin v x)) - EQ p g * sL L (lin v x)) / √p := fun x => by rw [Wm, EI_mul_right]; ring
  rw [Ex_congr e, Ex_div, Ex_sub, Ex_mul_left, h0, mul_zero, sub_zero, EQ, EI_Ex_swap]

theorem coeff_lin (v : Fin n → ℝ) (S : Finset (Fin n)) : coeff (fun x => lin v x) S = ∑ i, if S = {i} then v i else 0 := by
  have h : ∀ x, lin v x * walsh S x = ∑ i, v i * (walsh S x * walsh {i} x) := fun x => by
    rw [lin, sum_mul]; exact sum_congr rfl fun i _ => by rw [walsh_single]; ring
  rw [coeff, Ex_congr h, Ex_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Ex_mul_left]; have := coeff_walsh S {i}; rw [coeff] at this; rw [this]; split_ifs <;> simp

/-- The level 2 of `W - F(U)` with an odd `F`. -/
theorem sq2_sub (hp : 0 < p) {F : Cube n → ℝ} (hF : ∀ x, F (opp x) = -F x) :
    sq2 (fun x => Wm p g x - F x) = p * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2), qc p g S ^ 2 := by
  rw [sq2, mul_sum]; refine sum_congr rfl fun S hS => ?_
  have h2 := (mem_filter.1 hS).2
  have hne : S ≠ ∅ := fun h => by rw [h] at h2; simp at h2
  rw [coeff_sub, coeff_Wm hp, ite_eq_right hne, coeff_odd hF (by rw [h2]; exact even_two), h2, sub_zero, mul_pow]
  norm_num; rw [sq_sqrt hp.le]; exact Or.inl rfl

/-- The other levels of `W - y U`. -/
theorem sqp_sub_lin (hp : 0 < p) (hp1 : p ≤ 1 / 2) (hg : Pred c g) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {y : ℝ} (hq : ∀ i, qc p g {i} = y * v i) :
    sqp (fun x => Wm p g x - y * lin v x) ≤ p ^ 2 * (1 - y ^ 2) := by
  have hF : ∀ x, y * lin v (opp x) = -(y * lin v x) := fun x => by rw [lin_opp']; ring
  have cl : ∀ S, coeff (fun x => y * lin v x) S = ∑ i, if S = {i} then y * v i else 0 := fun S => by
    have h : ∀ x, y * lin v x * walsh S x = y * (lin v x * walsh S x) := fun x => by ring
    have := coeff_lin v S; rw [coeff] at this
    rw [coeff, Ex_congr h, Ex_mul_left, this, mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have hd := sqrt_pos.2 hp
  have h1 : sqp (fun x => Wm p g x - y * lin v x) ≤ p ^ 2 * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), qc p g S ^ 2 := by
    rw [sqp, mul_sum, ← sum_filter_add_sum_filter_not _ (fun S : Finset (Fin n) => 2 ≤ S.card), filter_filter, filter_filter]
    have z0 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 2 ∧ ¬2 ≤ S.card), (25 / 16 : ℝ) ^ (S.card - 3) * coeff (fun x => Wm p g x - y * lin v x) S ^ 2 = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have h2 := (mem_filter.1 hS).2.2
      rw [coeff_sub, coeff_Wm hp]
      rcases Nat.lt_or_ge S.card 1 with h | h
      · have : S = ∅ := card_eq_zero.1 (by omega)
        subst this; rw [coeff_odd hF (by simp)]; simp
      · obtain ⟨i, rfl⟩ := card_eq_one.1 (show S.card = 1 by omega)
        rw [cl]; simp [hq]
    rw [z0, add_zero]
    set F := fun S : Finset (Fin n) => if S.card = 2 then 0 else (25 / 16 : ℝ) ^ (S.card - 3) * coeff (fun x => Wm p g x - y * lin v x) S ^ 2 with hFd
    have s1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 2 ∧ 2 ≤ S.card), (25 / 16 : ℝ) ^ (S.card - 3) * coeff (fun x => Wm p g x - y * lin v x) S ^ 2
        = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 2 ∧ 2 ≤ S.card), F S := sum_congr rfl fun S hS => by
      rw [hFd]; simp only; rw [ite_eq_right (mem_filter.1 hS).2.1]
    rw [s1]
    refine (sum_le_sum_of_subset_of_nonneg (t := univ.filter fun S : Finset (Fin n) => 2 ≤ S.card) (fun S hS => ?_) fun S _ _ => ?_).trans ?_
    · have := (mem_filter.1 hS).2; exact mem_filter.2 ⟨mem_univ _, this.2⟩
    · rw [hFd]; simp only; split_ifs <;> positivity
    refine sum_le_sum fun S hS => ?_
    have h2 := (mem_filter.1 hS).2
    rw [hFd]; simp only
    split_ifs with h
    · positivity
    have h3 : 3 ≤ S.card := by omega
    have hne : S ≠ ∅ := fun h => by rw [h] at h2; simp at h2
    have hl : ∑ i, (if S = {i} then y * v i else 0) = 0 := sum_eq_zero fun i _ => by
      rw [ite_eq_right]; intro h; rw [h] at h3; simp at h3
    rw [coeff_sub, coeff_Wm hp, cl, hl, ite_eq_right hne, sub_zero, mul_pow, ← pow_mul, mul_comm (S.card - 1), pow_mul, sq_sqrt hp.le,
      show S.card - 1 = S.card - 3 + 2 by omega, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
    have : (25 / 16 * p) ^ (S.card - 3) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h4 : 0 ≤ p ^ 2 * qc p g S ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right this h4
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg p))
  have h7 := sum_qc_sq hp (by linarith) hg.le hg.dep
  rw [sum_sets] at h7
  have : ∑ i, qc p g {i} ^ 2 = y ^ 2 := by simp only [hq, mul_pow]; rw [← mul_sum, hv, mul_one]
  linarith [sq_nonneg (qc p g ∅)]

end
end Halfspace.Erasure.Wide

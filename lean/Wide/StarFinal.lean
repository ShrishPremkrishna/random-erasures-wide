import Wide.Interfaces
import Wide.StarSum
import Wide.StarSmall
import Wide.StarMean

/-! # The sparse coefficient test `Star` and the level two, `LevelTwo`, from `Char` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem dir_b (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v / p := by
  have h1 := B4_pos hv
  refine div_pos ?_ hp
  rcases (B4_nonneg v).eq_or_lt with h | h
  · rw [← h, mul_zero] at h1; linarith
  · exact h

/-- The majorant mean is above the absolute mean. -/
theorem MA_ge (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) {T : ℝ} (hT : 0 < T) : (EQ p fun I x => |zq p v I x|) ≤ MA km p v T := by
  have h := lemma1A (α := 0) kmult le_rfl one_pos hp hp1 v (fun _ => 0) hT (g := fun _ => 0) continuous_const (fun t _ => by simp [JA]) 0
  simpa using h

/-- What the two estimates have in common: the deficit in the majorant mean. -/
theorem deficit {c : Consts} (hc : Char c) (ha : 0 ≤ c.a4) (ha6 : 0 ≤ c.a6) (h46 : 3 * c.a6 ≤ c.a4) (hs : c.cs ≤ 0.7978 * (c.a4 - 3 * c.a6)) {b1 e : ℝ} (he : 0.79789 / 24 * (1 + 3 * b1 * c.a4) ≤ e)
    (hp : 0 < p) (hp1 : p ≤ c.p0) (hd : Dir c p v) (hb : B4 v / p ≤ b1) (g : Finset (Fin n) → Cube n → ℝ) :
    MA km p v (TS (B4 v / p)) - (EQ p fun I x => |zq p v I x|) + capQ p g v ≤ Dw c p g v + e * (B4 v / p) := by
  have b0 := dir_b hp hd.unit
  have h := MA_le b0 ha ha6 fun t _ => ⟨(hc n v p t hp hp1 hd).1, (hc n v p t hp hp1 hd).2.2⟩
  obtain ⟨k1, k2⟩ := k0_bounds
  set b := B4 v / p
  have kp : 0 ≤ k0 := by linarith
  rw [Dw, del]
  have h1 : c.cs ≤ k0 * (c.a4 - 3 * c.a6) := hs.trans (mul_le_mul_of_nonneg_right k1 (by linarith))
  have h2 : k0 / 24 * (1 + 3 * b * c.a4) ≤ e := le_trans (by gcongr) he
  have e1 := mul_le_mul_of_nonneg_right h1 b0.le
  have e2 := mul_le_mul_of_nonneg_right h2 b0.le
  linarith

theorem inv_pi_le : 1 / π ≤ 0.31832 := by rw [div_le_iff₀ pi_pos]; have := pi_gt_d4; norm_num at *; linarith

theorem star_of {c : Consts} (hc : Char c) (h1 : c.p0 ≤ 1 / 20) (h2 : c.bn ≤ 0.18) (h3 : 0.678 ≤ c.n1) (h4 : 3.42 ≤ c.n2) (ha : 0 ≤ c.a4) (ha6 : 0 ≤ c.a6) (h46 : 3 * c.a6 ≤ c.a4)
    (hs : c.cs ≤ 0.7978 * (c.a4 - 3 * c.a6)) (he : 0.79789 / 24 * (1 + 3 * c.bn * c.a4) ≤ c.n3) : Star c := by
  intro n g v p hp hp1 hg hd hbn
  have hp2 : p ≤ 1 / 20 := hp1.trans h1
  have b0 := dir_b hp hd.unit
  have hT := TS_pos b0
  have hE := deficit hc ha ha6 h46 hs he hp hp1 hd hbn g
  have hE0 : 0 ≤ Dw c p g v + c.n3 * (B4 v / p) := by linarith [MA_ge hp (by linarith) v hT, capQ_nonneg hp.le (by linarith) hg.le v]
  set E0 := Dw c p g v + c.n3 * (B4 v / p)
  have hN : ∀ t, exp (-t ^ 2 / 2) ≤ phi p v t := fun t => by linarith [(hc n v p t hp hp1 hd).1]
  unfold sqt
  refine starT_le _ (by have : 0 ≤ c.n1 := by linarith
                        positivity) fun f hf => ?_
  have hC : ∑ S, (5 / (4 * 0.98)) ^ S.card * f S ^ 2 ≤ (2.0752 : ℝ) := by
    refine (sum_le_sum fun S _ => ?_ : _ ≤ ∑ S, 2.0752 * ((25 / 2 : ℝ) ^ (S.card - 3) * f S ^ 2)).trans (by rw [← mul_sum]; linarith [hf.le])
    by_cases hS : S.card < 3
    · rw [hf.low S hS]; simp
    · push Not at hS
      have e : (5 / (4 * 0.98) : ℝ) ^ S.card = (5 / (4 * 0.98)) ^ 3 * (5 / (4 * 0.98)) ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
      have e3 : (5 / (4 * 0.98) : ℝ) ^ (S.card - 3) ≤ (25 / 2) ^ (S.card - 3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [e, ← mul_assoc]; gcongr; norm_num
  have hcd := continuous_damp (p := p) v
  have hJ := (J_int hp hp2 hd.unit hd.pos b0 (C := 2.0752) (by norm_num)).trans (show _ ≤ (3.17 : ℝ) by
    have i1 := II_le b0 (by linarith)
    have i0 := II_nonneg (B4 v / p)
    calc _ = 1 / π * (2.0752 * II (B4 v / p)) := by ring
      _ ≤ 0.31832 * (2.0752 * 4.79) := by gcongr; exact inv_pi_le
      _ ≤ _ := by norm_num)
  have k1 := lemma2A kmult (α := 1 / 5) (by norm_num) (by norm_num) hp (by linarith) v f hT (G := fun t => 2.0752 * exp (-(damp p v t / 5))) (by fun_prop)
    (fun t _ => JA_le hp hp2 (q := 0.98) (by norm_num) (by norm_num; linarith) hC t) hJ hf.sq hg.le hg.dep hE0 (by norm_num) hE
  have k2 := LA_bound hp hp2 hd.unit hd.pos b0 (hbn.trans h2) hN hf
  have k3 : √((3.17 + 1 / 4) * E0) ≤ √(c.n2 * E0) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) hE0)
  have k4 := mul_le_mul_of_nonneg_right h3 (sqrt_nonneg (B4 v / p))
  have e : ∑ S, f S * (qc p g S - Hc v S) = ∑ S, f S * qc p g S - ∑ S, f S * Hc v S := by rw [← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
  rw [e]; linarith

theorem levelTwo_of {c : Consts} {s : Stage} (hc : Char c) (h1 : c.p0 ≤ 1 / 50) {h : ℝ} (hI : ∀ b, 0 < b → s.In b → II b ≤ h) (h4 : 2.0218 * h + 1 ≤ s.z2) (ha : 0 ≤ c.a4) (ha6 : 0 ≤ c.a6) (h46 : 3 * c.a6 ≤ c.a4)
    (hs : c.cs ≤ 0.7978 * (c.a4 - 3 * c.a6)) (he : 0.79789 / 24 * (1 + 3 * s.b1 * c.a4) ≤ s.e2) : LevelTwo c s := by
  intro n g v p hp hp1 hg hd hb
  have hp2 : p ≤ 1 / 50 := hp1.trans h1
  have b0 := dir_b hp hd.unit
  have hT := TS_pos b0
  have hE := deficit hc ha ha6 h46 hs he hp hp1 hd hb.2 g
  have hE0 : 0 ≤ Dw c p g v + s.e2 * (B4 v / p) := by linarith [MA_ge hp (by linarith) v hT, capQ_nonneg hp.le (by linarith) hg.le v]
  set E0 := Dw c p g v + s.e2 * (B4 v / p)
  have i1 := hI _ b0 hb
  have h0 : 0 ≤ h := (II_nonneg _).trans i1
  set Q := ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2), qc p g S ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun S _ => sq_nonneg _
  have hz : 0 ≤ s.z2 := by linarith
  rcases hQ0.eq_or_lt with q0 | q0
  · rw [← q0]; positivity
  have q1 := sqrt_pos.2 q0
  have q2 := sq_sqrt q0.le
  set f : Finset (Fin n) → ℝ := fun S => if S.card = 2 then qc p g S / √Q else 0 with hf
  have f1 : ∑ S, f S ^ 2 = 1 := by
    have : ∀ S : Finset (Fin n), f S ^ 2 = if S.card = 2 then qc p g S ^ 2 / Q else 0 := fun S => by simp only [hf]; split_ifs <;> simp [div_pow, q2]
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_self q0.ne']
  have f2 : ∑ S, f S * qc p g S = √Q := by
    have : ∀ S : Finset (Fin n), f S * qc p g S = if S.card = 2 then qc p g S ^ 2 / √Q else 0 := fun S => by simp only [hf]; split_ifs <;> ring
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_sqrt]
  have f3 : LA km p v (TS (B4 v / p)) f = 0 := by
    have : ∀ t, Sn p v f t = 0 := fun t => by
      rw [Sn_eq hp]; refine sum_eq_zero fun S _ => ?_
      by_cases hS : S.card = 2
      · rw [hS, Complex.I_sq]; simp
      · simp [hf, hS]
    rw [LA]; simp [this]
  have hC : ∑ S, (5 / (4 * 0.992)) ^ S.card * f S ^ 2 ≤ (1.5879 : ℝ) := by
    refine (sum_le_sum fun S _ => ?_ : _ ≤ ∑ S, 1.5879 * f S ^ 2).trans (by rw [← mul_sum, f1, mul_one])
    by_cases hS : S.card = 2
    · rw [hS]; gcongr; norm_num
    · simp [hf, hS]
  have hcd := continuous_damp (p := p) v
  have hJ := (J_int hp (by linarith) hd.unit hd.pos b0 (C := 1.5879) (by norm_num)).trans (show _ ≤ 0.50545 * h by
    calc _ = 1 / π * (1.5879 * II (B4 v / p)) := by ring
      _ ≤ 0.31831 * (1.5879 * h) := by
        have := II_nonneg (B4 v / p)
        gcongr
        rw [div_le_iff₀ pi_pos]; have := pi_gt_d6; norm_num at *; linarith
      _ ≤ _ := by norm_num; linarith)
  have k1 := lemma2A kmult (α := 1 / 5) (by norm_num) (by norm_num) hp (by linarith) v f hT (G := fun t => 1.5879 * exp (-(damp p v t / 5))) (by fun_prop)
    (fun t _ => JA_le hp (by linarith) (q := 0.992) (by norm_num) (by norm_num; linarith) hC t) hJ f1.le hg.le hg.dep hE0 (by positivity) hE
  rw [f2, f3, sub_zero] at k1
  have k2 := pow_le_pow_left₀ q1.le k1 2
  rw [q2, mul_pow, sq_sqrt (by positivity)] at k2
  refine k2.trans ?_
  have := mul_le_mul_of_nonneg_right h4 hE0
  norm_num at this ⊢; linarith

/-- Proposition 7.1 for both cases. -/
theorem starO (h : Char rowO) : Star rowO := star_of h (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO])
theorem starB (h : Char rowB) : Star rowB := star_of h (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB])

/-- (3.3) for the five ranges. -/
theorem twoB0 (h : Char rowB) : LevelTwo rowB B0 :=
  levelTwo_of h (by norm_num [rowB]) (h := 3.75) (fun b _ hb => II_big (by have := hb.1; norm_num [B0] at this; linarith) hb.2) (by norm_num [B0]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB, B0])
theorem twoB1 (h : Char rowB) : LevelTwo rowB B1 :=
  levelTwo_of h (by norm_num [rowB]) (h := 3.75) (fun b _ hb => II_big hb.1 (by have := hb.2; norm_num [B1] at this; linarith)) (by norm_num [B1]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB, B1])
theorem twoB2 (h : Char rowB) : LevelTwo rowB B2 :=
  levelTwo_of h (by norm_num [rowB]) (h := 4.79) (fun b h0 hb => II_le h0 hb.2) (by norm_num [B2]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB, B2])
theorem twoB3 (h : Char rowB) : LevelTwo rowB B3 :=
  levelTwo_of h (by norm_num [rowB]) (h := 4.79) (fun b h0 hb => II_le h0 (by have := hb.2; norm_num [B3] at this; linarith)) (by norm_num [B3]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB, B3])
theorem twoB4 (h : Char rowB) : LevelTwo rowB B4' :=
  levelTwo_of h (by norm_num [rowB]) (h := 4.79) (fun b h0 hb => II_le h0 (by have := hb.2; norm_num [B4'] at this; linarith)) (by norm_num [B4']) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB, B4'])

end
end Halfspace.Erasure.Wide

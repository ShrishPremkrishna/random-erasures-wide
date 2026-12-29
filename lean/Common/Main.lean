import Common.Assembly
import Common.Cond

/-! # The assembly from the steps -/
namespace Halfspace.Erasure.OP
open Real Finset Noise ErasureStatement
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem G_ge3 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * (2 / π * (1 + t ^ 2 / 6)) ≤ G t := by
  refine le_trans (le_of_eq ?_) (ser_le 1 h0 h1)
  simp only [ser, sum_range_succ, sum_range_zero]
  norm_num [aj_one, aj_three]; ring

/-- What a counterexample implies for the level one, before any estimate: `e = d ^ (h - 1)`, where the levels from 2 to `h - 1` carry nothing. -/
theorem level_one (hp : 0 < p) (hp1 : p ≤ 1 / 100) {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) (h0 : coeff f ∅ = 0) (hc : G √p ≤ EQ p fun I x => f x * g I x) :
    (2 / π * (1 + p / 6)) ^ 2 ≤ ∑ i, qc p g {i} ^ 2 + p * (1 - ∑ i, qc p g {i} ^ 2) ∧
    ∀ e : ℝ, 0 ≤ e → (∀ A : Finset (Fin n), 2 ≤ A.card → √p ^ (A.card - 1) ≤ e ∨ coeff f A = 0) →
      2 / π * (1 + p / 6) ≤ ∑ i, coeff f {i} * qc p g {i} + e * (1 - (∑ i, coeff f {i} ^ 2 + ∑ i, qc p g {i} ^ 2) / 2) := by
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hd1 : √p ≤ 1 := by rw [sqrt_le_one]; linarith
  have h1 := (G_ge3 hd.le hd1).trans hc
  rw [EQ, corr_eq hp, hd2] at h1
  set u : Finset (Fin n) → ℝ := fun A => if A = ∅ then 0 else √p ^ (A.card - 1) * qc p g A with hu
  have h2 : ∑ A, √p ^ A.card * (coeff f A * qc p g A) = √p * ∑ A, coeff f A * u A := by
    rw [mul_sum]; refine sum_congr rfl fun A _ => ?_
    rw [hu]; simp only
    split_ifs with h
    · rw [h, h0]; ring
    · have : √p ^ A.card = √p * √p ^ (A.card - 1) := by
        rw [← pow_succ']; congr 1; have := card_pos.2 (ne_empty_iff_nonempty.1 h); omega
      rw [this]; ring
  rw [h2] at h1
  have h3 : 2 / π * (1 + p / 6) ≤ ∑ A, coeff f A * u A := le_of_mul_le_mul_left h1 hd
  have h5 := energy_le_one hf
  have h7 := sum_qc_sq hp (by linarith) hg dep
  have e0 : u ∅ = 0 := by simp [hu]
  have e1 : ∀ i, u {i} = qc p g {i} := fun i => by simp [hu]
  have uA : ∀ A : Finset (Fin n), 2 ≤ A.card → u A = √p ^ (A.card - 1) * qc p g A := fun A hA => by
    have hne : A ≠ ∅ := fun h => by rw [h] at hA; simp at hA
    rw [hu]; simp only [hne, ite_false]
  have s1 := sum_sets fun A => coeff f A ^ 2
  have s2 := sum_sets fun A => qc p g A ^ 2
  constructor
  · have h4 := sum_mul_sq_le_sq_mul_sq univ (coeff f) u
    have hu2 : ∑ A, u A ^ 2 ≤ ∑ i, qc p g {i} ^ 2 + p * (1 - ∑ i, qc p g {i} ^ 2) := by
      rw [sum_sets, e0]; simp only [e1]
      have h6 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), u A ^ 2 ≤ p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun A hA => ?_
        have hA := (mem_filter.1 hA).2
        rw [uA A hA, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, hd2]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc p ^ (A.card - 1) ≤ p ^ 1 := pow_le_pow_of_le_one hp.le (by linarith) (by omega)
          _ = p := pow_one p
      have h8 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2 ≤ 1 - ∑ i, qc p g {i} ^ 2 := by
        linarith [sq_nonneg (qc p g ∅)]
      have := mul_le_mul_of_nonneg_left h8 hp.le
      linarith
    have h8 : (2 / π * (1 + p / 6)) ^ 2 ≤ (∑ A, coeff f A * u A) ^ 2 := by gcongr
    have h9 : 0 ≤ ∑ A, u A ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h10 : (∑ A, coeff f A ^ 2) * ∑ A, u A ^ 2 ≤ 1 * ∑ A, u A ^ 2 := by gcongr
    linarith
  · intro e he hA
    refine h3.trans ?_
    rw [sum_sets, e0, mul_zero, zero_add]; simp only [e1]
    have h6 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), coeff f A * u A ≤
        ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), e / 2 * (coeff f A ^ 2 + qc p g A ^ 2) := by
      refine sum_le_sum fun A hA' => ?_
      have hA' := (mem_filter.1 hA').2
      rw [uA A hA']
      rcases hA A hA' with h | h
      · have k0 : 0 ≤ √p ^ (A.card - 1) := by positivity
        have k1 : coeff f A * qc p g A ≤ (coeff f A ^ 2 + qc p g A ^ 2) / 2 := by nlinarith [sq_nonneg (coeff f A - qc p g A)]
        have k2 : 0 ≤ (coeff f A ^ 2 + qc p g A ^ 2) / 2 := by positivity
        calc _ = √p ^ (A.card - 1) * (coeff f A * qc p g A) := by ring
          _ ≤ √p ^ (A.card - 1) * ((coeff f A ^ 2 + qc p g A ^ 2) / 2) := by gcongr
          _ ≤ e * ((coeff f A ^ 2 + qc p g A ^ 2) / 2) := by gcongr
          _ = _ := by ring
      · rw [h]; have : 0 ≤ e / 2 * (0 ^ 2 + qc p g A ^ 2) := by positivity
        linarith
    rw [← mul_sum, sum_add_distrib] at h6
    have h8 : e / 2 * (∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), coeff f A ^ 2 + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2)
        ≤ e / 2 * (2 - (∑ i, coeff f {i} ^ 2 + ∑ i, qc p g {i} ^ 2)) := by
      gcongr; linarith [sq_nonneg (qc p g ∅), sq_nonneg (coeff f ∅)]
    linarith

/-- The two deficits from the size of `x y`. -/
theorem deficits {k p u U δ X y : ℝ} (hk1 : 0.79 ≤ k) (hk2 : k ≤ 0.8) (hu : 0 ≤ u) (hU : u ≤ U) (hδ : 0 ≤ δ) (h : p + 0.8 * U ≤ 0.79 * δ)
    (hX0 : 0 ≤ X) (hy0 : 0 ≤ y) (hX : X ≤ k + u) (hy : y ≤ k) (hXy : k ^ 2 - p ≤ X * y) : k + u - X ≤ δ ∧ k - y ≤ δ := by
  have hk : 0 < k := by linarith
  have h1 : X * y ≤ X * k := mul_le_mul_of_nonneg_left hy hX0
  have h2 : X * y ≤ (k + u) * y := mul_le_mul_of_nonneg_right hX hy0
  have h3 : k * u ≤ 0.8 * u := mul_le_mul_of_nonneg_right hk2 hu
  have h4 : u * y ≤ u * k := mul_le_mul_of_nonneg_left hy hu
  have h5 : 0.79 * δ ≤ k * δ := mul_le_mul_of_nonneg_right hk1 hδ
  constructor <;> refine le_of_mul_le_mul_left ?_ hk
  · have : k * (k + u - X) = k ^ 2 + k * u - X * k := by ring
    linarith
  · have : k * (k - y) = k ^ 2 + u * y - (k + u) * y := by ring
    linarith

/-- The bound for the half sum of `x` and `y`. -/
theorem half_sum {K e X y t : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (h : K ≤ X * y + e * (1 - (X ^ 2 + y ^ 2) / 2)) (h0 : 0 ≤ X + y) (ht : (X + y) / 2 ≤ t) :
    K - e ≤ (1 - e) * t ^ 2 := by
  have h2 : ((X + y) / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - e)
  have h4 : X * y - e * ((X ^ 2 + y ^ 2) / 2) = (1 - e) * ((X + y) / 2) ^ 2 - (1 + e) / 4 * (X - y) ^ 2 := by ring
  have h5 : 0 ≤ (1 + e) / 4 * (X - y) ^ 2 := by positivity
  linarith

/-- The size of the linear part. -/
theorem Q_large {K p Q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 100) (hK : 0.6366 < K) (h : (K * (1 + p / 6)) ^ 2 ≤ Q + p * (1 - Q)) : 0.4 ≤ Q := by
  have h1 : (0.6366 * (1 + p / 6)) ^ 2 ≤ (K * (1 + p / 6)) ^ 2 := by gcongr
  have h2 : (0.6366 * (1 + p / 6)) ^ 2 = 0.6366 ^ 2 * (1 + p / 3 + p ^ 2 / 36) := by ring
  have h3 : 0 ≤ p ^ 2 := sq_nonneg p
  by_contra hc; push Not at hc
  have h4 : Q * (1 - p) ≤ 0.4 * (1 - p) := mul_le_mul_of_nonneg_right hc.le (by linarith)
  linarith

/-- The odd case for a monotone function. -/
theorem odd_mono {c : Consts} {e δ : ℝ} (N : Numbers c e δ) (S : Steps c) (hp : 0 < p) (hp0 : p ≤ c.p0) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hm : Monotone f) (ho : ∀ x, f (opp x) = -f x) : Phi p f < G √p := by
  by_contra hcon; push Not at hcon
  rw [Phi_EQ] at hcon
  have hp1 : p ≤ 1 / 100 := hp0.trans N.p0_le
  have hd := sqrt_pos.2 hp
  have hP := best_pred hm
  set g := best f
  have f0 : coeff f ∅ = 0 := coeff_odd ho (by simp)
  obtain ⟨L1, L2⟩ := level_one hp hp1 hf hP.le hP.dep f0 hcon
  have L2 := L2 p hp.le fun A hA => by
    rcases Nat.lt_or_ge A.card 3 with h | h
    · right; exact coeff_odd ho (by rw [show A.card = 2 by omega]; exact even_two)
    · left
      calc √p ^ (A.card - 1) ≤ √p ^ 2 := pow_le_pow_of_le_one hd.le (by rw [sqrt_le_one]; linarith) (by omega)
        _ = p := sq_sqrt hp.le
  have hK := K_gt
  have hK' := K_lt
  set Q := ∑ i, qc p g {i} ^ 2
  have hQ : 0.4 ≤ Q := Q_large hp hp1 hK L1
  have hQ0 : 0 < Q := by linarith
  have hs := sqrt_pos.2 hQ0
  have hs2 := sq_sqrt hQ0.le
  have hk := k0_pos
  have hk1 := k0_gt
  have hk2 := k0_lt
  have hK2 : k0 ^ 2 = 2 / π := k0_sq
  set y := √Q
  set v : Fin n → ℝ := fun i => qc p g {i} / y with hv
  have hqn : ∀ i, 0 ≤ qc p g {i} := fun i =>
    div_nonneg (EI_nonneg hp.le (by linarith) fun I => coeff_mono (hP.mono I) i) (by positivity)
  have hdir : Dir p v := ⟨by simp only [hv, div_pow, ← sum_div, hs2]; exact div_self hQ0.ne', fun i => div_nonneg (hqn i) hs.le, fun i => by
    simp only [hv, div_pow, hs2]
    rw [div_le_iff₀ hQ0]
    have := qc_single_le hp (by linarith) hP.le hP.dep i
    have h2 : 5 / 2 * p * 0.4 ≤ 5 / 2 * p * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    linarith⟩
  have hq : ∀ i, qc p g {i} = y * v i := fun i => by simp only [hv]; field_simp
  have dir0 : Dir c.p0 v := ⟨hdir.unit, hdir.pos, fun i => (hdir.small i).trans (by linarith)⟩
  set X := Ex fun x => f x * lin v x with hX
  have hXs : ∑ i, coeff f {i} * qc p g {i} = X * y := by
    rw [hX, Ex_lin, sum_mul]; exact sum_congr rfl fun i _ => by rw [hq]; ring
  have hX2 : X ^ 2 ≤ ∑ i, coeff f {i} ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ v fun i => coeff f {i}
    rw [hdir.unit, one_mul] at this
    rwa [hX, Ex_lin]
  have hy1 : (EQ p fun I x => g I x * zq p v I x) = y := by
    rw [EQ_zq hp hP.dep]; simp only [hq]
    rw [show ∑ i, v i * (y * v i) = y * ∑ i, v i ^ 2 by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, hdir.unit, mul_one]
  have m1 := S.mean n v dir0
  have m2 := S.meanQ n v p hp hp0 hdir
  have a0 := cap_nonneg hf v
  have a1 := cap_le hf v
  have c0 := capQ_nonneg hp.le (by linarith) hP.le v
  have c1 := capQ_le hp.le (by linarith) hP.le v
  rw [hy1] at c1
  rw [hXs] at L2
  have hB := B4_nonneg v
  set b := B4 v / p with hb
  have hBb : B4 v = p * b := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := div_nonneg hB hp.le
  have hb52 : b ≤ 5 / 2 := by
    rw [hb, div_le_iff₀ hp]
    calc B4 v = ∑ i, v i ^ 2 * v i ^ 2 := sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, 5 / 2 * p * v i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdir.small i) (sq_nonneg _)
      _ = 5 / 2 * p := by rw [← mul_sum, hdir.unit, mul_one]
  have bc : 0 ≤ k0 * (c.cs * b) := mul_nonneg hk.le (mul_nonneg N.cs_nn hb0)
  have hXle : X ≤ k0 + c.ca * (p * b) := by rw [← hBb]; linarith
  have hyle : y ≤ k0 * (1 - c.cs * b) := by linarith
  have L3 : 2 / π * (1 + p / 6) ≤ X * y + p * (1 - (X ^ 2 + y ^ 2) / 2) := by
    refine L2.trans ?_
    rw [hs2]; have := mul_le_mul_of_nonneg_left hX2 hp.le; linarith
  have hXy : 2 / π - p ≤ X * y := by
    have h1 : 0 ≤ p * ((X ^ 2 + y ^ 2) / 2) := by positivity
    have h2 : 0 ≤ 2 / π * (p / 6) := by positivity
    linarith
  have hX0 : 0 < X := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hs.le
    linarith
  have hbb : b ≤ c.b0 := by
    refine N.cutoff p b hp hp0 hb0 hb52 ?_
    exact (le_of_eq (by ring)).trans (half_sum hp.le (by linarith) L3 (by linarith) (by linarith))
  have hbc : c.ca * (p * b) ≤ c.ca * c.b0 * c.p0 := by
    have : p * b ≤ c.p0 * c.b0 := mul_le_mul hp0 hbb hb0 N.p0_pos.le
    have := mul_le_mul_of_nonneg_left this N.ca_nn
    linarith
  have hyk : y ≤ k0 := by linarith
  have hcb : 0 ≤ c.ca * (p * b) := mul_nonneg N.ca_nn (by positivity)
  have hdef := N.deficit
  have hδ := N.δ_nn
  obtain ⟨d1, d2⟩ := deficits (k := k0) (p := p) (u := c.ca * (p * b)) (by linarith) (by linarith) hcb hbc hδ (by linarith) hX0.le hs.le hXle hyk (by rw [hK2]; exact hXy)
  have hC : Ctx c p f g v y δ := ⟨hp, hp0, hf, hm, f0, hP, hdir, hq, hbb, by rw [hBb]; exact d1, d2⟩
  obtain ⟨hbp, D0, E0, hmain⟩ := main_bound N S hC
  have T2 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A = 0 :=
    sum_eq_zero fun A hA => by rw [coeff_odd ho (by rw [(mem_filter.1 hA).2]; exact even_two), zero_mul]
  rw [T2, mul_zero, add_zero] at hmain
  have F := N.final p √p b √b √(Df c f v) √(Dg c p g v) hd (sq_sqrt hp.le).symm hp0 (sqrt_pos.2 hbp) (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt hbp.le).symm hbb
  have := mul_neg_of_pos_of_neg hd F
  linarith

/-- The odd theorem from the steps. -/
theorem odd_of {c : Consts} {e δ : ℝ} (N : Numbers c e δ) (S : Steps c) : oddFamily c.p0 := fun n p h0 h1 f hf0 hf g hg dep => by
  have ho : ∀ x, f (opp x) = -f x := hf0
  have hp1 : p ≤ 1 := by linarith [N.p0_le]
  obtain ⟨f', hm, hf', -, ho', hle⟩ := S.sorting n p f h0 hp1 hf
  have h2 := odd_mono N S h0 h1 hf' hm (ho' ho)
  refine lt_of_le_of_lt ?_ h2
  refine le_trans ?_ hle
  refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (by rw [prob_eq]; exact mu_nonneg h0.le hp1 I)
  rw [← mean_condMean f (dep I)]
  exact Ex_mono fun x => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg I x))

end
end Halfspace.Erasure.OP

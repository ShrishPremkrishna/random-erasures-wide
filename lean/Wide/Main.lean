import Wide.Core

/-! # The bound for the dual function from the steps -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ} {c : Consts} {g : Finset (Fin n) → Cube n → ℝ}

/-- What an exception provides. -/
structure Exc (c : Consts) (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (y : ℝ) : Prop where
  hp : 0 < p
  hp0 : p ≤ c.p0
  pred : Pred c g
  dir : Dir c p v
  hq : ∀ i, qc p g {i} = y * v i
  exc : G √p / √p ≤ Ex fun x => |Wm p g x|

theorem Exc.b_pos {v : Fin n → ℝ} {y : ℝ} (h : Exc c p g v y) : 0 < B4 v / p := by
  refine div_pos (lt_of_le_of_ne (B4_nonneg v) fun h0 => ?_) h.hp
  have := B4_pos h.dir.unit; rw [← h0, mul_zero] at this; linarith

theorem Exc.y_eq {v : Fin n → ℝ} {y : ℝ} (h : Exc c p g v y) : (EQ p fun I x => g I x * zq p v I x) = y := EQ_zq' h.hp h.pred h.dir.unit h.hq

theorem Exc.y_le {v : Fin n → ℝ} {y : ℝ} (h : Exc c p g v y) (hp1 : p ≤ 1) : y ≤ EQ p fun I x => |zq p v I x| := by
  have := capQ_le h.hp.le hp1 h.pred.le v
  rw [h.y_eq] at this; linarith [capQ_nonneg h.hp.le hp1 h.pred.le v]

/-- One application of the perturbation lemma: the bounds for the two parts of `P` give a linear inequality. -/
theorem combine {s : Stage} {v : Fin n → ℝ} {y k ε C0 a2 b2 a3 b3 c3 : ℝ} {P : Cube n → ℝ} {R : ℝ → ℝ} (h : Exc c p g v y) (hs : s.In (B4 v / p)) (T : StageSteps c s)
    (hy1 : 0 < s.y1) (hy : s.y1 ≤ y) (hp1 : p ≤ 1) (hk : s.y1 ≤ k) (hk1 : k ≤ c.cm) (hε : 0 ≤ ε) (hJ2 : 0 ≤ s.J2) (hJ3 : 0 ≤ s.J3)
    (hW : ∀ x, Wm p g x = k * lin v x + P x - R (lin v x))
    (hc : (Ex fun x => |Wm p g x|) ≤ (Ex fun x => |k * lin v x + P x|) - (Ex fun x => |R (lin v x)|) + ε * (Ex fun x => P x ^ 2) / k)
    (hR : (Ex fun x => sL (LB v) (lin v x) * R (lin v x) - |R (lin v x)|) ≤ C0)
    (h2 : sq2 P ≤ a2 * Dw c p g v + b2 * (B4 v / p)) (h3 : sqp P ≤ a3 * Dw c p g v + b3 * (B4 v / p) + c3) :
    0 ≤ s.y1 * (C0 - c.lD * Dw c p g v - s.lb * (B4 v / p)) + (s.J2 + ε) * (a2 * Dw c p g v + b2 * (B4 v / p)) + (s.J3 + ε) * (a3 * Dw c p g v + b3 * (B4 v / p) + c3) := by
  have hk0 : 0 < k := hy1.trans_le hk
  have t1 := T.perturb n v p k ε (Wm p g) P R h.hp h.hp0 h.dir hs hk0 hk1 hε hW hc
  have t2 := T.signed n g v p k h.hp h.hp0 h.pred h.dir hs hk0 hk1 (hy.trans (h.y_le hp1))
  rw [Ex_W_sL] at t1
  have q2 : 0 ≤ sq2 P := sum_nonneg fun _ _ => sq_nonneg _
  have q3 : 0 ≤ sqp P := sum_nonneg fun _ _ => by positivity
  have t3 : ((s.J2 + ε) * sq2 P + (s.J3 + ε) * sqp P) / k ≤ ((s.J2 + ε) * sq2 P + (s.J3 + ε) * sqp P) / s.y1 := by gcongr
  have t4 : ((s.J2 + ε) * sq2 P + (s.J3 + ε) * sqp P) / s.y1 ≤ ((s.J2 + ε) * (a2 * Dw c p g v + b2 * (B4 v / p)) + (s.J3 + ε) * (a3 * Dw c p g v + b3 * (B4 v / p) + c3)) / s.y1 := by gcongr
  have t5 : 0 ≤ C0 - c.lD * Dw c p g v - s.lb * (B4 v / p) + ((s.J2 + ε) * (a2 * Dw c p g v + b2 * (B4 v / p)) + (s.J3 + ε) * (a3 * Dw c p g v + b3 * (B4 v / p) + c3)) / s.y1 := by
    linarith [h.exc]
  have t6 := mul_nonneg hy1.le t5
  rw [mul_add, mul_div_cancel₀ _ hy1.ne'] at t6
  linarith

variable {r : Rounds} {k1 : ℝ} {l : List Stage} {z : Stage}

/-- A range before the last one contains no exception. -/
theorem stage_empty (N : Numbers c r k1 l z) {s : Stage} (hs : s ∈ l) (T : StageSteps c s) {v : Fin n → ℝ} {y : ℝ} (h : Exc c p g v y) (hb : s.In (B4 v / p))
    (hy : s.y1 ≤ y) (hyk : y ≤ k0) (hD : 0 ≤ Dw c p g v) : False := by
  have hp := h.hp
  have hp1 : p ≤ 1 / 2 := h.hp0.trans N.p0_le
  obtain ⟨y0, j2, j3, z2, e2⟩ := N.y_pos s (List.mem_cons_of_mem _ hs)
  have kcm : k0 ≤ c.cm := by
    have h1 : √(1 - c.p0) ≤ 1 := by rw [sqrt_le_one]; linarith [N.p0_pos]
    have h2 := N.k1_ge.trans N.cm
    have h3 : 0 < √(1 - c.p0) := sqrt_pos.2 (by linarith [N.p0_le])
    have h4 : 0 < c.cm := by by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg h h3.le; linarith [k0_pos]
    have := mul_le_mul_of_nonneg_left h1 h4.le; linarith
  have lv := T.levelTwo n g v p hp h.hp0 h.pred h.dir hb
  have hF : ∀ x, y * lin v (opp x) = -(y * lin v x) := fun x => by rw [lin_opp']; ring
  have key := combine (P := fun x => Wm p g x - y * lin v x) (R := fun _ => 0) (k := y) (ε := 0) (C0 := 0) (a2 := p * s.z2) (b2 := p * s.z2 * s.e2) (a3 := 0) (b3 := 0)
    (c3 := p ^ 2 * (1 - y ^ 2)) h hb T y0 hy (by linarith) hy (hyk.trans kcm) le_rfl j2 j3 (fun x => by ring)
    (by simp only [abs_zero, Ex_const, zero_mul, zero_div, add_zero, sub_zero]; exact le_of_eq (Ex_congr fun x => by congr 1; ring))
    (by simp) (by rw [sq2_sub hp hF]; have := mul_le_mul_of_nonneg_left lv hp.le; linarith) (by rw [zero_mul, zero_mul, zero_add, zero_add]; exact sqp_sub_lin hp hp1 h.pred h.dir.unit h.hq)
  set D := Dw c p g v
  set b := B4 v / p
  have hb0 : 0 ≤ b := h.b_pos.le
  have n1 := N.stageD s hs
  obtain ⟨n2, n3⟩ := N.stageB s hs
  have hjz : 0 ≤ s.J2 * s.z2 := mul_nonneg j2 z2
  have m1 : p * (s.J2 * s.z2) ≤ c.p0 * (s.J2 * s.z2) := mul_le_mul_of_nonneg_right h.hp0 hjz
  have m2 := mul_le_mul_of_nonneg_right m1 hD
  have m3 : c.p0 * (s.J2 * s.z2) * D ≤ c.lD * s.y1 * D := mul_le_mul_of_nonneg_right (by linarith) hD
  have m4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 e2) hb0
  have yy : y ^ 2 ≤ 1 := by
    have : k0 ^ 2 ≤ 1 := by rw [k0_sq]; linarith [K_lt]
    exact (pow_le_pow_left₀ (y0.le.trans hy) hyk 2).trans this
  have m5 : p ^ 2 * (1 - y ^ 2) ≤ c.p0 ^ 2 * (1 - s.y1 ^ 2) := by
    have h1 : s.y1 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ y0.le hy 2
    have h2 : p ^ 2 ≤ c.p0 ^ 2 := pow_le_pow_left₀ hp.le h.hp0 2
    exact mul_le_mul h2 (by linarith) (by linarith) (sq_nonneg _)
  have m6 := mul_le_mul_of_nonneg_left m5 j3
  have m7 : 0 ≤ s.J3 * (c.p0 ^ 2 * (1 - s.y1 ^ 2)) := le_trans (mul_nonneg j3 (mul_nonneg (sq_nonneg _) (by linarith))) m6
  have pos : 0 < s.lb * s.y1 - c.p0 * s.J2 * s.z2 * s.e2 := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn n2.le; linarith
  have m8 := mul_le_mul_of_nonneg_left hb.1 pos.le
  linarith

/-- The last range. -/
theorem last_empty (N : Numbers c r k1 l z) (T : StageSteps c z) (S : Steps c) {v : Fin n → ℝ} {y : ℝ} (h : Exc c p g v y) (hb : z.In (B4 v / p))
    (hy : z.y1 ≤ y) (hyk : y ≤ k0) (hD : 0 ≤ Dw c p g v) : False := by
  have hp := h.hp
  have hp1 : p ≤ 1 / 2 := h.hp0.trans N.p0_le
  obtain ⟨y0, j2, j3, z2, e2⟩ := N.y_pos z (List.mem_cons_self)
  have hε := N.ε_nn
  have he : 0 < √(1 - p) := sqrt_pos.2 (by linarith)
  have he1 : √(1 - p) ≤ 1 := by rw [sqrt_le_one]; linarith
  set k := y / √(1 - p) with hk
  have hy0 : 0 < y := y0.trans_le hy
  have k0' : y ≤ k := by rw [hk, le_div_iff₀ he]; exact mul_le_of_le_one_right hy0.le he1
  have hkp : 0 < k := hy0.trans_le k0'
  have hcm : k ≤ c.cm := by
    rw [hk, div_le_iff₀ he]
    have h1 : √(1 - c.p0) ≤ √(1 - p) := sqrt_le_sqrt (by linarith [h.hp0])
    have h3 : 0 < √(1 - c.p0) := sqrt_pos.2 (by linarith [N.p0_le])
    have h2 := N.k1_ge.trans N.cm
    have h4 : 0 < c.cm := by by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg h h3.le; linarith [k0_pos]
    have := mul_le_mul_of_nonneg_left h1 h4.le; linarith
  have hbn := hb.2.trans N.bn
  have hb0 := h.b_pos
  have lv := T.levelTwo n g v p hp h.hp0 h.pred h.dir hb
  have rs := S.residual n g v p y hp h.hp0 h.pred h.dir hbn h.hq (by linarith [N.k1_ge, N.yn])
  have ct := S.cut n v p hp h.hp0 h.dir hbn
  have hF : ∀ x, k * hn p (lin v (opp x)) = -(k * hn p (lin v x)) := fun x => by rw [lin_opp', hn_neg]; ring
  have key := combine (P := fun x => Wm p g x - k * hn p (lin v x)) (R := fun u => k * rn p u) (k := k) (ε := c.ε) (C0 := c.c12 * (B4 v / p))
    (a2 := p * z.z2) (b2 := p * z.z2 * z.e2) (a3 := p ^ 2 * c.r2) (b3 := p ^ 2 * c.r1) (c3 := 0) h hb T y0 hy (by linarith) (hy.trans k0') hcm hε j2 j3
    (fun x => by rw [rn]; ring)
    (by
      have := Ex_mono fun x : Cube n => S.cost p (lin v x) (Wm p g x - k * hn p (lin v x)) k hp h.hp0 hkp
      have e : ∀ q : ℝ, c.ε * q ^ 2 / k = c.ε / k * q ^ 2 := fun q => by ring
      simp only [e] at this
      rw [Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left] at this
      refine (le_of_eq (Ex_congr fun x => ?_)).trans (this.trans (le_of_eq ?_))
      · congr 1; ring
      · have e3 : (Ex fun x => |k * rn p (lin v x)|) = Ex fun x => k * |rn p (lin v x)| := Ex_congr fun x => by rw [abs_mul, abs_of_pos hkp]
        rw [e3, Ex_mul_left]; ring)
    (by
      have e : ∀ x : Cube n, sL (LB v) (lin v x) * (k * rn p (lin v x)) - |k * rn p (lin v x)| = k * (sL (LB v) (lin v x) * rn p (lin v x) - |rn p (lin v x)|) := fun x => by
        rw [abs_mul, abs_of_pos hkp]; ring
      rw [Ex_congr e, Ex_mul_left]
      set X := Ex fun x => sL (LB v) (lin v x) * rn p (lin v x) - |rn p (lin v x)|
      rcases le_total X 0 with hX | hX
      · exact (mul_nonpos_of_nonneg_of_nonpos hkp.le hX).trans (mul_nonneg N.c12_nn hb0.le)
      · exact (mul_le_mul_of_nonneg_right hcm hX).trans ct)
    (by rw [sq2_sub hp hF]; have := mul_le_mul_of_nonneg_left lv hp.le; linarith)
    (by rw [add_zero]; exact rs.trans (le_of_eq (by ring)))
  set D := Dw c p g v
  set b := B4 v / p
  have hjz : 0 ≤ (z.J2 + c.ε) * z.z2 := mul_nonneg (by linarith) z2
  have m1 : p * ((z.J2 + c.ε) * z.z2) ≤ c.p0 * ((z.J2 + c.ε) * z.z2) := mul_le_mul_of_nonneg_right h.hp0 hjz
  have h2 : p ^ 2 ≤ c.p0 ^ 2 := pow_le_pow_left₀ hp.le h.hp0 2
  have m2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : 0 ≤ z.J3 + c.ε) N.r2_nn)
  have m3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : 0 ≤ z.J3 + c.ε) N.r1_nn)
  have m4 := mul_le_mul_of_nonneg_right m1 e2
  have cD : p * ((z.J2 + c.ε) * z.z2) + p ^ 2 * ((z.J3 + c.ε) * c.r2) - c.lD * z.y1 ≤ 0 := by linarith [N.lastD]
  have cB : p * ((z.J2 + c.ε) * z.z2) * z.e2 + p ^ 2 * ((z.J3 + c.ε) * c.r1) - (z.lb - c.c12) * z.y1 < 0 := by linarith [N.lastB]
  have f1 := mul_nonpos_of_nonpos_of_nonneg cD hD
  have f2 := mul_neg_of_neg_of_pos cB hb0
  linarith

/-- The bound for the dual function. `mA`, `mB` are the two uses of the absolute mean on the cube. -/
theorem core_of (N : Numbers c r k1 l z) (mA : Mean r.sA r.CA) (mB : Mean r.sB r.CB) (S : Steps c) (T : ∀ s ∈ l, StageSteps c s) (Tz : StageSteps c z) : Core c :=
    fun n p g₀ hp hp0 hg₀ => by
  by_contra hcon; push Not at hcon
  obtain ⟨g, hg, hqn, hE⟩ := reflect hp hg₀
  rw [← hE] at hcon
  have hp1 : p ≤ 1 / 2 := hp0.trans N.p0_le
  obtain ⟨L1, X, hX, L2⟩ := level_one hp (by linarith) hg hcon
  have hk1 := N.k1_ge
  set Q := ∑ i, qc p g {i} ^ 2
  have he : ee c p < 1 := by
    rw [ee]; split_ifs
    · linarith
    · rw [sqrt_lt' one_pos]; linarith
  have he0 : 0 ≤ ee c p := by rw [ee]; split_ifs <;> positivity
  have he2 : 0 < 1 - ee c p ^ 2 := by nlinarith
  have hQ : r.q0 ≤ Q := by
    have h1 := N.first p hp hp0
    have h2 : r.q0 * (1 - ee c p ^ 2) < Q * (1 - ee c p ^ 2) := by linarith
    exact (lt_of_mul_lt_mul_right h2 he2.le).le
  have hQ0 : 0 < Q := N.q0_pos.trans_le hQ
  have hs := sqrt_pos.2 hQ0
  have hs2 := sq_sqrt hQ0.le
  set y := √Q
  set v : Fin n → ℝ := fun i => qc p g {i} / y with hv
  have hq : ∀ i, qc p g {i} = y * v i := fun i => by simp only [hv]; field_simp
  have unit : ∑ i, v i ^ 2 = 1 := by simp only [hv, div_pow, ← sum_div, hs2]; exact div_self hQ0.ne'
  have vs : ∀ i, v i ^ 2 * y ^ 2 ≤ p := fun i => by
    rw [← mul_pow, mul_comm, ← hq]; exact qc_single_le hp (by linarith) hg.le hg.dep i
  have hXy : ∑ i, X i * qc p g {i} = (∑ i, v i * X i) * y := by rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [hq]; ring
  set x := ∑ i, v i * X i
  have hx2 : x ^ 2 ≤ ∑ i, X i ^ 2 := by have := sum_mul_sq_le_sq_mul_sq univ v X; rwa [unit, one_mul] at this
  have hxe : x ≤ Ex fun w => |lin v w| := hX v
  have L3 : 2 / π * (1 + p / 6) ≤ x * y + ee c p * (1 - (x ^ 2 + y ^ 2) / 2) := by
    refine L2.trans ?_
    rw [hXy, hs2]; have := mul_le_mul_of_nonneg_left hx2 he0; linarith
  have hsum : r.S ≤ x + y := by
    by_contra h; push Not at h
    have n1 := N.sum p hp hp0
    have hx0 : 0 < x := by
      by_contra h; push Not at h
      have h1 := mul_nonpos_of_nonpos_of_nonneg h hs.le
      have h2 : 0 ≤ ee c p * ((x ^ 2 + y ^ 2) / 2) := by positivity
      have h3 : 0 ≤ (1 - ee c p) * (r.S / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have := half_sum he0 he.le L3 (by linarith) (by linarith : (x + y) / 2 ≤ r.S / 2)
    linarith
  -- the first two rounds
  have vA : ∀ i, v i ^ 2 ≤ r.sA := fun i => by
    have h1 := vs i; rw [hs2] at h1
    have h2 : v i ^ 2 * r.q0 ≤ v i ^ 2 * Q := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
    exact le_of_mul_le_mul_right (by linarith [N.hA]) N.q0_pos
  have yA : r.yA ≤ y := by
    have := mA n v unit vA; have h1 := mul_le_mul_of_nonneg_left (B4_le unit vA) N.CA_nn; linarith [N.yA]
  have vB : ∀ i, v i ^ 2 ≤ r.sB := fun i => by
    have h2 : v i ^ 2 * r.yA ^ 2 ≤ v i ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.yA_pos.le yA 2) (sq_nonneg _)
    exact le_of_mul_le_mul_right (by linarith [N.hB, vs i]) (pow_pos N.yA_pos 2)
  have hmB := mB n v unit vB
  have yB : r.yB ≤ y := by have h1 := mul_le_mul_of_nonneg_left (B4_le unit vB) N.CB_nn; linarith [N.yB]
  have dir : Dir c p v := ⟨unit, fun i => div_nonneg (hqn i) hs.le, fun i => by
    have h2 : v i ^ 2 * r.yB ^ 2 ≤ v i ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.yB_pos.le yB 2) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left N.hmb hp.le
    exact le_of_mul_le_mul_right (by linarith [vs i]) (pow_pos N.yB_pos 2)⟩
  have E : Exc c p g v y := ⟨hp, hp0, hg, dir, hq, hcon⟩
  have hb := E.b_pos
  have hBb : B4 v = p * (B4 v / p) := by field_simp
  have hbm : B4 v / p ≤ c.mb := by rw [div_le_iff₀ hp]; exact B4_le unit dir.small
  have sp := S.sparse n v p hp hp0 dir
  have hD : 0 ≤ Dw c p g v := by have := capQ_nonneg hp.le (by linarith) hg.le v; rw [Dw]; linarith
  have hyk : y ≤ k0 := by
    have h1 := E.y_le (by linarith)
    have h2 := mul_nonneg N.cs_nn hb.le
    rw [del] at sp; linarith
  have ys : ∀ s ∈ z :: l, s.In (B4 v / p) → s.y1 ≤ y := fun s hs h => by
    have h1 := N.y_le s hs
    have h2 : B4 v ≤ c.p0 * s.b1 := by rw [hBb]; exact mul_le_mul hp0 h.2 hb.le N.p0_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 N.CB_nn; linarith
  rcases N.cover _ hb.le hbm with ⟨s, hs, h⟩ | h
  · exact stage_empty N hs (T s hs) E h (ys s (List.mem_cons_of_mem _ hs) h) hyk hD
  · exact last_empty N Tz S E h (ys z List.mem_cons_self h) hyk hD

end
end Halfspace.Erasure.Wide

import Wide.PertGauss

/-! # One row of the constants of Lemma 3.1 -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-- The exponent of the coefficient, for a selected variance `s`. -/
def ex (v : Fin n → ℝ) (j : ℕ) (s t : ℝ) : ℝ := exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B4 v - s ^ 2 / j) * t ^ 4)

/-- There is a majorant for `j` selected indices whose integral gives `J`. -/
def Row (v : Fin n → ℝ) (j : ℕ) (J : ℝ) : Prop := ∃ F : ℝ → ℝ, IntegrableOn F (Set.Ioc 0 (LB v)) ∧ 1 / π * ∫ t in Set.Ioc 0 (LB v), F t ≤ J ∧
  ∀ t ∈ Set.Ioc 0 (LB v), ∀ T : Finset (Fin n), T.card ≤ j → (5 / 4) ^ j * ex v j (∑ i ∈ T, v i ^ 2) t ≤ F t

theorem sel_small {m : ℝ} (h : ∀ i, v i ^ 2 ≤ m) {j : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ j) (hm : 0 ≤ m) : ∑ i ∈ T, v i ^ 2 ≤ j * m := by
  refine (sum_le_card_nsmul T _ m fun i _ => h i).trans ?_
  rw [nsmul_eq_mul]; gcongr

theorem sel_four {B0 r : ℝ} (hB : B4 v ≤ B0) {j : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ j) (hr : 0 ≤ r) (h : j * B0 ≤ r ^ 2) : ∑ i ∈ T, v i ^ 2 ≤ r := by
  refine le_of_sq_le_sq ?_ hr
  refine le_trans ?_ h
  refine (sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => v i ^ 2)).trans ?_
  have h1 : ∑ i ∈ T, (v i ^ 2) ^ 2 ≤ B4 v := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => by positivity).trans (le_of_eq ?_)
    rw [B4]; exact sum_congr rfl fun i _ => by ring
  have h2 : (T.card : ℝ) ≤ j := by exact_mod_cast hT
  exact mul_le_mul h2 (h1.trans hB) (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem Gm_nonneg {a h H w c T0 E t : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) (hE : 0 ≤ E) (ht : 0 < t) : 0 ≤ Gm a h H w c T0 E t := by
  have d : ∀ k, 0 ≤ tp k a 0 t - tp k a H t := fun k => by
    rw [sub_nonneg]
    rcases le_or_gt t H with h | h
    · rw [tp, Set.indicator_of_notMem (by simpa using h)]; exact tp_nonneg k a 0 ht.le
    · rw [tp_of_lt h, tp_of_lt ht]
  have q1 := tp_nonneg 0 c H ht.le
  have q2 := tp_nonneg 0 0.04798 T0 ht.le
  have := d 0; have := d 4; have := d 8
  unfold Gm; positivity

/-- A row from its numbers. -/
theorem row_of (hv : ∑ i, v i ^ 2 = 1) {j : ℕ} {B0 r J : ℝ} (a h H w c T0 E x y z g : ℝ) (hB : B4 v ≤ B0) (hr : ∀ T : Finset (Fin n), T.card ≤ j → ∑ i ∈ T, v i ^ 2 ≤ r) (hj : 0 < j)
    (ha : a = (1 - r) / 10) (a0 : 0 < a) (hh : 0 ≤ h) (hh' : 0.018 * (B0 - r ^ 2 / j) ≤ h) (hH : 0.036 * r * H ^ 2 ≤ 0.1 * j) (hH4 : h * H ^ 4 ≤ 1.6) (H0 : 0 < H)
    (hw : 0 ≤ w) (hw' : T0 ≤ H ∨ E ≤ w) (hc : c ≤ 0.1 - 0.018 * (B0 * T0 ^ 2)) (c0 : 0 < c) (hE : exp (5 * j / 36) ≤ E) (hT : 0 < T0)
    (g0 : 0 ≤ g) (hg : 3.1416 ≤ a * (2 * g) ^ 2) (hx1 : a * H ^ 2 ≤ 64) (hx : x ≤ (1 - a * H ^ 2 / 64) ^ 64)
    (hy : 1 ≤ y * (1 + c * H ^ 2 / 64) ^ 64) (hz : 1 ≤ z * (1 + 0.04798 * T0 ^ 2 / 64) ^ 64)
    (hJ : 0.31835 * ((5 / 4) ^ j * (g + h * (3 / (2 * a) * (1 / (2 * a) * g) - (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a))))
        + h ^ 2 * (7 / (2 * a) * (5 / (2 * a) * (3 / (2 * a) * (1 / (2 * a) * g)))
          - (H ^ 7 * x / (2 * a) + 7 / (2 * a) * (H ^ 5 * x / (2 * a) + 5 / (2 * a) * (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a))))))
        + (w * (y / (2 * c) / H) + E * (z / (2 * 0.04798) / T0)))) ≤ J) : Row v j J := by
  have E0 : 0 < E := (exp_pos _).trans_le hE
  have hB4 := B4_pos' hv
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hx' : x ≤ exp (-(a * H ^ 2)) := hx.trans (by have := one_sub_div_pow_le_exp_neg (n := 64) (t := a * H ^ 2) (by exact_mod_cast hx1); exact_mod_cast this)
  have hG := Gm_int a0 hh H0 hw c0 hT E0.le g0 hg hx' (exp_neg_le 64 (by norm_num) (by positivity) le_rfl (by exact_mod_cast hy)) (exp_neg_le 64 (by norm_num) (by positivity) le_rfl (by exact_mod_cast hz))
  have pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Gm a h H w c T0 E t := fun t ht => Gm_nonneg hh hw E0.le ht
  refine ⟨fun t => (5 / 4) ^ j * Gm a h H w c T0 E t, (hG.1.mono_set Set.Ioc_subset_Ioi_self).const_mul _, ?_, fun t ht T hT' => ?_⟩
  · rw [integral_const_mul]
    have hK : 1 / π ≤ 0.31835 := by linarith [K_le, show 2 / π = 2 * (1 / π) by ring]
    have i1 := setIntegral_mono_set hG.1 ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall pos)) (Filter.Eventually.of_forall fun x (hx : x ∈ Set.Ioc 0 (LB v)) => Set.Ioc_subset_Ioi_self hx)
    have i0 : 0 ≤ ∫ t in Set.Ioc 0 (LB v), Gm a h H w c T0 E t := setIntegral_nonneg measurableSet_Ioc fun t ht => pos t ht.1
    refine le_trans ?_ hJ
    gcongr
    exact i1.trans hG.2
  · have hL := LB_sq hB4
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine exp_coef_le ht.1 ?_ hB hB4.le (sum_nonneg fun _ _ => sq_nonneg _) (hr T hT') j0 ha hh hh' hH hH4 hw hw' hc hE
    have t0 := ht.1.le
    have t1 := ht.2
    rw [← hL.2.1]; gcongr

/-- The coefficient from two rows, one for the level 2. -/
theorem JcT_rows (hv : ∑ i, v i ^ 2 = 1) (P : Cube n → ℝ) {j2 : ℕ} (hj : 2 ≤ j2) {F2 F3 : ℝ → ℝ} {t : ℝ}
    (h2 : ∀ T : Finset (Fin n), T.card ≤ j2 → (5 / 4) ^ j2 * ex v j2 (∑ i ∈ T, v i ^ 2) t ≤ F2 t)
    (h3 : ∀ T : Finset (Fin n), T.card ≤ 3 → (5 / 4) ^ 3 * ex v 3 (∑ i ∈ T, v i ^ 2) t ≤ F3 t) :
    JcT (1 / 5) 1 v (coeff P) t ≤ F2 t * sq2 P + F3 t * sqp P := by
  have e : ∀ S : Finset (Fin n), coeff P S ^ 2 / (1 - 1 / 5 : ℝ) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - |ph 1 (t * v i)|) * (1 / 5)) =
      coeff P S ^ 2 * (1 / (4 / 5 : ℝ) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - |cos (t * v i)|) * (1 / 5))) := fun S => by
    simp only [ph_one]; norm_num; ring
  rw [JcT, sum_congr rfl fun S _ => e S, ← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => S.card = 2), sq2, sqp, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun S hS => ?_) (sum_le_sum fun S _ => ?_)
  · obtain ⟨s, _, ⟨T, hT, rfl⟩, h⟩ := coef_term hv (j := j2) (by omega) S t
    have hc : S.card = 2 := (mem_filter.1 hS).2
    rw [show S.card - j2 = 0 by omega, pow_zero, mul_one] at h
    rw [mul_comm (F2 t)]; exact mul_le_mul_of_nonneg_left (h.trans (h2 T hT)) (sq_nonneg _)
  · obtain ⟨s, _, ⟨T, hT, rfl⟩, h⟩ := coef_term hv (j := 3) (by norm_num) S t
    calc _ ≤ coeff P S ^ 2 * ((5 / 4) ^ 3 * (25 / 16) ^ (S.card - 3) * ex v 3 (∑ i ∈ T, v i ^ 2) t) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = ((5 / 4) ^ 3 * ex v 3 (∑ i ∈ T, v i ^ 2) t) * ((25 / 16) ^ (S.card - 3) * coeff P S ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h3 T hT) (by positivity)

/-- A stage of Lemma 3.1 from its two rows. -/
theorem perturb_rows {c : Consts} {s : Stage} (hc : c.p0 ≤ 1 / 20) {j2 : ℕ} (hj : 2 ≤ j2)
    (h : ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir c p v → s.In (B4 v / p) → Row v j2 s.J2 ∧ Row v 3 s.J3) : Perturb c s := by
  intro n v p k ε W P R hp hp0 hd hs hk _ hε hW hE
  obtain ⟨⟨F2, i2, k2, m2⟩, ⟨F3, i3, k3, m3⟩⟩ := h n v p hp hp0 hd hs
  exact perturb_of hp (hp0.trans hc) (B4_pos' hd.unit) hk hε i2 i3 (fun t ht => JcT_rows hd.unit P hj (m2 t ht) (m3 t ht)) k2 k3 hW hE

end
end Halfspace.Erasure.Wide

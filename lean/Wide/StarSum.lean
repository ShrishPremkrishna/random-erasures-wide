import Wide.StarFour

/-! # The derivative against `H` on all levels from 3, at most `.678 √b` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem HI_congr {f g : ℝ → ℝ} {a : ℝ} (hf : HI f a) (h : ∀ t, 0 < t → f t = g t) : HI g a :=
  ⟨hf.1.congr_fun (fun t ht => h t ht) measurableSet_Ioi, by rw [← hf.2]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (h t ht).symm⟩

theorem HI_hD : ∃ a ≤ (4.5415 : ℝ), HI hD a := by
  have h := (HI_tp 1 (c := 0.2202) (L := 0) (by norm_num) le_rfl).add ((HI_tp 3 (c := 0.2202) (L := 0) (by norm_num) le_rfl).mul 0.2202)
  refine ⟨_, ?_, HI_congr h fun t ht => ?_⟩
  · have a3 := TI_step0 1 (c := 0.2202) (by norm_num)
    have a1 : TI 1 0.2202 0 = 1 / 0.4404 := by rw [TI_one (by norm_num)]; norm_num
    norm_num at a3 a1 ⊢; linarith
  · rw [tp_of_lt ht, tp_of_lt ht, hD]; ring

/-- The whole bound, divided by `√b`. -/
def BS (b t : ℝ) : ℝ := 0.007218 * tp 4 0.46 0 t + 1 / 4 * tp 3 0.46 0 t + Bth b t

theorem BS_int {b : ℝ} (hb : 0 < b) : IntegrableOn (BS b) (Set.Ioi 0) ∧ 2 / π * ∫ t in Set.Ioi (0 : ℝ), BS b t ≤ 0.678 := by
  obtain ⟨a, ha, h1⟩ := HI_hD
  obtain ⟨c, hc, h2⟩ := HI_rp (by unfold hD; fun_prop) hD_nn h1 (TS_pos hb)
  have hq := sqrt_pos.2 hb
  have g1 : 2 / √b ≤ 4 / √b := by gcongr; norm_num
  have g2 : 4 / √b ≤ 4.5 / √b := by gcongr; norm_num
  have h : HI (BS b) _ := HI_congr ((((HI_tp 4 (c := 0.46) (L := 0) (by norm_num) le_rfl).mul 0.007218).add ((HI_tp 3 (c := 0.46) (L := 0) (by norm_num) le_rfl).mul (1 / 4))).add
    ((((((HI_tp 6 (c := 0.428) (L := 0) (by norm_num) le_rfl).add ((HI_tp 6 (c := 0.428) (L := 3.5) (by norm_num) (by norm_num)).mul (-1))).mul 0.00722).add
      ((HI_tp 4 (c := 0.322) (L := 3.5) (by norm_num) (by norm_num)).mul 0.03452)).add
      (((HI_lp (by positivity : 0 < 2 / √b) g1).mul 0.04634).add ((HI_lp (by positivity : 0 < 4 / √b) g2).mul 0.10207))).add (h2.mul 0.0294))) fun t _ => by
        unfold BS Bth; ring
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have a0 : TI 0 0.46 0 ≤ 1.3067 := TI_zero_le (by norm_num) (by norm_num) (by norm_num)
  have a2 := TI_step0 0 (c := 0.46) (by norm_num)
  have a4 := TI_step0 2 (c := 0.46) (by norm_num)
  have a3 := TI_step0 1 (c := 0.46) (by norm_num)
  have a1 : TI 1 0.46 0 = 1 / 0.92 := by rw [TI_one (by norm_num)]; norm_num
  have m1 := TI6_mid
  have m2 := TI4_tail
  have l1 : log (4 / √b / (2 / √b)) ≤ 0.6932 := by
    rw [show 4 / √b / (2 / √b) = 2 by field_simp; norm_num]; linarith [log_two_lt_d9]
  have l2 : log (4.5 / √b / (4 / √b)) ≤ 0.125 := by
    rw [show 4.5 / √b / (4 / √b) = 1.125 by field_simp; norm_num]; refine (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have key : ∀ x y : ℝ, x ≤ y → 0 ≤ y → 2 / π * x ≤ 0.6367 * y := fun x y h h0 => (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_le_mul_of_nonneg_right K_le h0)
  refine (key _ 1.0638 ?_ (by norm_num)).trans (by norm_num)
  norm_num at a0 a2 a4 a3 a1 m1 m2 l1 l2 ha hc ⊢
  linarith

variable {v : Fin n → ℝ}

theorem LA_bound (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (pos : ∀ i, 0 ≤ v i) (hb : 0 < B4 v / p) (hb1 : B4 v / p ≤ 0.18)
    (hN : ∀ t, exp (-t ^ 2 / 2) ≤ phi p v t) {c : Finset (Fin n) → ℝ} (hc : TestA c) :
    LA km p v (TS (B4 v / p)) c - ∑ S, c S * Hc v S ≤ 0.678 * √(B4 v / p) := by
  have hB := BS_int hb
  have hq := sqrt_pos.2 hb
  have h := LA_sub hp v (TS_pos hb) hc (hB.1.const_mul √(B4 v / p)) fun t ht => by
    have h1 : (B4 v / p * t ^ 2 / 24 / √6 + t * √(B4 v / p) / 4) * (t ^ 3 * exp (-(23 / 50 * t ^ 2))) ≤ t * (√(B4 v / p) * (0.007218 * tp 4 0.46 0 t + 1 / 4 * tp 3 0.46 0 t)) := by
      set b := B4 v / p
      set q := √b
      have qq : b = q ^ 2 := (sq_sqrt hb.le).symm
      have q1 : q ≤ 0.42427 := by refine (sqrt_le_left (by norm_num)).2 (hb1.trans ?_); norm_num
      have a2 : 1 / √6 ≤ 0.40825 := by have := s6; rwa [sqrt_div zero_le_one, sqrt_one] at this
      rw [tp_of_lt ht, tp_of_lt ht, show (23 / 50 : ℝ) = 0.46 by norm_num]
      set E := exp (-(0.46 * t ^ 2))
      have E0 : 0 < E := exp_pos _
      calc _ = 1 / 24 * q * (1 / √6) * (q * (t ^ 5 * E)) + t * (q * (1 / 4 * (t ^ 3 * E))) := by rw [qq]; ring
        _ ≤ 1 / 24 * 0.42427 * 0.40825 * (q * (t ^ 5 * E)) + t * (q * (1 / 4 * (t ^ 3 * E))) := by gcongr
        _ ≤ 0.007218 * (q * (t ^ 5 * E)) + t * (q * (1 / 4 * (t ^ 3 * E))) := by gcongr; norm_num
        _ = _ := by ring
    refine (err_one hp hp1 hv hb ht (hN t)).trans ((add_le_add h1 (third_le hp hp1 hv pos hb hb1 ht)).trans (le_of_eq ?_))
    rw [BS]; ring
  rw [integral_const_mul] at h
  have := mul_le_mul_of_nonneg_left hB.2 hq.le
  linarith

end
end Halfspace.Erasure.Wide

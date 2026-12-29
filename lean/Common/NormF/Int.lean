import Common.NormF.Point

/-! # The integrals of the case F -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section

/-- Integrable on the half-line, with the given integral. -/
def HI (f : ℝ → ℝ) (a : ℝ) : Prop := IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), f t = a

theorem HI.add {f g : ℝ → ℝ} {a b : ℝ} (hf : HI f a) (hg : HI g b) : HI (fun t => f t + g t) (a + b) :=
  ⟨Integrable.add hf.1 hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem HI.mul {f : ℝ → ℝ} {a : ℝ} (hf : HI f a) (r : ℝ) : HI (fun t => r * f t) (r * a) := ⟨Integrable.const_mul hf.1 r, by rw [integral_const_mul, hf.2]⟩

theorem HI_tp (k : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) : HI (tp k c L) (TI k c L) := tp_int k hc hL

theorem TI_step0 (k : ℕ) {c : ℝ} (hc : 0 < c) : TI (k + 2) c 0 = (k + 1) / (2 * c) * TI k c 0 := by
  rw [TI_step k hc]; simp

/-- The integral from 0, from a bound for the root. -/
theorem TI_zero_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (h : 3.1416 ≤ c * (2 * r) ^ 2) : TI 0 c 0 ≤ r := by
  rw [TI_zero, div_le_iff₀ two_pos, sqrt_le_left (by positivity), div_le_iff₀ hc]
  linarith [pi_lt_d4]

theorem TI_one_le {c L r : ℝ} (hc : 0 < c) (h : exp (-(c * L ^ 2)) ≤ r) : TI 1 c L ≤ r / (2 * c) := by rw [TI_one hc]; gcongr

theorem K_le : 2 / π ≤ 0.6367 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d4]

theorem Bf_int : IntegrableOn Bf (Set.Ioi 0) ∧ 2 / π * ∫ t in Set.Ioi (0 : ℝ), Bf t ≤ 1.3 := by
  have h : HI Bf _ := ((((HI_tp 4 (c := 0.45) (L := 0) (by norm_num) le_rfl).mul (1 / 80)).add ((HI_tp 3 (c := 0.45) (L := 0) (by norm_num) le_rfl).mul 0.4083)).add
    ((HI_tp 6 (c := 1 / 3) (L := 0) (by norm_num) le_rfl).mul 0.0031)).add ((HI_tp 4 (c := 1 / 3) (L := 0) (by norm_num) le_rfl).mul 0.0685) |>.add
    (((HI_tp 1 (c := 0.216) (L := 6.6) (by norm_num) (by norm_num)).add (HI_tp 1 (c := 0.06165) (L := 20) (by norm_num) (by norm_num))).mul 31.63)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have a0 : TI 0 0.45 0 ≤ 1.3212 := TI_zero_le (by norm_num) (by norm_num) (by norm_num)
  have b0 : TI 0 (1 / 3) 0 ≤ 1.535 := TI_zero_le (by norm_num) (by norm_num) (by norm_num)
  have a2 := TI_step0 0 (c := 0.45) (by norm_num)
  have a4 := TI_step0 2 (c := 0.45) (by norm_num)
  have a3 := TI_step0 1 (c := 0.45) (by norm_num)
  have a1 : TI 1 0.45 0 = 1 / 0.9 := by rw [TI_one (by norm_num)]; norm_num
  have b2 := TI_step0 0 (c := 1 / 3) (by norm_num)
  have b4 := TI_step0 2 (c := 1 / 3) (by norm_num)
  have b6 := TI_step0 4 (c := 1 / 3) (by norm_num)
  have c1 := TI_one_le (c := 0.216) (L := 6.6) (r := 0.0002) (by norm_num) (exp_neg_le 64 (x := 9.4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have c2 := TI_one_le (c := 0.06165) (L := 20) (r := 0.000001) (by norm_num) (exp_neg_le 32 (x := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num at a0 b0 a2 a4 a3 a1 b2 b4 b6 c1 c2 ⊢
  refine (mul_le_mul K_le (?_ : _ ≤ (2.041 : ℝ)) ?_ (by norm_num)).trans (by norm_num)
  · linarith
  · have := TI_nonneg 4 (c := 9 / 20) (L := 0) le_rfl
    have := TI_nonneg 3 (c := 9 / 20) (L := 0) le_rfl
    have := TI_nonneg 6 (c := 1 / 3) (L := 0) le_rfl
    have := TI_nonneg 4 (c := 1 / 3) (L := 0) le_rfl
    have := TI_nonneg 1 (c := 27 / 125) (L := 33 / 5) (by norm_num)
    have := TI_nonneg 1 (c := 1233 / 20000) (L := 20) (by norm_num)
    positivity

variable {n : ℕ} {v : Fin n → ℝ}

/-- The coefficient `J`. -/
theorem J_F (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) (hb : B4 v ≤ 1 / 2000) :
    1 / π * ∫ t in Set.Ioi (0 : ℝ), psi (t / TF (B4 v)) * (64 / 27 * exp (3 / 640 * t ^ 2 - damp 1 v t / 4)) ≤ 1.98 := by
  have hT := TF_pos hB
  have hc := continuous_damp (p := 1) v
  have h : HI _ _ := ((HI_tp 0 (c := 0.1153125) (L := 0) (by norm_num) le_rfl).add (HI_tp 0 (c := 0.0295625) (L := 20) (by norm_num) (by norm_num))).mul (64 / 27)
  have key := setIntegral_mono_on (μ := volume) (psi_scale_integrable hT (g := fun t => 64 / 27 * exp (3 / 640 * t ^ 2 - damp 1 v t / 4)) (by fun_prop)).integrableOn h.1 measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have p0 := tp_nonneg 0 0.1153125 0 ht.le
    have p1 := tp_nonneg 0 0.0295625 20 ht.le
    rcases le_or_gt (TF (B4 v)) t with ho | ho
    · rw [psi_out (by rw [abs_of_nonneg (by positivity)]; exact (one_le_div hT).2 ho), zero_mul]; positivity
    · have a3 := exp_damp_le hv hB hb ht ho 0 (κ := 1 / 4) (s := 3 / 640) (L := 0) (c1 := 0.1153125) (c2 := 0.0295625) (by norm_num) ht (by norm_num) (by norm_num)
      rw [pow_zero, one_mul, show 1 / 4 * damp 1 v t = damp 1 v t / 4 by ring] at a3
      refine (mul_le_of_le_one_left (by positivity) (psi_le_one _)).trans ?_
      gcongr
  rw [h.2] at key
  have a0 : TI 0 0.1153125 0 ≤ 2.6105 := TI_zero_le (by norm_num) (by norm_num) (by norm_num)
  have c1 := TI_succ 0 (c := 0.0295625) (L := 20) (by norm_num) (by norm_num)
  have c2 := TI_one_le (c := 0.0295625) (L := 20) (r := 0.001) (by norm_num) (exp_neg_le 16 (x := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hK : 1 / π ≤ 0.31835 := by linarith [K_le, show 2 / π = 2 * (1 / π) by ring]
  have c3 : TI 0 0.0295625 20 ≤ 0.001 := by norm_num at c1 c2 ⊢; linarith
  refine (mul_le_mul_of_nonneg_left (key.trans (?_ : _ ≤ (6.191 : ℝ))) (by positivity)).trans ((mul_le_mul_of_nonneg_right hK (by norm_num)).trans (by norm_num))
  linarith

end
end Halfspace.Erasure.OP

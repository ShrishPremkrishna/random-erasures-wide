import Wide.PertCoef
import Common.Tails

/-! # The exponent of the coefficient against few Gaussian pieces, and their integrals -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem quad_double {z Z c c' : ℝ} (h0 : 0 ≤ z) (hZ : z ≤ Z) (hc : 0 ≤ c) (h : exp z ≤ 1 + z + c * z ^ 2) (h' : (1 + 2 * c + 2 * c * Z + c ^ 2 * Z ^ 2) / 4 ≤ c') :
    exp (2 * z) ≤ 1 + 2 * z + c' * (2 * z) ^ 2 := by
  have e : exp (2 * z) = exp z ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  refine (pow_le_pow_left₀ (exp_pos _).le h 2).trans ?_
  have h1 : 2 * c * z ≤ 2 * c * Z := by gcongr
  have h2 : c ^ 2 * z ^ 2 ≤ c ^ 2 * Z ^ 2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * c + 2 * c * z + c ^ 2 * z ^ 2 ≤ 4 * c') (sq_nonneg z)
  linarith

/-- `e^x ≤ 1 + x + x²` up to 1.6. -/
theorem exp_le_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1.6) : exp x ≤ 1 + x + x ^ 2 := by
  have key : exp (x / 8) ≤ 1 + x / 8 + 0.55 * (x / 8) ^ 2 := by
    have := exp_bound' (x := x / 8) (by linarith) (by linarith) (n := 3) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this
    obtain ⟨y, hy⟩ : ∃ y, y = x / 8 := ⟨_, rfl⟩
    rw [← hy] at this ⊢
    have h3 : y ^ 2 * y ≤ y ^ 2 * 0.2 := by gcongr; linarith
    nlinarith [sq_nonneg y]
  have a := quad_double (Z := 0.2) (c' := 0.584) (by linarith) (by linarith) (by norm_num) key (by norm_num)
  have b := quad_double (Z := 0.4) (c' := 0.673) (by linarith) (by linarith) (by norm_num) a (by norm_num)
  have c := quad_double (Z := 0.8) (c' := 1) (by linarith) (by linarith) (by norm_num) b (by norm_num)
  rw [show 2 * (2 * (2 * (x / 8))) = x by ring, one_mul] at c; exact c

/-- The majorant: three moments up to `H`, a Gaussian from `H` (weight `w`, not needed when `H = T0`), one from `T0`. -/
def Gm (a h H w c T0 E t : ℝ) : ℝ := (tp 0 a 0 t - tp 0 a H t) + h * (tp 4 a 0 t - tp 4 a H t) + h ^ 2 * (tp 8 a 0 t - tp 8 a H t) + (w * tp 0 c H t + E * tp 0 0.04798 T0 t)

/-- The exponent for all `s` up to `r`. -/
theorem exp_coef_le {B B0 s r j a h H w c T0 E t : ℝ} (ht : 0 < t) (hb : B * t ^ 2 ≤ 2.89) (hB : B ≤ B0) (B00 : 0 ≤ B) (hs : 0 ≤ s) (hsr : s ≤ r) (hj : 0 < j) (ha : a = (1 - r) / 10)
    (hh : 0 ≤ h) (hh' : 0.018 * (B0 - r ^ 2 / j) ≤ h) (hH : 0.036 * r * H ^ 2 ≤ 0.1 * j) (hH4 : h * H ^ 4 ≤ 1.6)
    (hw : 0 ≤ w) (hw' : T0 ≤ H ∨ E ≤ w) (hc : c ≤ 0.1 - 0.018 * (B0 * T0 ^ 2)) (hE : exp (5 * j / 36) ≤ E) :
    exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B - s ^ 2 / j) * t ^ 4) ≤ Gm a h H w c T0 E t := by
  have E0 : 0 < E := (exp_pos _).trans_le hE
  have q1 := tp_nonneg 0 c H ht.le
  have q2 := tp_nonneg 0 0.04798 T0 ht.le
  have t2 : 0 < t ^ 2 := by positivity
  rcases le_or_gt t H with h1 | h1
  · have g0 : ∀ k, tp k a H t = 0 := fun k => Set.indicator_of_notMem (by simpa using h1) _
    have g1 : ∀ k, tp k a 0 t = t ^ k * exp (-(a * t ^ 2)) := fun k => tp_of_lt ht
    have x0 : 0 ≤ h * t ^ 4 := by positivity
    have x1 : h * t ^ 4 ≤ 1.6 := le_trans (by gcongr) hH4
    have key : -(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B - s ^ 2 / j) * t ^ 4 ≤ h * t ^ 4 + -(a * t ^ 2) := by
      have r0 : 0 ≤ r := hs.trans hsr
      have k1 : 0.018 * (r + s) * t ^ 2 / j ≤ 0.1 := by
        rw [div_le_iff₀ hj]
        have : 0.018 * (r + s) * t ^ 2 ≤ 0.018 * (r + r) * H ^ 2 := by gcongr
        linarith
      have k2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hsr) t2.le) (sub_nonneg.2 k1)
      have k3 : 0.018 * (B0 - r ^ 2 / j) * t ^ 4 ≤ h * t ^ 4 := by gcongr
      have k4 : 0.018 * B * t ^ 4 ≤ 0.018 * B0 * t ^ 4 := by gcongr
      have e : (r - s) * t ^ 2 * (0.1 - 0.018 * (r + s) * t ^ 2 / j) = 0.1 * (r - s) * t ^ 2 - 0.018 * (r ^ 2 / j) * t ^ 4 + 0.018 * (s ^ 2 / j) * t ^ 4 := by field_simp; ring
      rw [e] at k2; rw [ha]; linarith
    refine (exp_le_exp.2 key).trans ?_
    rw [exp_add]
    have m := mul_le_mul_of_nonneg_right (exp_le_quad x0 x1) (exp_pos (-(a * t ^ 2))).le
    have n1 : 0 ≤ w * tp 0 c H t := by positivity
    have n2 : 0 ≤ E * tp 0 0.04798 T0 t := by positivity
    simp only [Gm, g0, g1]
    refine m.trans ?_
    linarith [show (1 + h * t ^ 4 + (h * t ^ 4) ^ 2) * exp (-(a * t ^ 2)) = t ^ 0 * exp (-(a * t ^ 2)) - 0 + h * (t ^ 4 * exp (-(a * t ^ 2)) - 0) + h ^ 2 * (t ^ 8 * exp (-(a * t ^ 2)) - 0) by ring]
  · have g1 : ∀ k, tp k a 0 t = tp k a H t := fun k => by rw [tp_of_lt ht, tp_of_lt h1]
    have sq : 1 / 10 * s * t ^ 2 - 0.018 * (s ^ 2 / j) * t ^ 4 ≤ 5 * j / 36 := by
      have e : 5 * j / 36 - (1 / 10 * s * t ^ 2 - 0.018 * (s ^ 2 / j) * t ^ 4) = 0.018 / j * (s * t ^ 2 - 25 / 9 * j) ^ 2 := by field_simp; ring
      have : 0 ≤ 0.018 / j * (s * t ^ 2 - 25 / 9 * j) ^ 2 := by positivity
      linarith
    have fin : ∀ d, 0.018 * (B * t ^ 2) ≤ 0.1 - d → exp (-(1 / 10 * (1 - s) * t ^ 2) + 0.018 * (B - s ^ 2 / j) * t ^ 4) ≤ E * exp (-(d * t ^ 2)) := fun d hd => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (exp_pos _).le)
      rw [← exp_add]; refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hd t2.le
      linarith
    simp only [Gm, g1, sub_self, mul_zero, add_zero, zero_add]
    rcases le_or_gt t T0 with h2 | h2
    · have hw2 : E ≤ w := hw'.resolve_left fun h' => by linarith
      have d1 : 0.018 * (B * t ^ 2) ≤ 0.1 - c := by
        have : B * t ^ 2 ≤ B0 * T0 ^ 2 := by gcongr; exact B00.trans hB
        linarith
      refine (fin c d1).trans ?_
      have n2 : 0 ≤ E * tp 0 0.04798 T0 t := by positivity
      rw [tp_of_lt h1, pow_zero, one_mul]
      have := mul_le_mul_of_nonneg_right hw2 (exp_pos (-(c * t ^ 2))).le
      linarith
    · refine (fin 0.04798 (by linarith)).trans ?_
      have n1 : 0 ≤ w * tp 0 c H t := by positivity
      rw [tp_of_lt h2, pow_zero, one_mul]; linarith

/-- The integral of the majorant from four numbers: `x, y, z` for the exponentials, `g` for the root. -/
theorem Gm_int {a h H w c T0 E x y z g : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (H0 : 0 < H) (hw : 0 ≤ w) (hc : 0 < c) (hT : 0 < T0) (hE : 0 ≤ E)
    (hg0 : 0 ≤ g) (hg : 3.1416 ≤ a * (2 * g) ^ 2) (hx : x ≤ exp (-(a * H ^ 2))) (hy : exp (-(c * H ^ 2)) ≤ y) (hz : exp (-(0.04798 * T0 ^ 2)) ≤ z) :
    IntegrableOn (Gm a h H w c T0 E) (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), Gm a h H w c T0 E t ≤
      g + h * (3 / (2 * a) * (1 / (2 * a) * g) - (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a))))
        + h ^ 2 * (7 / (2 * a) * (5 / (2 * a) * (3 / (2 * a) * (1 / (2 * a) * g)))
          - (H ^ 7 * x / (2 * a) + 7 / (2 * a) * (H ^ 5 * x / (2 * a) + 5 / (2 * a) * (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a))))))
        + (w * (y / (2 * c) / H) + E * (z / (2 * 0.04798) / T0)) := by
  have hd : ∀ k, HI (fun t => tp k a 0 t - tp k a H t) (TI k a 0 - TI k a H) := fun k => by
    have := (HI_tp k ha le_rfl).add ((HI_tp k ha H0.le).mul (-1))
    refine ⟨this.1.congr_fun (fun t _ => by ring) measurableSet_Ioi, ?_⟩
    have e := this.2
    rw [show TI k a 0 - TI k a H = TI k a 0 + -1 * TI k a H by ring, ← e]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hG : HI (Gm a h H w c T0 E) _ := (((hd 0).add ((hd 4).mul h)).add ((hd 8).mul (h ^ 2))).add (((HI_tp 0 hc H0.le).mul w).add ((HI_tp 0 (c := 0.04798) (L := T0) (by norm_num) hT.le).mul E))
  refine ⟨hG.1, ?_⟩
  rw [hG.2]
  have z0 := TI_zero_le ha hg0 hg
  have n0 := TI_nonneg 0 (c := a) (L := H) H0.le
  have f2 := TI_step0 0 ha
  have f4 := TI_step0 2 ha
  have f6 := TI_step0 4 ha
  have f8 := TI_step0 6 ha
  have s2 := TI_step 0 ha H
  have s4 := TI_step 2 ha H
  have s6 := TI_step 4 ha H
  have s8 := TI_step 6 ha H
  have b1 := TI0_tail hc H0 hy
  have b2 := TI0_tail (c := 0.04798) (by norm_num) hT hz
  have a2 : (0 : ℝ) < 2 * a := by positivity
  -- upper bounds for the full moments, lower bounds for the tails
  have u2 : TI 2 a 0 ≤ 1 / (2 * a) * g := by rw [f2]; norm_num; gcongr
  have u4 : TI 4 a 0 ≤ 3 / (2 * a) * (1 / (2 * a) * g) := by rw [f4]; norm_num at u2 ⊢; gcongr
  have u6 : TI 6 a 0 ≤ 5 / (2 * a) * (3 / (2 * a) * (1 / (2 * a) * g)) := by rw [f6]; norm_num at u4 ⊢; gcongr
  have u8 : TI 8 a 0 ≤ 7 / (2 * a) * (5 / (2 * a) * (3 / (2 * a) * (1 / (2 * a) * g))) := by rw [f8]; norm_num at u6 ⊢; gcongr
  have l2 : H * x / (2 * a) ≤ TI 2 a H := by
    rw [s2]; refine le_add_of_le_of_nonneg ?_ (by positivity)
    norm_num; gcongr
  have l4 : H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a)) ≤ TI 4 a H := by rw [s4]; norm_num; gcongr
  have l6 : H ^ 5 * x / (2 * a) + 5 / (2 * a) * (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a))) ≤ TI 6 a H := by rw [s6]; norm_num; gcongr
  have l8 : H ^ 7 * x / (2 * a) + 7 / (2 * a) * (H ^ 5 * x / (2 * a) + 5 / (2 * a) * (H ^ 3 * x / (2 * a) + 3 / (2 * a) * (H * x / (2 * a)))) ≤ TI 8 a H := by
    rw [s8]; norm_num; gcongr
  have m1 : TI 0 a 0 - TI 0 a H ≤ g := by linarith
  gcongr

end
end Halfspace.Erasure.Wide

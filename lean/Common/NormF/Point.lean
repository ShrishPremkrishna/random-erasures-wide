import Common.NormF.Coord
import Common.NormF.Tail
import Common.Pieces

/-! # The case F: the bound for the error at every frequency 

`T = 2 π / (3.3 √b)`, written `20 π / (33 √b)`. -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-- The band. -/
def TF (b : ℝ) : ℝ := 20 * π / (33 * √b)

theorem TF_pos {b : ℝ} (hb : 0 < b) : 0 < TF b := by unfold TF; positivity

theorem TF_sq {b : ℝ} (hb : 0 < b) : b * TF b ^ 2 = 400 / 1089 * π ^ 2 := by
  rw [TF, div_pow, mul_pow 33, sq_sqrt hb.le]; field_simp; ring

theorem TF_band {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h : t < TF b) : b * t ^ 2 ≤ 3.63 := by
  have h1 : b * t ^ 2 ≤ b * TF b ^ 2 := by gcongr
  rw [TF_sq hb] at h1
  nlinarith [pi_lt_d4, pi_pos]

/-- The damping up to 20 and after. -/
theorem damp_cases (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) (hb : B4 v ≤ 1 / 2000) {t : ℝ} (ht : 0 < t) (hT : t < TF (B4 v)) :
    (t ≤ 20 ∧ 0.48 * t ^ 2 ≤ damp 1 v t) ∨ (20 < t ∧ 0.137 * t ^ 2 ≤ damp 1 v t) := by
  have h1 := damp_F hv t
  have h2 := TF_band hB ht hT
  have h3 := sq_nonneg t
  rcases le_or_gt t 20 with h | h
  · refine Or.inl ⟨h, le_trans ?_ h1⟩
    have h4 : B4 v * t ^ 2 ≤ 1 / 2000 * 20 ^ 2 := by gcongr
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    linarith
  · refine Or.inr ⟨h, le_trans ?_ h1⟩
    have h5 := mul_le_mul_of_nonneg_right h2 h3
    linarith

/-- An exponential of the damping by two Gaussian pieces. -/
theorem exp_damp_le (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) (hb : B4 v ≤ 1 / 2000) {t : ℝ} (ht : 0 < t) (hT : t < TF (B4 v)) (k : ℕ) {κ s L c1 c2 : ℝ} (hκ : 0 ≤ κ) (hL : L < t)
    (h1 : c1 = 0.48 * κ - s) (h2 : c2 = 0.137 * κ - s) : t ^ k * exp (s * t ^ 2 - κ * damp 1 v t) ≤ tp k c1 L t + tp k c2 20 t := by
  rcases damp_cases hv hB hb ht hT with ⟨h, h3⟩ | ⟨h, h3⟩
  · have h4 := mul_le_mul_of_nonneg_left h3 hκ
    refine le_trans ?_ (le_add_of_nonneg_right (tp_nonneg k c2 20 ht.le))
    rw [tp_of_lt hL]; gcongr; rw [h1]; linarith
  · have h4 := mul_le_mul_of_nonneg_left h3 hκ
    refine le_trans ?_ (le_add_of_nonneg_left (tp_nonneg k c1 L ht.le))
    rw [tp_of_lt h]; gcongr; rw [h2]; linarith

/-- The bound for the error, divided by `√b`. -/
def Bf (t : ℝ) : ℝ := 1 / 80 * tp 4 0.45 0 t + 0.4083 * tp 3 0.45 0 t + 0.0031 * tp 6 (1 / 3) 0 t + 0.0685 * tp 4 (1 / 3) 0 t
  + 31.63 * (tp 1 0.216 6.6 t + tp 1 0.06165 20 t)

theorem s6 : √(1 / 6 : ℝ) ≤ 0.40825 := by rw [sqrt_le_left (by norm_num)]; norm_num

theorem er_F (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, v i ^ 2 ≤ 1 / 80) (hB : 0 < B4 v) (hb : B4 v ≤ 1 / 2000) {t : ℝ} (ht : 0 < t) :
    √(Er 1 v (TF (B4 v)) t) ≤ t * (√(B4 v) * Bf t) := by
  have hT := TF_pos hB
  set b := B4 v with hbd
  set q := √b with hq
  have q0 : 0 < q := sqrt_pos.2 hB
  have qq : b = q ^ 2 := (sq_sqrt hB.le).symm
  have q1 : q ≤ 0.02237 := by rw [hq, sqrt_le_left (by norm_num)]; refine hb.trans ?_; norm_num
  have p4 := tp_nonneg 4 0.45 0 ht.le
  have p3 := tp_nonneg 3 0.45 0 ht.le
  have p6 := tp_nonneg 6 (1 / 3) 0 ht.le
  have p1 := tp_nonneg 1 0.216 6.6 ht.le
  have p1' := tp_nonneg 1 0.06165 20 ht.le
  have e45 : exp (-(9 / 20 * t ^ 2)) = exp (-(0.45 * t ^ 2)) := by norm_num
  rcases le_or_gt (b * t ^ 4) 1 with h | h
  · -- below `b ^ (-1/4)`
    have h1 := err_split one_pos hv hT ht
    have h2 := third_F hv hs ht h
    have c1 : π ^ 2 * t ^ 2 / (2 * TF b ^ 2) / √6 ≤ 1 / 80 * q * t ^ 2 := by
      have a1 : π ^ 2 * t ^ 2 / (2 * TF b ^ 2) = 1089 / 800 * (b * t ^ 2) := by
        have := TF_sq hB
        rw [div_eq_iff (by positivity)]
        calc π ^ 2 * t ^ 2 = 1089 / 400 * (400 / 1089 * π ^ 2) * t ^ 2 := by ring
          _ = _ := by rw [← this]; ring
      have a2 : 1 / √6 ≤ 0.40825 := by have := s6; rwa [sqrt_div zero_le_one, sqrt_one] at this
      calc _ = 1089 / 800 * (q ^ 2 * t ^ 2) * (1 / √6) := by rw [a1, qq]; ring
        _ ≤ 1089 / 800 * (0.02237 * q * t ^ 2) * 0.40825 := by gcongr; rw [sq]; gcongr
        _ ≤ 1 / 80 * q * t ^ 2 := by have : 0 < q * t ^ 2 := by positivity
                                     linarith
    have c2 : t * √(b / 1 / 6) ≤ 0.4083 * q * t := by
      rw [div_one, show b / 6 = b * (1 / 6) by ring, sqrt_mul hB.le]
      have := mul_le_mul_of_nonneg_left s6 (mul_pos ht q0).le
      have h3 := mul_pos ht q0
      linarith
    have c3 : b * t ^ 4 / 3 * √(1 / 6) ≤ 0.0031 * q * t ^ 4 := by
      calc _ ≤ 0.02237 * q * t ^ 4 / 3 * 0.40825 := by rw [qq, sq]; gcongr; exact s6
        _ ≤ _ := by have : 0 < q * t ^ 4 := by positivity
                    linarith
    have c4 : √(3 / 640) * q * t ^ 2 ≤ 0.0685 * q * t ^ 2 := by
      gcongr; rw [sqrt_le_left (by norm_num)]; norm_num
    have h3 := h1.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add c1 c2) (by positivity)) (h2.trans (mul_le_mul_of_nonneg_right (add_le_add c3 c4) (by positivity))))
    refine h3.trans ?_
    have h4 : t * (q * (31.63 * (tp 1 0.216 6.6 t + tp 1 0.06165 20 t))) ≥ 0 := by positivity
    rw [Bf, tp_of_lt ht, tp_of_lt ht, tp_of_lt ht, tp_of_lt ht, e45]
    rw [show ∀ x y z w u : ℝ, t * (q * (x + y + z + w + u)) = t * (q * (x + y + z + w)) + t * (q * u) from fun _ _ _ _ _ => by ring]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h4)
    ring
  · -- above
    have t66 : 6.6 < t := by
      by_contra hc; push Not at hc
      have : b * t ^ 4 ≤ 1 / 2000 * 6.6 ^ 4 := by gcongr
      norm_num at this; linarith
    have hqt : 1 ≤ q * t ^ 2 := by
      by_contra hc; push Not at hc
      have h0 : 0 ≤ q * t ^ 2 := by positivity
      have : b * t ^ 4 = (q * t ^ 2) ^ 2 := by rw [qq]; ring
      rw [this] at h; nlinarith
    -- the Gaussian part goes into the fourth term
    have g1 : √(1 / 6) * (t ^ 3 * exp (-(9 / 20 * t ^ 2))) ≤ t * (q * (0.0685 * tp 4 (1 / 3) 0 t)) := by
      rw [tp_of_lt ht]
      have a1 : exp (-(9 / 20 * t ^ 2)) = exp (-(1 / 3 * t ^ 2)) * exp (-(7 / 60 * t ^ 2)) := by rw [← exp_add]; congr 1; ring
      have a2 : exp (-(7 / 60 * t ^ 2)) ≤ 0.1645 := by
        have b1 : 6.6 ^ 2 ≤ t ^ 2 := by gcongr
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        refine le_trans ?_ (add_one_le_exp (7 / 60 * t ^ 2)); norm_num at b1 ⊢; linarith
      set e := exp (-(1 / 3 * t ^ 2))
      have e0 : 0 < e := exp_pos _
      rw [a1]
      calc _ ≤ 0.40825 * (t ^ 3 * (e * 0.1645)) := by gcongr; exact s6
        _ ≤ 0.0685 * (t ^ 3 * e) * 1 := by have : 0 < t ^ 3 * e := by positivity
                                           linarith
        _ ≤ 0.0685 * (t ^ 3 * e) * (q * t ^ 2) := by gcongr
        _ = _ := by ring
    have key : √(Er 1 v (TF b) t) ≤ t * (q * (31.63 * (tp 1 0.216 6.6 t + tp 1 0.06165 20 t))) + √(1 / 6) * (t ^ 3 * exp (-(9 / 20 * t ^ 2))) := by
      rcases le_or_gt (TF b) t with ho | ho
      · exact (er_out hv hT ho).trans (le_add_of_nonneg_left (by positivity))
      · refine (er_two hv (TF b) ht.le).trans (add_le_add ?_ le_rfl)
        have a1 := sqrt_le_sqrt (prod_F v t)
        have a2 : √(1000 * exp (-(9 / 10 * damp 1 v t))) ≤ 31.63 * exp (0 * t ^ 2 - 0.45 * damp 1 v t) := by
          refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, ← exp_natCast_mul]
          refine mul_le_mul (by norm_num) (exp_le_exp.2 (le_of_eq (by push_cast; ring))) (exp_pos _).le (by norm_num)
        have a3 := exp_damp_le hv hB hb ht ho 1 (κ := 0.45) (s := 0) (L := 6.6) (c1 := 0.216) (c2 := 0.06165) (by norm_num) t66 (by norm_num) (by norm_num)
        rw [pow_one] at a3
        set X := exp (0 * t ^ 2 - 0.45 * damp 1 v t)
        have X0 : 0 < X := exp_pos _
        calc _ ≤ 1 * (31.63 * X) := mul_le_mul (psi_le_one _) (a1.trans a2) (sqrt_nonneg _) zero_le_one
          _ ≤ (q * t ^ 2) * (31.63 * X) := by gcongr
          _ = t * (q * (31.63 * (t * X))) := by ring
          _ ≤ _ := by gcongr
    refine key.trans ((add_le_add le_rfl g1).trans ?_)
    rw [Bf]
    have h5 : 0 ≤ t * (q * (1 / 80 * tp 4 0.45 0 t + 0.4083 * tp 3 0.45 0 t + 0.0031 * tp 6 (1 / 3) 0 t)) := by positivity
    linarith

end
end Halfspace.Erasure.OP

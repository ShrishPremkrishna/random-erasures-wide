import Common.NormF.Int

/-! # The case F: the majorant mean -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-- The excess of the integrand, divided by `b`. -/
def Mf (t : ℝ) : ℝ := 1089 / 800 * tp 0 (1 / 2) 0 t + 1 / 3 * tp 2 (1 / 2) 0 t + tp 2 (1 / 2) 6.6 t + (tp 2 0.48 6.6 t + tp 2 0.137 20 t)

theorem Mf_int : IntegrableOn Mf (Set.Ioi 0) ∧ 2 / π * ∫ t in Set.Ioi (0 : ℝ), Mf t ≤ 1.36 := by
  have h : HI Mf _ := (((HI_tp 0 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (1089 / 800)).add ((HI_tp 2 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (1 / 3))).add
    (HI_tp 2 (c := 1 / 2) (L := 6.6) (by norm_num) (by norm_num)) |>.add ((HI_tp 2 (c := 0.48) (L := 6.6) (by norm_num) (by norm_num)).add (HI_tp 2 (c := 0.137) (L := 20) (by norm_num) (by norm_num)))
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have a0 : TI 0 (1 / 2) 0 ≤ 1.2534 := TI_zero_le (by norm_num) (by norm_num) (by norm_num)
  have a2 := TI_step0 0 (c := 1 / 2) (by norm_num)
  -- the tails
  have tail : ∀ {c L r : ℝ}, 0 < c → 0 < L → exp (-(c * L ^ 2)) ≤ r → TI 2 c L ≤ L * r / (2 * c) + 1 / (2 * c) * (r / (2 * c) / L) := fun {c L r} hc hL h => by
    have h1 := TI_succ 0 hc hL
    have h2 := TI_one_le hc h
    rw [TI_step 0 hc]
    have h3 : TI 0 c L ≤ r / (2 * c) / L := h1.trans (by gcongr)
    norm_num
    have h4 : c⁻¹ * (1 / 2) * TI 0 c L ≤ c⁻¹ * (1 / 2) * (r / (2 * c) / L) := by gcongr
    have h5 : L * exp (-(c * L ^ 2)) / (2 * c) ≤ L * r / (2 * c) := by gcongr
    exact add_le_add h5 h4
  have c1 := tail (c := 1 / 2) (L := 6.6) (r := 0.0001) (by norm_num) (by norm_num) (exp_neg_le 64 (x := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have c2 := tail (c := 0.48) (L := 6.6) (r := 0.0001) (by norm_num) (by norm_num) (exp_neg_le 64 (x := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have c3 := tail (c := 0.137) (L := 20) (r := 0.00001) (by norm_num) (by norm_num) (exp_neg_le 64 (x := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num at a0 a2 c1 c2 c3 ⊢
  refine (mul_le_mul K_le (?_ : _ ≤ (2.13 : ℝ)) ?_ (by norm_num)).trans (by norm_num)
  · linarith
  · have := TI_nonneg 0 (c := 1 / 2) (L := 0) le_rfl
    have := TI_nonneg 2 (c := 1 / 2) (L := 0) le_rfl
    have := TI_nonneg 2 (c := 1 / 2) (L := 33 / 5) (by norm_num)
    have := TI_nonneg 2 (c := 12 / 25) (L := 33 / 5) (by norm_num)
    have := TI_nonneg 2 (c := 137 / 1000) (L := 20) (by norm_num)
    positivity

theorem M0_F (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) (hb : B4 v ≤ 1 / 2000) : M0 1 v (TF (B4 v)) ≤ k0 + 1.36 * B4 v := by
  have hT := TF_pos hB
  set b := B4 v with hbd
  have hi := Mf_int
  have key := setIntegral_mono_on (μ := volume) (mean_integrable (p := 1) hT v) (one_sub_gauss_integrable.add (hi.1.const_mul b)) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    simp only [Pi.add_apply]
    set e := exp (-t ^ 2 / 2) with he
    have e0 : 0 < e := exp_pos _
    set ψ := psi (t / TF b)
    have ψ0 : 0 ≤ ψ := psi_nonneg _
    have ψ1 : ψ ≤ 1 := psi_le_one _
    have p1 := tp_nonneg 2 (1 / 2) 6.6 ht.le
    have p2 := tp_nonneg 2 0.48 6.6 ht.le
    have p3 := tp_nonneg 2 0.137 20 ht.le
    have he2 : exp (-(1 / 2 * t ^ 2)) = e := by rw [he]; congr 1; ring
    -- the majorant
    have h1 : (1 - ψ) * e ≤ 1089 / 800 * (b * t ^ 2) * e := by
      gcongr
      refine (one_sub_psi _).trans (le_of_eq ?_)
      have := TF_sq hB
      have hT2 : 0 < TF b ^ 2 := by positivity
      rw [div_pow, div_eq_iff two_ne_zero, mul_div_assoc', div_eq_iff hT2.ne']
      calc π ^ 2 * t ^ 2 = 1089 / 400 * (400 / 1089 * π ^ 2) * t ^ 2 := by ring
        _ = _ := by rw [← this]; ring
    -- the product
    have h2 : ψ * (e - phi 1 v t) ≤ t ^ 2 * (b * (1 / 3 * (t ^ 2 * e) + tp 2 (1 / 2) 6.6 t + (tp 2 0.48 6.6 t + tp 2 0.137 20 t))) := by
      rcases le_or_gt (b * t ^ 4) 1 with h | h
      · have hx : ∀ i, |t * v i| ≤ π / 2 := fun i => by
          have h4 : (t * v i) ^ 4 ≤ 1 := by
            refine le_trans ?_ h
            rw [mul_pow, mul_comm]; gcongr
            exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
          have h5 : (t * v i) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t * v i)]
          rw [← sq_abs, sq_le_one_iff₀ (abs_nonneg _)] at h5
          linarith [pi_gt_three]
        have h3 := Analytic.prod_near hv hx
        have h4 : e - phi 1 v t ≤ e * (t ^ 4 / 3 * b) := by
          refine (le_abs_self _).trans (le_trans (le_of_eq ?_) h3)
          rw [phi]; simp only [ph_one, he]
        have h5 : 0 ≤ e * (t ^ 4 / 3 * b) := by positivity
        have h6 : ψ * (e - phi 1 v t) ≤ e * (t ^ 4 / 3 * b) := (mul_le_mul_of_nonneg_left h4 ψ0).trans (mul_le_of_le_one_left h5 ψ1)
        have h7 : 0 ≤ t ^ 2 * (b * (tp 2 (1 / 2) 6.6 t + (tp 2 0.48 6.6 t + tp 2 0.137 20 t))) := by positivity
        linarith
      · have t66 : 6.6 < t := by
          by_contra hc; push Not at hc
          have : b * t ^ 4 ≤ 1 / 2000 * 6.6 ^ 4 := by gcongr
          norm_num at this; linarith
        rcases le_or_gt (TF b) t with ho | ho
        · have : ψ = 0 := psi_out (by rw [abs_of_nonneg (by positivity)]; exact (one_le_div hT).2 ho)
          rw [this, zero_mul]; positivity
        · have a3 := exp_damp_le hv hB hb ht ho 2 (κ := 1) (s := 0) (L := 6.6) (c1 := 0.48) (c2 := 0.137) (by norm_num) t66 (by norm_num) (by norm_num)
          have a4 := phi_abs_le v 1 t
          rw [zero_mul, zero_sub, one_mul] at a3
          have a5 : e - phi 1 v t ≤ e + exp (-damp 1 v t) := by linarith [neg_abs_le (phi 1 v t)]
          have a6 : 0 < e + exp (-damp 1 v t) := by positivity
          have a7 : ψ * (e - phi 1 v t) ≤ e + exp (-damp 1 v t) := (mul_le_mul_of_nonneg_left a5 ψ0).trans (mul_le_of_le_one_left a6.le ψ1)
          have a8 : tp 2 (1 / 2) 6.6 t = t ^ 2 * e := by rw [tp_of_lt t66, he2]
          rw [a8]
          calc _ ≤ 1 * (e + exp (-damp 1 v t)) := by rw [one_mul]; exact a7
            _ ≤ b * t ^ 4 * (e + exp (-damp 1 v t)) := by gcongr
            _ = t ^ 2 * (b * (t ^ 2 * e + t ^ 2 * exp (-damp 1 v t))) := by ring
            _ ≤ t ^ 2 * (b * (1 / 3 * (t ^ 2 * e) + t ^ 2 * e + (tp 2 0.48 6.6 t + tp 2 0.137 20 t))) := by
              gcongr; linarith [mul_pos t2 e0]
    rw [Mf, tp_of_lt ht, tp_of_lt ht, he2, pow_zero, one_mul]
    rw [div_le_iff₀ t2, add_mul, div_mul_cancel₀ _ t2.ne']
    linarith
  have e7 := integral_add (one_sub_gauss_integrable) (hi.1.const_mul b)
  simp only [Pi.add_apply] at key e7
  rw [e7, integral_const_mul] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  have h9 := mul_le_mul_of_nonneg_left hi.2 hB.le
  rw [M0, k0_eq_int]
  refine h8.trans ?_
  rw [mul_add]; linarith

end
end Halfspace.Erasure.OP

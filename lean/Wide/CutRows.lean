import Wide.Cut

/-! # `Cut` for the two rows -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem qn_cos_small (hv : ∑ i, v i ^ 2 = 1) (h0 : 0 ≤ p / (1 - p)) (h1 : p / (1 - p) ≤ 0.0527) :
    |Ex fun x => qn p (lin v x) * cos (LB v * lin v x)| ≤ 2.5 * exp (-(0.047 * LB v ^ 2)) := by
  set L := LB v
  set a := p / (1 - p)
  have e : (Ex fun x => qn p (lin v x) * cos (L * lin v x)) =
      cosP v L - ∫ r in (0 : ℝ)..1, Ex fun x => exp (-(√a * r * lin v x) ^ 2 / 2) * cos (L * lin v x) := by
    have e1 : ∀ x : Cube n, qn p (lin v x) * cos (L * lin v x) = cos (L * lin v x) - ∫ r in (0 : ℝ)..1, exp (-(√a * r * lin v x) ^ 2 / 2) * cos (L * lin v x) := fun x => by
      rw [intervalIntegral.integral_mul_const, qn]
      have : ∫ r in (0 : ℝ)..1, exp (-(√a * r * lin v x) ^ 2 / 2) = ∫ r in (0 : ℝ)..1, exp (-(p / (1 - p) * r ^ 2 * lin v x ^ 2 / 2)) :=
        intervalIntegral.integral_congr fun r _ => by
          rw [mul_pow, mul_pow, sq_sqrt h0, neg_div]
      rw [this]; ring
    simp only [e1]
    rw [Ex_sub, cosP_mean]; congr 1
    simp only [Ex]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
    exact fun x _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have b1 : |cosP v L| ≤ exp (-(0.047 * L ^ 2)) := by
    have := cosP_shift hv (η := 0) (by norm_num) 0
    norm_num at this ⊢; exact this
  have b2 : ‖∫ r in (0 : ℝ)..1, Ex fun x => exp (-(√a * r * lin v x) ^ 2 / 2) * cos (L * lin v x)‖ ≤ 1.5 * exp (-(0.047 * L ^ 2)) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
      rw [Set.uIoc_of_le zero_le_one] at hr
      rw [Real.norm_eq_abs]
      refine gauss_cos_small hv ?_
      rw [mul_pow, sq_sqrt h0]
      exact (mul_le_of_le_one_right h0 (pow_le_one₀ hr.1.le hr.2)).trans h1
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at b2
  rw [e]; exact (abs_sub _ _).trans (by linarith)

theorem Ex_abs_le (hv : ∑ i, v i ^ 2 = 1) : (Ex fun x => |lin v x|) ≤ 1 := by
  have h : (Ex fun x => |lin v x|) ≤ Ex fun x => 1 / 2 + 1 / 2 * lin v x ^ 2 := Ex_mono fun x => by
    nlinarith [sq_nonneg (|lin v x| - 1), sq_abs (lin v x)]
  refine h.trans (le_of_eq ?_)
  have c : (Ex fun _ : Cube n => (1 / 2 : ℝ)) = 1 / 2 := by simp [Ex]
  rw [Ex_add, Ex_mul_left, Ex_sq, dot_self_eq, hv, c]; norm_num

/-- The error for one direction. -/
theorem cut_le (hv : ∑ i, v i ^ 2 = 1) (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hB : B4 v ≤ 0.009) :
    (Ex fun x => sL (LB v) (lin v x) * rn p (lin v x) - |rn p (lin v x)|) ≤ 2 / π * (p / (1 - p) / 8.67 + 0.000556) * B4 v := by
  have hB0 := B4_pos' hv
  obtain ⟨hL, hBL, _⟩ := LB_sq hB0
  have q0 : 0 < 1 - p := by linarith
  have a0 : 0 ≤ p / (1 - p) := div_nonneg hp.le q0.le
  have a1 : p / (1 - p) ≤ 0.0527 := by rw [div_le_iff₀ q0]; linarith
  have small := qn_cos_small hv a0 a1
  set L := LB v
  set a := p / (1 - p)
  have L1 : 1 ≤ L := by
    by_contra h; push Not at h
    have : L ^ 2 ≤ 1 := pow_le_one₀ hL.le h.le
    nlinarith
  have eE : exp (-(0.047 * L ^ 2)) ≤ B4 v / 0.009 * 0.000002 := by
    have h := exp_inv (a := 0.13583) (b := B4 v) (b₁ := 0.009) (E := 0.000002) 1 hB0 hB (by norm_num) (exp_neg_le 64 (x := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [pow_one] at h
    rwa [show 0.047 * L ^ 2 = 0.13583 / B4 v by rw [eq_div_iff hB0.ne']; linarith]
  have pt : ∀ u : ℝ, sL L u * rn p u - |rn p u| ≤ 2 / π * (a / (3 * L ^ 2)) * |u| - 2 / π / L * (qn p u * cos (L * u)) := fun u => by
    obtain ⟨b1, b2⟩ := qn_bound a0 u
    have e : sL L u * rn p u - |rn p u| = qn p u * (u * sL L u - |u|) := by rw [rn_eq, abs_mul, abs_of_nonneg b1]; ring
    rw [e, sL_sub hL]
    have key : qn p u * (∫ t in Set.Ioi L, cos (t * u) / t ^ 2) ≤ a / (3 * L ^ 2) * |u| := by
      rcases eq_or_ne u 0 with h | h
      · have : qn p u = 0 := le_antisymm (b2.trans (by rw [h]; simp)) b1
        rw [this, h]; simp
      · have hu := abs_pos.2 h
        have c := cos_tail hL h
        calc _ ≤ a * u ^ 2 / 6 * (2 / (|u| * L ^ 2)) := by
              exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c) b1).trans (mul_le_mul_of_nonneg_right b2 (by positivity))
          _ = _ := by rw [← sq_abs u]; field_simp; ring
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
    refine le_trans (le_of_eq ?_) (sub_le_sub_right (this.trans_eq (mul_assoc _ _ _).symm) _); ring
  refine (Ex_mono fun x => pt (lin v x)).trans ?_
  rw [Ex_sub, Ex_mul_left, Ex_mul_left]
  have h1 := Ex_abs_le hv
  have h2 := (abs_le.1 small).1
  have e1 : a / (3 * L ^ 2) = a / 8.67 * B4 v := by
    rw [show (8.67 : ℝ) = 3 * (B4 v * L ^ 2) by rw [hBL]; norm_num]; field_simp
  have h3 : 2 / π / L * -(Ex fun x => qn p (lin v x) * cos (L * lin v x)) ≤ 2 / π * (0.000556 * B4 v) := by
    have h4 : -(Ex fun x => qn p (lin v x) * cos (L * lin v x)) ≤ 0.000556 * B4 v := by
      have e3 : B4 v / 0.009 * 0.000002 = 1 / 4500 * B4 v := by ring
      rw [e3] at eE; linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) L1) (by positivity)
  have h5 : 2 / π * (a / (3 * L ^ 2)) * (Ex fun x => |lin v x|) ≤ 2 / π * (a / (3 * L ^ 2)) := mul_le_of_le_one_right (by positivity) h1
  rw [e1] at h5 ⊢
  linarith

theorem cut_of {c : Consts} (hp0 : c.p0 ≤ 1 / 20) (hm : 0 ≤ c.cm) (hb : c.bn * c.p0 ≤ 0.009) (hbn : 0 ≤ c.bn)
    (h : c.cm * (0.6367 * (c.p0 / (1 - c.p0) / 8.67 + 0.000556) * c.p0) ≤ c.c12) : Cut c := by
  intro n v p hp hpc hd hB
  have b0 := B4_nonneg v
  have e : B4 v = B4 v / p * p := by field_simp
  have hB' : B4 v ≤ 0.009 := by
    rw [e]; exact (mul_le_mul hB hpc hp.le hbn).trans hb
  have h1 := cut_le hd.unit hp (hpc.trans hp0) hB'
  have q1 : 0 < 1 - c.p0 := by linarith
  have q2 : 0 < c.p0 := hp.trans_le hpc
  have h2 : p / (1 - p) ≤ c.p0 / (1 - c.p0) := by gcongr
  have a0 : 0 ≤ p / (1 - p) := div_nonneg hp.le (by linarith)
  have q := div_nonneg b0 hp.le
  refine (mul_le_mul_of_nonneg_left h1 hm).trans ?_
  calc _ ≤ c.cm * (0.6367 * (c.p0 / (1 - c.p0) / 8.67 + 0.000556) * (B4 v / p * c.p0)) := by
        have h3 : B4 v ≤ B4 v / p * c.p0 := by nth_rw 1 [e]; gcongr
        have h4 := K_le
        gcongr
    _ = c.cm * (0.6367 * (c.p0 / (1 - c.p0) / 8.67 + 0.000556) * c.p0) * (B4 v / p) := by ring
    _ ≤ _ := by gcongr

theorem cutO : Cut rowO := cut_of (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO])
theorem cutB : Cut rowB := cut_of (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB])

end
end Halfspace.Erasure.Wide

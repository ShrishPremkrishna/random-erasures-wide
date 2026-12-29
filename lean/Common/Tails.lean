import Common.CaseQ
import Common.Pieces

/-! # The majorant mean, and closed bounds for Gaussian tails -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The majorant mean, when the characteristic function is at least the Gaussian one. -/
theorem M0_le {v : Fin n → ℝ} {T : ℝ} (hT : 0 < T) (h : ∀ t, exp (-t ^ 2 / 2) ≤ phi p v t) : M0 p v T ≤ k0 * (1 + π ^ 2 / (2 * T ^ 2)) := by
  have i1 := one_sub_gauss_integrable
  have i2 := gauss_integrable.integrableOn (s := Set.Ioi 0)
  have key := setIntegral_mono_on (mean_integrable (p := p) hT v) (i1.add (i2.const_mul (π ^ 2 / (2 * T ^ 2)))) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h0 := psi_nonneg (t / T)
    have h1 := mul_le_mul_of_nonneg_left (h t) h0
    have h2 := mul_le_mul_of_nonneg_right (one_sub_psi (t / T)) (exp_pos (-t ^ 2 / 2)).le
    have h3 : π ^ 2 * (t / T) ^ 2 / 2 * exp (-t ^ 2 / 2) = π ^ 2 / (2 * T ^ 2) * exp (-t ^ 2 / 2) * t ^ 2 := by field_simp
    simp only [Pi.add_apply]
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  have e := integral_add i1 (i2.const_mul (π ^ 2 / (2 * T ^ 2)))
  simp only [Pi.add_apply] at key e
  rw [e, integral_const_mul, gauss_int_Ioi] at key
  have hk : 2 / π * √(π / 2) = k0 := by rw [k0_eq_int, one_sub_gauss_int]
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  rw [mul_add, ← k0_eq_int] at h8
  rw [M0]; refine h8.trans (le_of_eq ?_)
  rw [mul_add, mul_one, mul_left_comm, hk, mul_comm k0]

/-- The mean of the absolute value is at most the majorant mean. -/
theorem mean_le_M0 (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) {T : ℝ} (hT : 0 < T) : (EQ p fun I x => |zq p v I x|) ≤ M0 p v T := by
  have h := lemma1 hp hp1 v (fun _ => 0) hT (g := fun _ => 0) continuous_const (fun t _ => by simp [Jc]) 0
  simpa using h

/-! ## Numbers -/

theorem TI0_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (h : 3.1416 ≤ c * (2 * r) ^ 2) : TI 0 c 0 ≤ r := by
  have h1 : √(π / c) ≤ 2 * r := by
    rw [sqrt_le_left (by positivity), div_le_iff₀ hc]; linarith [pi_lt_d4]
  rw [TI_zero]; linarith

/-- The tail of order 0. -/
theorem TI0_tail {c L r : ℝ} (hc : 0 < c) (hL : 0 < L) (h : exp (-(c * L ^ 2)) ≤ r) : TI 0 c L ≤ r / (2 * c) / L := by
  refine (TI_succ 0 hc hL).trans ?_
  rw [TI_one hc]; gcongr

theorem TI_four {c : ℝ} (hc : 0 < c) (L : ℝ) :
    TI 4 c L = L ^ 3 * exp (-(c * L ^ 2)) / (2 * c) + 3 / (2 * c) * (L * exp (-(c * L ^ 2)) / (2 * c) + 1 / (2 * c) * TI 0 c L) := by
  have h1 := TI_step 2 hc L
  have h2 := TI_step 0 hc L
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h1
  rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, zero_add, zero_add, pow_one] at h2
  rw [← h2]; exact h1

theorem TI_six {c : ℝ} (hc : 0 < c) (L : ℝ) : TI 6 c L = L ^ 5 * exp (-(c * L ^ 2)) / (2 * c) + 5 / (2 * c) * TI 4 c L := by
  have h1 := TI_step 4 hc L
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at h1
  exact h1

/-- The tail of order 4. -/
theorem TI4_tail {c L r : ℝ} (hc : 0 < c) (hL : 0 < L) (h : exp (-(c * L ^ 2)) ≤ r) :
    TI 4 c L ≤ r * (L ^ 3 / (2 * c) + 3 / (2 * c) * (L / (2 * c) + 1 / (2 * c) * (1 / (2 * c) / L))) := by
  have h0 := TI0_tail hc hL h
  rw [TI_four hc]
  calc _ ≤ L ^ 3 * r / (2 * c) + 3 / (2 * c) * (L * r / (2 * c) + 1 / (2 * c) * (r / (2 * c) / L)) := by gcongr
    _ = _ := by ring

/-- The tail of order 6. -/
theorem TI6_tail {c L r : ℝ} (hc : 0 < c) (hL : 0 < L) (h : exp (-(c * L ^ 2)) ≤ r) :
    TI 6 c L ≤ r * (L ^ 5 / (2 * c) + 5 / (2 * c) * (L ^ 3 / (2 * c) + 3 / (2 * c) * (L / (2 * c) + 1 / (2 * c) * (1 / (2 * c) / L)))) := by
  have h0 := TI4_tail hc hL h
  rw [TI_six hc]
  calc _ ≤ L ^ 5 * r / (2 * c) + 5 / (2 * c) * (r * (L ^ 3 / (2 * c) + 3 / (2 * c) * (L / (2 * c) + 1 / (2 * c) * (1 / (2 * c) / L)))) := by gcongr
    _ = _ := by ring

theorem TI4_full {c r : ℝ} (hc : 0 < c) (h : TI 0 c 0 ≤ r) : TI 4 c 0 ≤ 3 / (2 * c) * (1 / (2 * c) * r) := by
  have e : TI 4 c 0 = 3 / (2 * c) * (1 / (2 * c) * TI 0 c 0) := by rw [TI_four hc]; ring
  rw [e]; gcongr

theorem TI6_full {c r : ℝ} (hc : 0 < c) (h : TI 0 c 0 ≤ r) : TI 6 c 0 ≤ 5 / (2 * c) * (3 / (2 * c) * (1 / (2 * c) * r)) := by
  have h4 := TI4_full hc h
  have e : TI 6 c 0 = 5 / (2 * c) * TI 4 c 0 := by rw [TI_six hc]; ring
  rw [e]; gcongr

theorem TI3_full {c : ℝ} (hc : 0 < c) : TI 3 c 0 = 1 / (2 * c) * (1 / c) := by
  rw [TI_step 1 hc, TI_one hc]; norm_num; field_simp

end
end Halfspace.Erasure.OP

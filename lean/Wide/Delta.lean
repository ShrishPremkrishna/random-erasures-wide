import Wide.Interfaces
import Common.NormF.Coord
import Common.NormF.Int

/-! # The surplus `δ` as an integral, the characteristic function of `U`, and an inequality for small exponentials -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem one_sub_phi_int (p : ℝ) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 - phi p v t) / t ^ 2) (Set.Ioi 0) ∧
    (EQ p fun I x => |zq p v I x|) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - phi p v t) / t ^ 2 := by
  have h := EQ_integral (p := p) fun I (x : Cube n) => one_sub_cos_integrable (zq p v I x)
  have e : ∀ t, (EQ p fun I x => (1 - cos (t * zq p v I x)) / t ^ 2) = (1 - phi p v t) / t ^ 2 := fun t => by
    have : ∀ (I : Finset (Fin n)) (x : Cube n), (1 - cos (t * zq p v I x)) / t ^ 2 = 1 / t ^ 2 - 1 / t ^ 2 * cos (t * zq p v I x) := fun I x => by ring
    rw [EQ_congr this, EQ_sub, EQ_const, EQ_mul_left, ← phi_eq]; ring
  simp only [e] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2, ← EQ_mul_left]; exact EQ_congr fun I x => abs_eq_int _

/-- `δ = K ∫ (φ_T - N) / t²`. -/
theorem del_int (p : ℝ) (v : Fin n → ℝ) : IntegrableOn (fun t => (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) (Set.Ioi 0) ∧
    del p v = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2 := by
  obtain ⟨i1, h1⟩ := one_sub_phi_int p v
  have i0 := one_sub_gauss_integrable
  have e : ∀ t : ℝ, (1 - exp (-t ^ 2 / 2)) / t ^ 2 - (1 - phi p v t) / t ^ 2 = (phi p v t - exp (-t ^ 2 / 2)) / t ^ 2 := fun t => by ring
  have i2 := i0.sub i1
  have h2 := integral_sub i0 i1
  simp only [e] at h2
  refine ⟨i2.congr_fun (fun t _ => e t) measurableSet_Ioi, ?_⟩
  rw [h2, del, h1, mul_sub, ← k0_eq_int]

theorem cosP_eq (v : Fin n → ℝ) (t : ℝ) : cosP v t = phi 1 v t := by simp only [cosP, phi, ph_one]

theorem cosP_mean (v : Fin n → ℝ) (t : ℝ) : (Ex fun x => cos (t * lin v x)) = cosP v t := by
  have h := Ex_cos (fun i => t * v i) 0
  simp only [add_zero, cos_zero, one_mul] at h
  rw [cosP, ← h]; exact Ex_congr fun x => by rw [lin, lin, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring

/-- The damping on the cube. -/
theorem cosP_le {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : |cosP v t| ≤ exp (-(t ^ 2 / 2 - B4 v * t ^ 4 / 10)) := by
  rw [cosP_eq]; exact (phi_abs_le v 1 t).trans (exp_le_exp.2 (by linarith [damp_F hv t]))

/-- `e^(-a/b) ≤ (b / b₁)^m e^(-a/b₁)`. -/
theorem exp_inv {a b b₁ E : ℝ} (m : ℕ) (hb : 0 < b) (hb1 : b ≤ b₁) (h : m * b₁ ≤ a) (hE : exp (-(a / b₁)) ≤ E) : exp (-(a / b)) ≤ (b / b₁) ^ m * E := by
  have h1 : 0 < b₁ := hb.trans_le hb1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by positivity))
  have h2 : (b₁ / b) ^ m ≤ exp (m * (b₁ / b - 1)) := by
    rw [exp_natCast_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (b₁ / b - 1)]) m
  have h3 : m * (b₁ / b - 1) ≤ a / b - a / b₁ := by
    have h4 : a / b - a / b₁ = a / b₁ * (b₁ / b - 1) := by field_simp
    rw [h4]; refine mul_le_mul_of_nonneg_right ?_ (by rw [sub_nonneg, le_div_iff₀ hb]; linarith)
    rwa [le_div_iff₀ h1]
  have h5 := h2.trans (exp_le_exp.2 h3)
  have e1 : (b / b₁) ^ m = ((b₁ / b) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
  rw [e1, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc _ ≤ exp (-(a / b)) * exp (a / b - a / b₁) := mul_le_mul_of_nonneg_left h5 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- `L² = 2.89 / B`. -/
theorem LB_sq {v : Fin n → ℝ} (hB : 0 < B4 v) : 0 < LB v ∧ B4 v * LB v ^ 2 = 2.89 ∧ 1 / LB v = √(B4 v) / 1.7 := by
  have h := sqrt_pos.2 hB
  refine ⟨by unfold LB; positivity, ?_, by rw [LB, one_div_div]⟩
  rw [LB, div_pow, sq_sqrt hB.le]; field_simp; norm_num

theorem B4_pos' {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v := by
  refine lt_of_le_of_ne (B4_nonneg v) fun h0 => ?_
  have := B4_pos hv; rw [← h0, mul_zero] at this; linarith

end
end Halfspace.Erasure.Wide

import Wide.PertT
import Wide.Delta
import Common.NormF.Final

/-! # The perturbation on the cube at one frequency: low frequencies from `freqT`, and a bound for the high ones -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p θ : ℝ}

theorem EQ_one (F : Finset (Fin n) → Cube n → ℝ) : EQ 1 F = Ex (F univ) := by rw [EQ, EI_one_eq]

theorem YS_one (S : Finset (Fin n)) (x : Cube n) : YS 1 S univ x = walsh S x := by simp [YS, Yv, walsh]

/-- The polynomial with its coefficients. -/
theorem Po_one (P : Cube n → ℝ) (x : Cube n) : Po 1 (coeff P) univ x = P x := by
  conv_rhs => rw [← synth_coeff P]
  rw [Po, synth]; exact sum_congr rfl fun S _ => by rw [YS_one]

/-- `P` with the set `R` withheld. -/
def PR (θ : ℝ) (P : Cube n → ℝ) (R : Finset (Fin n)) (x : Cube n) : ℝ := Po 1 (keepT θ (coeff P) R) univ x

theorem PR_mean (h1 : θ < 1) (P : Cube n → ℝ) (x : Cube n) : EI θ (fun R => PR θ P R x) = P x := by
  rw [← Po_one P x]; simp only [PR, Po]
  rw [EI_sum]; exact sum_congr rfl fun S _ => by rw [EI_mul_right, EI_keepT h1]

/-- The mean of the cosine over the withheld sets. -/
def CR (θ : ℝ) (v : Fin n → ℝ) (P : Cube n → ℝ) (δ t : ℝ) : ℝ := EI θ fun R => Ex fun x => cos (t * (lin v x + δ * PR θ P R x))

theorem CR_low (h0 : 0 ≤ θ) (h1 : θ < 1) (v : Fin n → ℝ) (P : Cube n → ℝ) (δ t : ℝ) :
    cosP v t - t * δ * (Ex fun x => P x * sin (t * lin v x)) - t ^ 2 * δ ^ 2 / 2 * JcT θ 1 v (coeff P) t ≤ CR θ v P δ t := by
  have h := freqT h0 h1 one_pos le_rfl v (coeff P) δ t
  simp only [EQ_one, zq_one, Po_one] at h
  rw [cosP_eq]; exact h

theorem CR_high (h0 : 0 ≤ θ) (h1 : θ < 1) (v : Fin n → ℝ) (P : Cube n → ℝ) (δ t : ℝ) :
    -∏ i, (1 - (1 - |cos (t * v i)|) * θ) ≤ CR θ v P δ t := by
  have hz : ∀ I x, t * zq 1 v I x = ∑ j, t * v j * Yv 1 I x j := fun I x => by
    rw [zq_eq, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have one : ∀ R : Finset (Fin n), -∏ i ∈ R, |cos (t * v i)| ≤ Ex fun x => cos (t * (lin v x + δ * PR θ P R x)) := fun R => by
    set c := coeff P
    set W : Finset (Fin n) → Cube n → ℝ := fun I x => t * δ * Po 1 (keepT θ c R) I x with hW
    have free : ∀ i ∈ R, Free i W := fun i hi => by
      have h1 : ∀ S, Free i fun I x => keepT θ c R S * YS 1 S I x := fun S => by
        by_cases h : Disjoint S R
        · have hS : i ∉ S := fun h' => disjoint_left.1 h h' hi
          exact ⟨fun I x => congrArg (keepT θ c R S * ·) ((free_YS (p := 1) hS).1 I x), fun I x => congrArg (keepT θ c R S * ·) ((free_YS (p := 1) hS).2 I x)⟩
        · simp only [keepT, ite_eq_right h, zero_mul]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact ⟨fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).1 I x], fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).2 I x]⟩
    have e1 := EQ_coords (p := 1) (fun j => t * v j) (fun β w => cos (β + w)) (fun β s w => by
      simp only [show β + s + w = (β + w) + s by ring, show β - s + w = (β + w) - s by ring, cos_add _ s, cos_sub _ s]; ring) R free
    simp only [EQ_one] at e1
    have e2 : (Ex fun x => cos (∑ j, t * v j * Yv 1 univ x j + W univ x)) = Ex fun x => cos (t * (lin v x + δ * PR θ P R x)) :=
      Ex_congr fun x => by rw [← hz, zq_one, hW, PR]; congr 1; ring
    rw [e2] at e1; rw [e1]
    have e3 : |Ex fun x => cos (∑ j ∈ univ \ R, t * v j * Yv 1 univ x j + W univ x)| ≤ 1 :=
      (abs_Ex_le _).trans ((Ex_mono fun x => abs_cos_le_one _).trans (by simp [Ex]))
    simp only [ph_one]
    have e4 : |(∏ i ∈ R, cos (t * v i)) * Ex fun x => cos (∑ j ∈ univ \ R, t * v j * Yv 1 univ x j + W univ x)| ≤ ∏ i ∈ R, |cos (t * v i)| := by
      rw [abs_mul, abs_prod]; exact mul_le_of_le_one_right (prod_nonneg fun _ _ => abs_nonneg _) e3
    exact (abs_le.1 e4).1
  refine le_trans (le_of_eq ?_) (EI_mono h0 h1.le one)
  have h := EI_withheldT θ (fun i => |cos (t * v i)|) ∅
  simp only [disjoint_empty_left, ite_true, card_empty, pow_zero, one_mul, sdiff_empty] at h
  rw [← h]
  have := EI_mul_left (p := θ) (fun R => ∏ i ∈ R, |cos (t * v i)|) (-1)
  simp only [neg_mul, one_mul] at this; exact this.symm

/-- The product at high frequencies against the characteristic function of `T`. -/
theorem prod_le_phi (hp : 0 < p) (hp1 : p ≤ 1 / 20) (v : Fin n → ℝ) (t : ℝ) :
    ∏ i, (1 - (1 - |cos (t * v i)|) * (1 / 5)) ≤ phi p v (2 * √p * t) := by
  refine prod_le_prod₀ (fun i _ => by linarith [abs_nonneg (cos (t * v i))]) fun i _ => ?_
  have h1 := abs_cos_le_one (t * v i)
  have h2 := abs_nonneg (cos (t * v i))
  have e : 2 * √p * t * v i / √p = 2 * (t * v i) := by have := sqrt_pos.2 hp; field_simp
  rw [ph, e, cos_two_mul, ← sq_abs (cos (t * v i))]
  set a := |cos (t * v i)|
  have : p * (2 * (1 - a) * (1 + a)) ≤ 1 / 20 * (2 * (1 - a) * 2) := by gcongr; linarith
  linarith

end
end Halfspace.Erasure.Wide

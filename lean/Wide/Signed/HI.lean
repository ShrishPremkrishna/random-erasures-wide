import Erasure.Scalar.Poly
import Common.Gauss

/-! # Integrals over the half line together with their values; Gaussian moments -/
namespace Halfspace.Erasure.Wide
open Real MeasureTheory Halfspace.Erasure.Scalar OP
noncomputable section

/-- `f` is integrable over the positive half line with integral `x`. -/
def HI (f : ℝ → ℝ) (x : ℝ) : Prop := IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), f t = x

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem HI.add (h : HI f x) (h' : HI g y) : HI (fun t => f t + g t) (x + y) := ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
theorem HI.sub (h : HI f x) (h' : HI g y) : HI (fun t => f t - g t) (x - y) := ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩
theorem HI.mul (h : HI f x) (r : ℝ) : HI (fun t => r * f t) (r * x) := ⟨h.1.const_mul r, by rw [integral_const_mul, h.2]⟩
theorem HI.congr (h : HI f x) (e : ∀ t, 0 < t → f t = g t) : HI g x :=
  ⟨h.1.congr_fun (fun t ht => e t ht) measurableSet_Ioi, by
    have h3 : ∫ t in Set.Ioi (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), g t := setIntegral_congr_fun measurableSet_Ioi fun t ht => e t ht
    rw [← h3, h.2]⟩
theorem HI.le (h : HI f x) (h' : HI g y) (e : ∀ t, 0 < t → f t ≤ g t) : x ≤ y := by
  rw [← h.2, ← h'.2]; exact setIntegral_mono_on h.1 h'.1 measurableSet_Ioi fun t ht => e t ht

/-- The Gaussian moments. -/
def Mo (k : ℕ) (t : ℝ) : ℝ := t ^ k * exp (-t ^ 2 / 2)

theorem Mo0 : HI (Mo 0) √(π / 2) := ⟨mom_int 0, mom_zero⟩
theorem Mo1 : HI (Mo 1) 1 := by
  refine ⟨mom_int 1, ?_⟩
  have h := TI_one (c := 1 / 2) (by norm_num) 0
  norm_num at h
  rw [← h, TI]; congr 1; funext t; rw [Mo]; congr 2; ring
theorem Mo_step {k : ℕ} {x : ℝ} (h : HI (Mo k) x) : HI (Mo (k + 2)) ((k + 1) * x) := ⟨mom_int _, by rw [← h.2]; exact mom_step k⟩
theorem Mo2 : HI (Mo 2) √(π / 2) := by have := Mo_step Mo0; norm_num at this; simpa using this
theorem Mo4 : HI (Mo 4) (3 * √(π / 2)) := by have := Mo_step Mo2; push_cast at this; rwa [show (2 : ℝ) + 1 = 3 by norm_num] at this
theorem Mo6 : HI (Mo 6) (15 * √(π / 2)) := by have := Mo_step Mo4; push_cast at this; rwa [show ((4 : ℝ) + 1) * (3 * √(π / 2)) = 15 * √(π / 2) by ring] at this
theorem Mo8 : HI (Mo 8) (105 * √(π / 2)) := by have := Mo_step Mo6; push_cast at this; rwa [show ((6 : ℝ) + 1) * (15 * √(π / 2)) = 105 * √(π / 2) by ring] at this
theorem Mo3 : HI (Mo 3) 2 := by have := Mo_step Mo1; push_cast at this; rwa [show ((1 : ℝ) + 1) * 1 = 2 by norm_num] at this
theorem Mo5 : HI (Mo 5) 8 := by have := Mo_step Mo3; push_cast at this; rwa [show ((3 : ℝ) + 1) * 2 = 8 by norm_num] at this
theorem Mo7 : HI (Mo 7) 48 := by have := Mo_step Mo5; push_cast at this; rwa [show ((5 : ℝ) + 1) * 8 = 48 by norm_num] at this

theorem k0_half2 : 2 / π * √(π / 2) = k0 := k0_half

end
end Halfspace.Erasure.Wide

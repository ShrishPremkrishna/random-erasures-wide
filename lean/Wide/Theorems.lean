import Wide.Main
import Wide.Rows

/-! # The assembly from the steps; the statements are those of `ErasureStatement` -/
namespace ErasureStatement
open Halfspace.Erasure Halfspace.Erasure.Wide

/-- The steps for odd functions. -/
structure StepsO : Prop where
  meanA : Mean rO.sA rO.CA
  meanB : Mean rO.sB rO.CB
  all : Steps rowO
  perturb : ∀ s ∈ [O1, O2, O3], Perturb rowO s
  signed : ∀ s ∈ [O1, O2, O3], Signed rowO s

/-- The steps for functions of mean zero. -/
structure StepsB : Prop where
  meanA : Mean rB.sA rB.CA
  meanB : Mean rB.sB rB.CB
  all : Steps rowB
  perturb : ∀ s ∈ [B0, B1, B2, B3, B4'], Perturb rowB s
  signed : ∀ s ∈ [B0, B1, B2, B3, B4'], Signed rowB s
  levelTwo : ∀ s ∈ [B0, B1, B2, B3, B4'], LevelTwo rowB s

theorem oddFamily_wide (h : StepsO) : oddFamily (1 / 20) := by
  have t : ∀ s ∈ [O1, O2, O3], StageSteps rowO s := fun s hs => ⟨h.perturb s hs, h.signed s hs, levelTwo_odd rfl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> rfl)⟩
  exact oddFamily_of_core (core_of numO h.meanA h.meanB h.all (fun s hs => t s (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto)) (t O3 (by simp)))

theorem balancedFamily_wide (h : StepsB) : balancedFamily (1 / 50) := by
  have t : ∀ s ∈ [B0, B1, B2, B3, B4'], StageSteps rowB s := fun s hs => ⟨h.perturb s hs, h.signed s hs, h.levelTwo s hs⟩
  exact balancedFamily_of_core rfl (core_of numB h.meanA h.meanB h.all (fun s hs => t s (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto)) (t B4' (by simp)))

/-- Odd functions, `p ≤ .05`. -/
theorem oddMean_wide (h : StepsO) : oddMean (1 / 20) := oddMean_of (oddFamily_wide h)

/-- Functions of mean zero, `p ≤ .02`. -/
theorem balancedMean_wide (h : StepsB) : balancedMean (1 / 50) := balancedMean_of (balancedFamily_wide h)

/-- The conjecture for functions with the values `1` and `-1`, `p ≤ .02`. -/
theorem refinedNICD_wide (h : StepsB) : refinedNICD (1 / 50) := refinedNICD_of_balancedMean (balancedMean_wide h)

/-- All halfspaces for the correlations from `.9` to `1`. -/
theorem halfspaces_wide (h : StepsO) : halfspaceBound (9 / 10) := by
  have := halfspaceBound_of (oddFamily_wide h) (by norm_num)
  norm_num at this ⊢; exact this

end ErasureStatement

import Wide.Theorems
import Wide.PertRows
import Wide.Mean
import Wide.CutRows
import Wide.Signed.Rows
import Wide.StarFinal
import Wide.Resid
import Wide.Compare
import Wide.Cost
import Erasure.Final
import Erasure.Controls

/-! # All steps together: the two theorems without hypotheses -/
namespace ErasureStatement
open Halfspace.Erasure Halfspace.Erasure.Wide

theorem stepsO : StepsO where
  meanA := meanOA
  meanB := meanOB
  all := ⟨sparseO, costO, cutO, residualO (starO charO) compareO sparseO⟩
  perturb := by simpa using ⟨perturbO1, perturbO2, perturbO3⟩
  signed := by simpa using ⟨signed_O1, signed_O2, signed_O3⟩

theorem stepsB : StepsB where
  meanA := meanBA
  meanB := meanBB
  all := ⟨sparseB, costB, cutB, residualB (starB charB) compareB sparseB⟩
  perturb := by simpa using ⟨perturbB0, perturbB1, perturbB2, perturbB3, perturbB4'⟩
  signed := by simpa using ⟨signed_B0, signed_B1, signed_B2, signed_B3, signed_B4⟩
  levelTwo := by simpa using ⟨twoB0 charB, twoB1 charB, twoB2 charB, twoB3 charB, twoB4 charB⟩

/-- **Odd functions, `p ≤ .05`.** -/
theorem oddMean_twentieth : oddMean (1 / 20) := oddMean_wide stepsO

/-- Any predictions for functions of mean zero, `p ≤ .02`. -/
theorem balancedFamily_fiftieth : balancedFamily (1 / 50) := balancedFamily_wide stepsB

/-- **Functions of mean zero, `p ≤ .02`.** -/
theorem balancedMean_fiftieth : balancedMean (1 / 50) := balancedMean_wide stepsB

theorem refinedNICD_fiftieth : refinedNICD (1 / 50) := refinedNICD_wide stepsB

/-- **All halfspaces for the correlations from `.9` to `1`.** -/
theorem halfspaces_ninetenths : halfspaceBound (9 / 10) := halfspaces_wide stepsO

/-- A control: without the mean zero the statement is false. -/
theorem control_fiftieth : ¬ unbalancedMean (1 / 50) := not_unbalancedMean (by norm_num)

end ErasureStatement

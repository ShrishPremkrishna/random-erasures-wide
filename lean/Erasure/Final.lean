import Erasure.Halfspace
import Erasure.Controls
import Erasure.Scalar.All

/-! # The theorems. The statements are written with mathlib alone in `Statement.lean`. -/
namespace ErasureStatement
open Halfspace.Erasure

theorem inputs : Inputs := { Scalar.interfaces with levelTwo := Scalar.levelTwo }

/-- Functions of mean zero, arbitrary predictions, `p ≤ 1/40000`. -/
theorem balanced_family : balancedFamily (1 / 40000) := balancedFamily_of inputs

/-- Functions of mean zero: `Φ_p(f) < (2/π) arcsin √p` for `0 < p ≤ 1/40000`. -/
theorem balanced_mean : balancedMean (1 / 40000) := balancedMean_of balanced_family

/-- Conjecture 2 of Kamath, Kumar and Manurangsi for `0 < p ≤ 1/40000`, in every dimension. -/
theorem refined_NICD : refinedNICD (1 / 40000) := refinedNICD_of_balancedMean balanced_mean

/-- Odd functions, arbitrary predictions, `p ≤ 1/5000`. -/
theorem odd_family : oddFamily (1 / 5000) := oddFamily_of inputs

theorem odd_mean : oddMean (1 / 5000) := oddMean_of odd_family

/-- All halfspaces for correlations `1 - 1/2500 ≤ r < 1`. -/
theorem halfspaces : halfspaceBound (1 - 1 / 2500) := by
  have := halfspaceBound_of odd_family (by norm_num)
  norm_num at this ⊢; exact this

end ErasureStatement

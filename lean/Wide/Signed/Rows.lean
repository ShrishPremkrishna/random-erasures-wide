import Wide.Signed.Final
import Wide.TailRows

/-! # The step `Signed` for every range, without hypotheses -/
namespace Halfspace.Erasure.Wide

theorem signed_O1 : Signed rowO O1 := signedO1 (tailO1 charO sparseO)
theorem signed_O2 : Signed rowO O2 := signedO2 (tailO2 charO sparseO)
theorem signed_O3 : Signed rowO O3 := signedO3 (tailO3 charO sparseO)
theorem signed_B0 : Signed rowB B0 := signedB0 (tailB0 charB sparseB)
theorem signed_B1 : Signed rowB B1 := signedB1 (tailB1 charB sparseB)
theorem signed_B2 : Signed rowB B2 := signedB2 (tailB2 charB sparseB)
theorem signed_B3 : Signed rowB B3 := signedB3 (tailB3 charB sparseB)
theorem signed_B4 : Signed rowB B4' := signedB4 (tailB4 charB sparseB)

end Halfspace.Erasure.Wide

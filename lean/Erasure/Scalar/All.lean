import Erasure.Analytic.AbsMean
import Erasure.Analytic.Smoothed
import Erasure.Scalar.Product
import Erasure.Scalar.Sparse

/-! # All analytic interfaces, without hypotheses -/
namespace Halfspace.Erasure.Scalar

theorem smallBall : SmallBall 2 := fun _ v _ hv ht => (Analytic.small_ball hv ht).trans (by linarith [Real.sqrt_nonneg (B4 v)])

/-- Proposition 4.2 with the constants 10 and 1. -/
theorem scalarProduct_strong : ScalarProduct 10 1 := scalarProduct Analytic.abs_mean smallBall

/-- Propositions 4.1, 4.2 and 4.3 with the constants of the paper. -/
theorem interfaces : Interfaces 1 15 3 25 :=
  ⟨Analytic.abs_mean, sparseMean, scalarProduct_paper Analytic.abs_mean smallBall, Analytic.smoothed⟩

/-- Proposition 4.4. -/
theorem levelTwo : LevelTwo (17 / 5) (22 / 5) := Analytic.level_two

end Halfspace.Erasure.Scalar

import Erasure.Defs

/-!
# The analytic interfaces (Propositions 4.1 to 4.4)

None of them asks for an odd function. The constants of the paper are `AbsMean 1`, `ScalarProduct 15 3`, `Smoothed 25` and `LevelTwo (17/5) (22/5)`. `Interfaces` collects what the finite assembly uses.
-/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section

/-- Proposition 4.1, (4.1): the absolute mean, with the constant `c` (`1` in the paper). -/
def AbsMean (c : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → |(Ex fun x => |lin v x|) - k0| ≤ c * B4 v

/-- Proposition 4.1, (4.2): the absolute mean on a random mask. -/
def SparseMean : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ 1 / 2000 → ∑ i, v i ^ 2 = 1 → (∀ i, v i ^ 2 ≤ 5 / 2 * p) →
    19 / 1000 * (B4 v / p) < k0 * (k0 - EI p (fun I => Ex fun x => |lin (restr v I) x|) / √p)

/-- Proposition 4.2: the scalar product, with the constants `l` and `k`. -/
def ScalarProduct (l k : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Cube n → ℝ) (v : Fin n → ℝ) (z : ℝ), (∀ x, |F x| ≤ 1) → ∑ i, v i ^ 2 = 1 → 0 < z → z ≤ 1 / 2 →
    (Ex fun x => F x * H (fun i => z * v i) x) ≤
      G z + k0 * z * ((Ex fun x => |lin v x|) - k0) - k0 * z * cost F v + z ^ 3 * (l * B4 v + k * cost F v)

/-- Proposition 4.3: the smoothed error, with the constant `x`. -/
def Smoothed (x : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Cube n → ℝ) (v : Fin n → ℝ), (∀ y, |F y| ≤ 1) → ∑ i, v i ^ 2 = 1 →
    nrm (T (3 / 4) fun y => F y - H v y) / (3 / 4) ^ 3 ≤ x * √(B4 v) + 6 * √(cost F v)

/-- Proposition 4.4: the level 2 of `F`, with the constants `x₂` and `y₂`. Only the theorem for functions of mean zero uses it. -/
def LevelTwo (x₂ y₂ : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Cube n → ℝ) (v : Fin n → ℝ), (∀ y, |F y| ≤ 1) → ∑ i, v i ^ 2 = 1 →
    two (coeff F) ≤ x₂ * √(B4 v) + y₂ * √(cost F v)

/-- What the finite assembly uses for odd functions. -/
structure Interfaces (c l k x : ℝ) : Prop where
  absMean : AbsMean c
  sparseMean : SparseMean
  scalarProduct : ScalarProduct l k
  smoothed : Smoothed x

end
end Halfspace.Erasure

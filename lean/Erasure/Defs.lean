import Noise.Kernel

/-!
# Definitions for the erasure inequality (Sections 2 to 4)

From `Half/Defs.lean` and `Noise/Defs.lean`, `Noise/Kernel.lean` (copied unchanged from the public repository halfspace-noise-stability):
`Cube n = Fin n → Bool`, `sg` (`true` is `1`, `false` is `-1`), `lin v x = ∑ i, v i * sg (x i)`, `Ex F` the mean over the cube, `k0 = √(2/π)`,
`walsh A x = ∏ i ∈ A, sg (x i)`, `coeff f A = Ex (f * walsh A)` and the noise operator `T t`.
In the paper `k0` is `κ` and `k0 ^ 2 = 2 / π` is `K`. The probability `p` is a parameter; `d` is always written `√p`.
-/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ}

/-- The Gaussian bound, `G` of the paper. -/
def G (x : ℝ) : ℝ := 2 / π * arcsin x

/-- The opposite point of the cube. -/
def opp (x : Cube n) : Cube n := fun i => !x i

/-! ## Masks: subsets `I` of the coordinates, each coordinate present with probability `p` -/

/-- The probability of the mask `I`. -/
def mu (p : ℝ) (I : Finset (Fin n)) : ℝ := ∏ i, if i ∈ I then p else 1 - p

/-- The mean over the masks. -/
def EI (p : ℝ) (U : Finset (Fin n) → ℝ) : ℝ := ∑ I, mu p I * U I

/-- The vector `v` on `I`, zero elsewhere: `v_I`. -/
def restr (v : Fin n → ℝ) (I : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ I then v i else 0

/-! ## Gaussian coefficients -/

/-- `γ_1 = κ`, `γ_{j+2} = -j γ_j`, zero on even integers. -/
def gam : ℕ → ℝ
  | 0 => 0
  | 1 => k0
  | j + 2 => -(j : ℝ) * gam j

/-- `a_j = γ_j ^ 2 / j!`. -/
def aj (j : ℕ) : ℝ := gam j ^ 2 / (j.factorial : ℝ)

/-- The coefficients `H(v)_A`. -/
def Hc (v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := gam A.card * ∏ i ∈ A, v i

/-- The function with a given family of Walsh coefficients. -/
def synth (L : Finset (Fin n) → ℝ) (x : Cube n) : ℝ := ∑ A, L A * walsh A x

/-- The multilinear part of the Gaussian sign in the direction `v`: the function `H(v)`. -/
def H (v : Fin n → ℝ) : Cube n → ℝ := synth (Hc v)

/-! ## Norms and the cost -/

/-- The fourth power sum, `B` of the paper for a unit vector. -/
def B4 (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 4

/-- The norm in the mean square. -/
def nrm (F : Cube n → ℝ) : ℝ := √(Ex fun x => F x ^ 2)

/-- The square of the star norm of a family of coefficients, on the levels from 3, `s = 3/4`. -/
def starSq (L : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), (3 / 4 : ℝ) ^ (2 * (A.card - 3)) * L A ^ 2

/-- The star norm. -/
def star (L : Finset (Fin n) → ℝ) : ℝ := √(starSq L)

/-- The norm of a family of coefficients on the level 2. -/
def two (L : Finset (Fin n) → ℝ) : ℝ := √(∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), L A ^ 2)

/-- The cost `A(F, v)` of disagreeing with the sign of `lin v`. -/
def cost (F : Cube n → ℝ) (v : Fin n → ℝ) : ℝ :=
  Ex fun x => (1 - F x * Real.sign (lin v x)) * min |lin v x| 1

end
end Halfspace.Erasure

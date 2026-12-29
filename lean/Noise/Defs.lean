import Half.Cube

namespace Halfspace.Noise
open Real Finset
noncomputable section

def walsh {n : ℕ} (A : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ A, sg (x i)

def coeff {n : ℕ} (f : Cube n → ℝ) (A : Finset (Fin n)) : ℝ :=
  Ex fun x => f x * walsh A x

def stab {n : ℕ} (r : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), r ^ A.card * (coeff f A) ^ 2

def threshold {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) (x : Cube n) : ℝ :=
  if lin a x = s then b else Real.sign (lin a x - s)

def Wins (δ r : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ δ) →
    2 / π * Real.arcsin r < stab r (threshold a s b)

def CompactGoal : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ R → Wins δ r

def FullGoal : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → Wins δ r

end
end Halfspace.Noise

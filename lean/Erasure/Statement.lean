import Mathlib

/-!
# The statements, in terms of mathlib alone

A point `x : Fin n → Bool` of the cube stands for the signs `sign (x i)`, `true` for `1` and `false` for `-1`. A set `I` of revealed coordinates contains each
coordinate independently with probability `p`. The theorem bounds the correlation of a function of mean zero with predictions made from the revealed coordinates.
-/
namespace ErasureStatement
open Real Finset
noncomputable section
variable {n : ℕ}

/-- The mean of a function on the cube, all points equally likely. -/
def mean (F : (Fin n → Bool) → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The probability that exactly the coordinates in `I` are revealed. -/
def prob (p : ℝ) (I : Finset (Fin n)) : ℝ := p ^ I.card * (1 - p) ^ (n - I.card)

/-- `f` changes its sign when all coordinates of the point are reversed. -/
def Odd (f : (Fin n → Bool) → ℝ) : Prop := ∀ x, f (fun i => !x i) = -f x

/-- The mean of `f` over the points that agree with `x` on `I`: the conditional expectation of `f` when `x` is revealed on `I`. -/
def condMean (f : (Fin n → Bool) → ℝ) (I : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  (∑ y with ∀ i ∈ I, y i = x i, f y) / (#{y : Fin n → Bool | ∀ i ∈ I, y i = x i} : ℝ)

/-- The mean absolute value of the conditional expectation of `f` when each coordinate is revealed with probability `p` and erased otherwise:
`Φ_p(f)` of Kamath, Kumar and Manurangsi, arXiv:2604.06590. -/
def Phi (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ := ∑ I, prob p I * mean fun x => |condMean f I x|

/-! ## The main theorem: functions of mean zero, arbitrary predictions -/

/-- First form: `f` has mean zero and `g I` is any prediction with values in `[-1, 1]` that depends only on the revealed coordinates. -/
def balancedFamily (p₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₁ → ∀ f : (Fin n → Bool) → ℝ, mean f = 0 → (∀ x, |f x| ≤ 1) →
    ∀ g : Finset (Fin n) → (Fin n → Bool) → ℝ,
      (∀ I x, |g I x| ≤ 1) → (∀ I x y, (∀ i ∈ I, x i = y i) → g I x = g I y) →
      ∑ I, prob p I * mean (fun x => f x * g I x) < 2 / π * arcsin √p

/-- Second form: the mean absolute value of the conditional expectation. -/
def balancedMean (p₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₁ → ∀ f : (Fin n → Bool) → ℝ, mean f = 0 → (∀ x, |f x| ≤ 1) →
    Phi p f < 2 / π * arcsin √p

/-- The conjectured inequality for functions with values `1` and `-1`. For all `p < 1/2` in the place of `p ≤ p₁`, and `n` odd, this is Conjecture 2 of
Kamath, Kumar and Manurangsi, arXiv:2604.06590. -/
def refinedNICD (p₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₁ → ∀ f : (Fin n → Bool) → ℝ, (∀ x, f x = 1 ∨ f x = -1) → mean f = 0 → Phi p f ≤ 2 / π * arcsin √p

theorem refinedNICD_of_balancedMean {p₁ : ℝ} (h : balancedMean p₁) : refinedNICD p₁ := fun n p h0 h1 f hf hm =>
  (h n p h0 h1 f hm fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num).le

/-! ## The theorem for odd functions, on a larger range of `p` -/

/-- First form. The predictions need not be odd. -/
def oddFamily (p₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₀ → ∀ f : (Fin n → Bool) → ℝ, Odd f → (∀ x, |f x| ≤ 1) →
    ∀ g : Finset (Fin n) → (Fin n → Bool) → ℝ,
      (∀ I x, |g I x| ≤ 1) → (∀ I x y, (∀ i ∈ I, x i = y i) → g I x = g I y) →
      ∑ I, prob p I * mean (fun x => f x * g I x) < 2 / π * arcsin √p

/-- Second form. -/
def oddMean (p₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₀ → ∀ f : (Fin n → Bool) → ℝ, Odd f → (∀ x, |f x| ≤ 1) →
    Phi p f < 2 / π * arcsin √p

/-! ## The corollary for halfspaces -/

/-- Every halfspace, with any weights and threshold `s` and either value `b` on ties, is more stable at every correlation from `r₀` to `1` than the limit of
majorities. The sum is `E f(x) f(y)` for points of correlation `r`, in terms of the Walsh coefficients of `f`. -/
def halfspaceBound (r₀ : ℝ) : Prop :=
  ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1 : ℝ) else -1)
      if z = s then b else Real.sign (z - s)
    2 / π * arcsin r < ∑ A : Finset (Fin n), r ^ A.card * mean (fun x => f x * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) ^ 2

/-! ## A control: the second form without the mean zero. It is refuted in `Controls.lean` -/

def unbalancedMean (p₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₀ → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
    Phi p f < 2 / π * arcsin √p

end
end ErasureStatement

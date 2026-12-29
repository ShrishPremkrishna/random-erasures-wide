import Mathlib

/-! The results of the paper, from mathlib alone. The definitions and the statements are those of the first paper (prediction-from-erasures) with new constants. No part of the proof is imported.
A point of the cube is a function `Fin n → Bool`; the bit `true` stands for `1`, `false` for `-1`. -/
namespace RandomErasures
open Finset Real
noncomputable section
variable {n : ℕ}

/-- The mean over the cube, all points equally likely. -/
def mean (F : (Fin n → Bool) → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The probability that exactly the coordinates in `I` are revealed. -/
def prob (p : ℝ) (I : Finset (Fin n)) : ℝ := p ^ I.card * (1 - p) ^ (n - I.card)

/-- The mean of `f` over the points that agree with `x` on `I`: the conditional expectation given the revealed bits. -/
def condMean (f : (Fin n → Bool) → ℝ) (I : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  (∑ y with ∀ i ∈ I, y i = x i, f y) / (#{y : Fin n → Bool | ∀ i ∈ I, y i = x i} : ℝ)

/-- `V_p(f)`: the mean absolute value of the conditional expectation, over the revealed set and the point. -/
def value (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ := ∑ I, prob p I * mean fun x => |condMean f I x|

/-- Theorem 1.1(i) for `p ≤ p₁`: functions of mean zero with values in `[-1, 1]`, in every dimension. -/
def balanced (p₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₁ → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) → mean f = 0 →
    value p f < 2 / π * arcsin √p

/-- Theorem 1.1(ii) for `p ≤ p₀`: functions that change their sign when all bits are reversed. -/
def odd (p₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₀ → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, f (fun i => !x i) = -f x) →
    value p f < 2 / π * arcsin √p

/-- Theorem 1.1(i) for predictions: `g I` has values in `[-1, 1]` and depends only on the bits in `I`. -/
def predictions (p₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ p₁ → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) → mean f = 0 →
    ∀ g : Finset (Fin n) → (Fin n → Bool) → ℝ, (∀ I x, |g I x| ≤ 1) → (∀ I x y, (∀ i ∈ I, x i = y i) → g I x = g I y) →
      ∑ I, prob p I * mean (fun x => f x * g I x) < 2 / π * arcsin √p

/-- Conjecture 2 ("Refined NICD-E") of Kamath, Kumar and Manurangsi, arXiv:2604.06590, for `p ≤ p₁`. It reads: for all p in (0, 1/2), odd n, and
unbiased function f: {-1,1}^n → {-1,1}, it holds that Φ_p(f) ≤ (2/π) arcsin(√p). Here Φ_p is `value p`. -/
def refinedNICD (p₁ : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 → p ≤ p₁ → ∀ n : ℕ, Odd n → ∀ f : (Fin n → Bool) → ℝ, (∀ x, f x = 1 ∨ f x = -1) → mean f = 0 →
    value p f ≤ 2 / π * arcsin √p

/-- The halfspace with weights `a`, threshold `t` and the value `b` at every tie. -/
def half (a : Fin n → ℝ) (t b : ℝ) (x : Fin n → Bool) : ℝ :=
  if ∑ i, a i * (if x i then (1 : ℝ) else -1) = t then b else Real.sign (∑ i, a i * (if x i then (1 : ℝ) else -1) - t)

/-- The noise stability `S_r(f)`, by Fourier coefficients. -/
def stability (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), r ^ A.card * mean (fun x => f x * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) ^ 2

/-- Corollary 1.2, the noise stability, for `r₀ ≤ r < 1`. -/
def halfspaces (r₀ : ℝ) : Prop :=
  ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 → 2 / π * arcsin r < stability r (half a t b)

/-- The probability that the value of `f` changes when each bit is flipped independently with probability `ε`: the mean over the set `I` of flipped bits. -/
def change (ε : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ I, prob ε I * mean fun x => if f x = f (fun i => if i ∈ I then !x i else x i) then 0 else 1

/-- Corollary 1.2, the flips, for `0 < ε ≤ ε₀`. -/
def flips (ε₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 → change ε (half a t b) < 2 / π * arcsin √ε

/-- Theorem 1.1. -/
def main : Prop := balanced (1 / 50) ∧ odd (1 / 20)
/-- Theorem 1.1(i) for all predictions. -/
def mainPredictions : Prop := predictions (1 / 50)
/-- The conjecture for `p ≤ 1/50`. -/
def conjecture : Prop := refinedNICD (1 / 50)
/-- Corollary 1.2, both statements. -/
def corollary : Prop := halfspaces (9 / 10)
def corollaryFlips : Prop := flips (1 / 20)

/-- An altered statement, without the mean zero. It is false. -/
def withoutBalance : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ 1 / 50 → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) → value p f < 2 / π * arcsin √p

end
end RandomErasures

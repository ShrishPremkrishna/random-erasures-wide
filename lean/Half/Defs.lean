import Mathlib

/-!
# Definitions

`x : Cube n` is a point of the cube, `sg (x i)` its `i`-th sign, `lin a x` the linear form with coefficients `a`, `Ex` the mean over the cube.
`W a` is the sum of the squared degree-one coefficients of the sign of `lin a`. `Lat n` is a sequence of integer vectors with one resonance.
-/

namespace Halfspace

open Real Filter Finset

/-- The points of the cube. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- `true` is `1`, `false` is `-1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The scalar product. -/
def dot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

/-- The linear form with coefficients `a`. -/
def lin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sg (x i)

/-- The mean over the cube. -/
noncomputable def Ex {n : ℕ} (F : Cube n → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The weight of the sign of `lin a` on degree one. -/
noncomputable def W {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, (Ex fun x => Real.sign (lin a x) * sg (x i)) ^ 2

/-- The mean of the absolute value of a normal variable. -/
noncomputable def k0 : ℝ := √(2 / π)

/-- The distance to the multiples of `π`. -/
noncomputable def dpi (y : ℝ) : ℝ := |y - π * round (y / π)|

/-- The distance of `t a` to the lattice `π ℤ ^ n`. -/
noncomputable def D {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ := √(∑ i, dpi (t * a i) ^ 2)

/-- The distance to the odd integers (`p = 0`) or to the even integers (`p = 1`). -/
noncomputable def sd (p : Fin 2) (y : ℝ) : ℝ := if p = 0 then |y - (2 * ⌊y / 2⌋ + 1)| else |y - 2 * round (y / 2)|

/-- The convex function `|y| 1_{0 ∈ J} + ∑ 2 (|y| - j)₊` over the positive `j ∈ J`, `J` the integers with the parity of `p`. -/
noncomputable def H (p : Fin 2) (y : ℝ) : ℝ := if p = 0 then (y ^ 2 + 1 - sd 0 y ^ 2) / 2 else (y ^ 2 - sd 1 y ^ 2) / 2

/-- The excess that the small parts `w` contribute. -/
noncomputable def Delta {n : ℕ} (p : Fin 2) (w : Fin n → ℝ) : ℝ :=
  1 / 2 - Ex (fun x => sd p (lin w x) ^ 2)
    + if p = 0 then (max (Ex (fun x => H 0 (lin w x)) - dot w w) 0) ^ 2 / dot w w else 0

/-- `u = ± e_i ± e_j`. -/
def IsPair {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∃ (i j : Fin n) (s s' : ℝ), i ≠ j ∧ (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
    u = fun l => (if l = i then s else 0) + (if l = j then s' else 0)

/-- `v` is `± 1/2` on `A` and `0` elsewhere. -/
def IsHalf {n : ℕ} (A : Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  (∀ i ∈ A, v i = 1 / 2 ∨ v i = -(1 / 2)) ∧ ∀ i ∉ A, v i = 0

/-- `w` is near a multiple `t u` of a pair. -/
def CaseI {n : ℕ} (η : ℝ) (p : Fin 2) (w : Fin n → ℝ) : Prop :=
  p = 0 ∧ ∃ (u : Fin n → ℝ) (t : ℝ), IsPair u ∧ 0 < t ∧ t ≤ 1 / 2 + η ∧ dot (w - t • u) (w - t • u) ≤ (η * t) ^ 2

/-- `w` is near a vector with an even number of entries `± 1/2`. -/
def CaseII {n : ℕ} (η : ℝ) (p : Fin 2) (w : Fin n → ℝ) : Prop :=
  ∃ (A : Finset (Fin n)) (v : Fin n → ℝ), IsHalf A v ∧ Even A.card ∧ 2 ≤ A.card ∧ (p = 0 → 4 ≤ A.card) ∧
    dot (w - v) (w - v) ≤ η ^ 2

/-- A sequence of integer vectors `k m : Fin (n m) → ℤ` with one resonance: `D (k m) u` is bounded only near the multiples of `π`. -/
structure Lat (n : ℕ → ℕ) where
  /-- the vectors -/
  k : ∀ m, Fin (n m) → ℤ
  /-- the parity of the sum -/
  p : Fin 2
  /-- a bound for the ratio of fourth to second powers -/
  B : ℝ
  par : ∀ m, (∑ i, k m i) % 2 = ((p : ℕ) : ℤ)
  top : Tendsto (fun m => ∑ i, (k m i : ℝ) ^ 2) atTop atTop
  four : ∀ᶠ m in atTop, ∑ i, (k m i : ℝ) ^ 4 ≤ B * ∑ i, (k m i : ℝ) ^ 2
  sep : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u ∈ Set.Icc 0 π,
    D (fun i => (k m i : ℝ)) u ≤ R → min u (π - u) * √(∑ i, (k m i : ℝ) ^ 2) ≤ C

variable {n : ℕ → ℕ}

/-- The vectors with real entries. -/
def Lat.kr (L : Lat n) (m : ℕ) : Fin (n m) → ℝ := fun i => (L.k m i : ℝ)

/-- The sum of the squares. -/
def Lat.N (L : Lat n) (m : ℕ) : ℝ := ∑ i, L.kr m i ^ 2

/-- The ratio of fourth to second powers, between `1` and `B` (for large `m`). -/
noncomputable def Lat.b4 (L : Lat n) (m : ℕ) : ℝ := (∑ i, L.kr m i ^ 4) / L.N m

/-- The vectors `w m` are almost orthogonal to `k m`, relative to their length. -/
def Lat.Orth (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ m in atTop, |dot (w m) (L.kr m)| ≤ ε * √(L.N m) * √(dot (w m) (w m))

end Halfspace

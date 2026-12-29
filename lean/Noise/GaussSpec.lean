import Half.QFun

/-! Statements for the one-dimensional Gaussian and Stein comparisons.
The numbered propositions are targets, not assumptions. -/

namespace Halfspace.Noise
open Real MeasureTheory Finset
noncomputable section

def phi (x : ℝ) : ℝ := k0 / 2 * exp (-x ^ 2 / 2)
def Eg (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x * phi x
def G (r : ℝ) := 2 / π * arcsin r
def slope (r : ℝ) := r / √(1 - r ^ 2)
def shiftScale (r : ℝ) := √((1 - r) / (1 + r))
def H (v s x : ℝ) := Q1 ((v * x - s) / √(1 - v ^ 2))
def normCurve (t s : ℝ) := Eg fun x => H t s x ^ 2
def signCurve (r s : ℝ) := Eg fun x => Real.sign (x - s) * H r s x
def He4 (x : ℝ) := x ^ 4 - 6 * x ^ 2 + 3
def fourth (q : ℝ → ℝ) := Eg fun x => He4 x * q x
def remH (r x : ℝ) := Real.sign x * (H r 0 x - k0 * slope r * x)
def constA (r : ℝ) := Eg fun x => Real.sign x * iteratedDeriv 4 (H r 0) x
def constD (r : ℝ) := Eg fun x => |x| * iteratedDeriv 3 (H r 0) x

/-- Gaussian integrability, used also for functions with polynomial growth. -/
def GInt (f : ℝ → ℝ) := Integrable fun x : ℝ => f x * phi x

def GaussBasics : Prop :=
  Eg (fun _ => 1) = 1 ∧ Eg (fun x => |x|) = k0 ∧
  Eg (fun x => x ^ 2) = 1 ∧ Eg (fun x => x ^ 4) = 3 ∧
  Eg (fun x => x ^ 6) = 15 ∧ Eg (fun x => x ^ 8) = 105 ∧
  (∀ f : ℝ → ℝ, Eg (fun x => f (-x)) = Eg f) ∧
  (∀ s : ℝ, Q1 s = 2 * ∫ x in (0 : ℝ)..s, phi x) ∧
  (∀ f f' : ℝ → ℝ, Continuous f → (∀ x > 0, HasDerivAt f (f' x) x) →
    GInt f → GInt f' → GInt (fun x => x * f x) →
    (∫ x in Set.Ioi (0 : ℝ), f' x * phi x) =
      (∫ x in Set.Ioi (0 : ℝ), x * f x * phi x) - f 0 * phi 0)

def GaussDerivatives : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ √R → ∀ s x : ℝ, |H v s x| ≤ 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 7 →
        HasDerivAt (iteratedDeriv (j - 1) (H v s)) (iteratedDeriv j (H v s) x) x ∧
        |iteratedDeriv j (H v s) x| ≤ C * v ^ j

def GaussConvolution : Prop :=
  (∀ a b : ℝ, Eg (fun x => Q1 (a * x + b)) = Q1 (b / √(1 + a ^ 2))) ∧
  (∀ r : ℝ, 0 ≤ r → r < 1 → signCurve r 0 = G r)

def GaussNorm : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < 1 → normCurve t 0 = G (t ^ 2)

def GaussShift : Prop :=
  (∀ t : ℝ, 0 ≤ t → t < 1 → ∀ s : ℝ,
    HasDerivAt (normCurve t) (4 * phi s * Q1 (shiftScale (t ^ 2) * s)) s ∧
    HasDerivAt (signCurve (t ^ 2)) (4 * phi s * Q1 (shiftScale (t ^ 2) * s)) s ∧
    normCurve t s = signCurve (t ^ 2) s) ∧
  (∀ R η : ℝ, 0 < R → R < 1 → 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ r s : ℝ, 0 ≤ r → r ≤ R → η ≤ |s| → G r + ε ≤ signCurve r s)

def GaussCoefficients : Prop :=
  (∀ r : ℝ, 0 ≤ r → r < 1 →
    constA r = 2 / π * slope r ^ 5 * (3 + slope r ^ 2) / (1 + slope r ^ 2) ^ 2 ∧
    constD r = 2 / π * slope r ^ 3 * (slope r ^ 2 - 1) / (1 + slope r ^ 2) ^ 2 ∧
    fourth (remH r) = constA r - 2 / π * slope r ^ 3) ∧
  (∀ t : ℝ, 0 ≤ t → t < 1 →
    fourth (fun x => H t 0 x ^ 2) =
      -2 * (2 / π) * t ^ 4 * (shiftScale (t ^ 2) ^ 3 + 3 * shiftScale (t ^ 2)))

/-- Use a real bound so the test constants can be algebraic expressions. -/
def Lip (q : ℝ → ℝ) (L : ℝ) := ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|

def stein (q : ℝ → ℝ) (x : ℝ) :=
  (∫ y in Set.Iic x, (q y - Eg q) * phi y) / phi x

def d2 (q : ℝ → ℝ) := deriv (deriv q)
def d3 (q : ℝ → ℝ) := deriv (d2 q)

/-- No third derivative at the origin is required. -/
structure SteinTest (q : ℝ → ℝ) (L M : ℝ) : Prop where
  hL : 0 ≤ L
  hM : 0 ≤ M
  lip : Lip q L
  even : ∀ x, q (-x) = q x
  diff : Differentiable ℝ q
  diff' : Differentiable ℝ (deriv q)
  cont : Continuous (d2 q)
  third : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ (d2 q) x ∧ |d3 q x| ≤ M

def SteinSolution : Prop :=
  ∀ (q : ℝ → ℝ) (L : ℝ), 0 ≤ L → Lip q L → ∀ x : ℝ,
    HasDerivAt (stein q) (x * stein q x + (q x - Eg q)) x ∧
    stein q x * phi x = -(∫ y in Set.Ioi x, (q y - Eg q) * phi y) ∧
    stein q (-x) = -stein (fun y => q (-y)) x ∧ |stein q x| ≤ 5 * L

def SteinRegularity : Prop :=
  ∀ (q : ℝ → ℝ) (L : ℝ), 0 ≤ L → Lip q L →
    (∀ x : ℝ, |x * deriv (stein q) x| ≤ 3 * L) ∧ Lip (deriv (stein q)) (11 * L)

def SteinComparison : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℝ), (∑ i, u i ^ 2) = 1 →
    ∀ (q : ℝ → ℝ) (L : ℝ), 0 ≤ L → Lip q L →
    |Ex (fun x => q (lin u x)) - Eg q| ≤ 30 * L * ∑ i, |u i| ^ 3

def SteinCurvature : Prop :=
  ∀ (q : ℝ → ℝ) (L M : ℝ), SteinTest q L M →
    Differentiable ℝ (d2 (stein q)) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (d3 (stein q))
      (x * d3 (stein q) x + 3 * d2 (stein q) x + d3 q x) x) ∧
    ∀ x : ℝ, |d2 (stein q) x| ≤ M / 3

def SteinHermite : Prop :=
  ∀ (q : ℝ → ℝ) (L M : ℝ), SteinTest q L M →
    Lip (d3 (stein q)) (20 * M) ∧ fourth q = -4 * Eg (d3 (stein q))

def SteinCorrected : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℝ) (m : ℝ), (∑ i, u i ^ 2) = 1 →
    0 ≤ m → (∀ i, |u i| ≤ m) →
    ∀ (q : ℝ → ℝ) (L M : ℝ), SteinTest q L M →
    |Ex (fun x => q (lin u x)) - Eg q + (∑ i, u i ^ 4) / 12 * fourth q| ≤
      10 ^ 5 * M * m * ∑ i, u i ^ 4

end
end Halfspace.Noise

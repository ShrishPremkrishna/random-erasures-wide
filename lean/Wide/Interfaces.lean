import Common.Pert

/-!
# The steps of the two theorems on the wide ranges (Section 3)

Odd functions for `p ≤ 1/20`, functions of mean zero for `p ≤ 1/50`. One set of steps serves both: the constants are the fields of `Consts` (one per theorem)
and `Stage` (one per application of the perturbation lemma, for a range `s.b0 ≤ b ≤ s.b1`; the last range starts at 0). For odd predictors the level 2 is empty, so its constant is 0.

`d` is `√p`, `K` is `2 / π`, `κ` is `k0`, `U = lin v x`, `T = zq p v I x`, `b = B4 v / p`, `φ_T = phi p v`, `Q_S = qc p g S`.
`Dir` asks `0 ≤ v i`; the assembly provides it by reflections, no step needs the predictions to be monotone.
-/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ}

/-! ## Definitions -/

/-- The dual function `W = (E_I g - E g) / d`. For odd `g` the mean is zero. -/
def Wm (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (x : Cube n) : ℝ := ((EI p fun I => g I x) - EQ p g) / √p

/-- `Π(t)`, the characteristic function of `U`. -/
def cosP (v : Fin n → ℝ) (t : ℝ) : ℝ := ∏ i, cos (t * v i)

/-- The cutoff `L = 1.7 / √B`. -/
def LB (v : Fin n → ℝ) : ℝ := 1.7 / √(B4 v)

/-- `s_L(u) = K ∫_0^L sin (t u) / t dt`. -/
def sL (L u : ℝ) : ℝ := 2 / π * ∫ t in (0 : ℝ)..L, sin (t * u) / t

/-- `δ = κ - E|T|`. -/
def del (p : ℝ) (v : Fin n → ℝ) : ℝ := k0 - EQ p fun I x => |zq p v I x|

/-- The boundary term and the tail in (3.1). -/
def bdry (p : ℝ) (v : Fin n → ℝ) (c : ℝ) : ℝ :=
  2 / π * c * cosP v (LB v) / LB v + 2 * √p * c * (2 / π) * ∫ t in Set.Ioi (2 * √p * LB v), phi p v t / t ^ 2

/-- The square of the norm on the level 2. -/
def sq2 (P : Cube n → ℝ) : ℝ := ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2), coeff P S ^ 2

/-- The square of the norm `‖ ‖₊` off the level 2: weights `(5/4) ^ (2 (|S| - 3)₊)`; the subtraction is that of the natural numbers. -/
def sqp (P : Cube n → ℝ) : ℝ := ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 2), (25 / 16 : ℝ) ^ (S.card - 3) * coeff P S ^ 2

/-- The square of the sparse norm, weights `τ ^ (|S| - 3)`, `τ = 2/25`, on all levels from 3, the even ones as well. -/
def sqt (L : Finset (Fin n) → ℝ) : ℝ := ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2

/-- The smoothed sign with slope 1 at zero, `∫_0^u exp (-σ² s² / 2) ds`, `σ² = p / (1 - p)`. It is `η(u)` in the paper, and `rn p u` is `ρ(u)`. -/
def hn (p u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, exp (-(p / (1 - p) * s ^ 2 / 2))

/-- `ρ(u) = u - η(u)`. -/
def rn (p u : ℝ) : ℝ := u - hn p u

/-- The constants of one theorem. -/
structure Consts where
  /-- the range of `p` -/
  p0 : ℝ
  /-- only odd predictions -/
  odd : Bool
  /-- `v i ^ 2 ≤ mb * p`, hence `b ≤ mb` -/
  mb : ℝ
  /-- Lemma 4.1: `φ_T - N ≥ N b (a4 t⁴ - a6 t⁶)` -/
  a4 : ℝ
  a6 : ℝ
  /-- `δ ≥ cs b` -/
  cs : ℝ
  /-- Lemma 4.3: the error in the mean of the smoothed sign -/
  c4 : ℝ
  /-- the largest `c` in the perturbation lemma -/
  cm : ℝ
  /-- (3.2): the coefficient of `D` -/
  lD : ℝ
  /-- the pointwise cost -/
  ε : ℝ
  /-- (3.6): the cutoff error -/
  c12 : ℝ
  /-- (7.1): `‖Q - H‖ ≤ n1 √b + 2 √(n2 (D + n3 b))` for `b ≤ bn` -/
  bn : ℝ
  n1 : ℝ
  n2 : ℝ
  n3 : ℝ
  /-- comparison of `H(U)` with the polynomial: `cH p √b` -/
  cH : ℝ
  /-- the bound for `κ - y` in the last range -/
  yn : ℝ
  /-- (3.4), squared: `‖P‖₊² ≤ p² (r1 b + r2 D)` -/
  r1 : ℝ
  r2 : ℝ

/-- The constants of one application of the perturbation lemma, for `b0 ≤ b ≤ b1`. -/
structure Stage where
  /-- the range of `b` -/
  b0 : ℝ
  b1 : ℝ
  /-- a lower bound for `y`, hence for `E|T|` -/
  y1 : ℝ
  /-- (3.1): the coefficients of the levels 2 and of the others -/
  J2 : ℝ
  J3 : ℝ
  /-- (5.8): boundary and tail at most `td (δ - cs b) + tb b` -/
  td : ℝ
  tb : ℝ
  /-- (3.2): the coefficient of `b` -/
  lb : ℝ
  /-- (3.3): `‖Q_2‖² ≤ z2 (D + e2 b)`; `z2 = 0` for odd predictions -/
  z2 : ℝ
  e2 : ℝ

def Stage.In (s : Stage) (b : ℝ) : Prop := s.b0 ≤ b ∧ b ≤ s.b1

/-- `D = δ - cs b + A`. -/
def Dw (c : Consts) (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) : ℝ := del p v - c.cs * (B4 v / p) + capQ p g v

/-- The admissible directions. -/
structure Dir (c : Consts) (p : ℝ) (v : Fin n → ℝ) : Prop where
  unit : ∑ i, v i ^ 2 = 1
  pos : ∀ i, 0 ≤ v i
  small : ∀ i, v i ^ 2 ≤ c.mb * p

/-- The admissible predictions. -/
structure Pred (c : Consts) (g : Finset (Fin n) → Cube n → ℝ) : Prop where
  le : ∀ I x, |g I x| ≤ 1
  dep : ∀ I, Dep I (g I)
  odd : c.odd = true → ∀ I x, g I (opp x) = -g I x

/-! ## The steps -/

/-- Proposition 2.1. The absolute mean on the cube when all `v i ^ 2 ≤ s` (used twice per theorem, with two pairs `s, C`). -/
def Mean (s C : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → (∀ i, v i ^ 2 ≤ s) → (Ex fun x => |lin v x|) ≤ k0 + C * B4 v

/-- Lemma 4.1. The characteristic function of `T` against the Gaussian. -/
def Char (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p t : ℝ), 0 < p → p ≤ c.p0 → Dir c p v →
    0 ≤ phi p v t - exp (-t ^ 2 / 2) ∧ phi p v t - exp (-t ^ 2 / 2) ≤ B4 v / p * t ^ 4 / 24 ∧
    exp (-t ^ 2 / 2) * (B4 v / p * (c.a4 * t ^ 4 - c.a6 * t ^ 6)) ≤ phi p v t - exp (-t ^ 2 / 2)

/-- Lemma 4.2, `δ ≥ cs b`. -/
def Sparse (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir c p v → c.cs * (B4 v / p) ≤ del p v

/-- Lemma 4.3. The mean of the smoothed sign, `E|H(T)| ≤ Γ - a δ + c4 b`. -/
def Smooth (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir c p v →
    k0 / √(1 - p) * (EQ p fun I x => |hn p (zq p v I x)|) ≤ G √p / √p - k0 / √(1 - p) * del p v + c.c4 * (B4 v / p)

/-- Lemma 3.1, with the level 2 apart. No condition on the mean or the parity of `P`. -/
def Perturb (c : Consts) (s : Stage) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p k ε : ℝ) (W P : Cube n → ℝ) (R : ℝ → ℝ), 0 < p → p ≤ c.p0 → Dir c p v → s.In (B4 v / p) → 0 < k → k ≤ c.cm → 0 ≤ ε →
    (∀ x, W x = k * lin v x + P x - R (lin v x)) →
    (Ex fun x => |W x|) ≤ (Ex fun x => |k * lin v x + P x|) - (Ex fun x => |R (lin v x)|) + ε * (Ex fun x => P x ^ 2) / k →
    (Ex fun x => |W x|) ≤ (Ex fun x => W x * sL (LB v) (lin v x)) + (Ex fun x => sL (LB v) (lin v x) * R (lin v x) - |R (lin v x)|)
      + bdry p v k + ((s.J2 + ε) * sq2 P + (s.J3 + ε) * sqp P) / k

/-- Lemma 5.1. -/
def Tail (c : Consts) (s : Stage) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p k : ℝ), 0 < p → p ≤ c.p0 → Dir c p v → s.In (B4 v / p) → 0 < k → k ≤ c.cm →
    bdry p v k ≤ s.td * (del p v - c.cs * (B4 v / p)) + s.tb * (B4 v / p)

/-- Proposition 3.2. Of `y` only `s.y1 ≤ E|T|` is needed. -/
def Signed (c : Consts) (s : Stage) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p k : ℝ), 0 < p → p ≤ c.p0 → Pred c g → Dir c p v → s.In (B4 v / p) → 0 < k → k ≤ c.cm →
    s.y1 ≤ (EQ p fun I x => |zq p v I x|) →
    (EQ p fun I x => g I x * sL (LB v) (lin v x)) / √p + bdry p v k ≤ G √p / √p - c.lD * Dw c p g v - s.lb * (B4 v / p)

/-- Proposition 7.1, on all levels from 3. -/
def Star (c : Consts) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Pred c g → Dir c p v → B4 v / p ≤ c.bn →
    √(sqt fun S => qc p g S - Hc v S) ≤ c.n1 * √(B4 v / p) + 2 * √(c.n2 * (Dw c p g v + c.n3 * (B4 v / p)))

/-- (3.3) The level 2. For odd predictions it is empty (`levelTwo_odd`). -/
def LevelTwo (c : Consts) (s : Stage) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Pred c g → Dir c p v → s.In (B4 v / p) →
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2), qc p g S ^ 2 ≤ s.z2 * (Dw c p g v + s.e2 * (B4 v / p))

/-- (3.5) The pointwise cost of the smoothed sign: `W = k hn(u) + q` against `k u + q`. -/
def Cost (c : Consts) : Prop :=
  ∀ p u q k : ℝ, 0 < p → p ≤ c.p0 → 0 < k → |k * hn p u + q| ≤ |k * u + q| - k * |rn p u| + c.ε * q ^ 2 / k

/-- (3.6) The cutoff error of `R`. -/
def Cut (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir c p v → B4 v / p ≤ c.bn →
    c.cm * (Ex fun x => sL (LB v) (lin v x) * rn p (lin v x) - |rn p (lin v x)|) ≤ c.c12 * (B4 v / p)

/-- The comparison of `H(U)` with the polynomial with the coefficients `d ^ (|S| - 1) H_S`, for (3.4). Both are odd. -/
def Compare (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir c p v →
    √(∑ S : Finset (Fin n), (25 / 16 : ℝ) ^ (S.card - 3) * (coeff (fun x => k0 / √(1 - p) * hn p (lin v x)) S - √p ^ (S.card - 1) * Hc v S) ^ 2)
      ≤ c.cH * p * √(B4 v / p)

/-- Proposition 3.4, with `κ - y ≤ yn` in place of the lower bound for `y`. -/
def Residual (c : Consts) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p y : ℝ), 0 < p → p ≤ c.p0 → Pred c g → Dir c p v → B4 v / p ≤ c.bn →
    (∀ i, qc p g {i} = y * v i) → k0 - y ≤ c.yn →
    sqp (fun x => Wm p g x - y / √(1 - p) * hn p (lin v x)) ≤ p ^ 2 * (c.r1 * (B4 v / p) + c.r2 * Dw c p g v)

/-- The steps for one range of `b`. -/
structure StageSteps (c : Consts) (s : Stage) : Prop where
  perturb : Perturb c s
  signed : Signed c s
  levelTwo : LevelTwo c s

/-- The steps that do not depend on the range. `Char`, `Smooth`, `Tail`, `Star`, `Compare` enter only through `Signed` and `Residual`. -/
structure Steps (c : Consts) : Prop where
  sparse : Sparse c
  cost : Cost c
  cut : Cut c
  residual : Residual c

/-! ## The constants of the paper. `Rows.lean` has the numerical conditions.
They are Tables 1 and 2: `p0, mb, a4, a6, cs, c4, cm, lD, ε, c12, r1, r2` are `p₀, m, a₄, a₆, c, c_H, k₀, ℓ, ε, c_R, ρ₁, ρ₂`; `b0, b1` are the ends of a range and `y1, J2, J3, td, tb, lb, z2, e2` are `y₁, J₂, J₃, θ, t_b, ℓ_b, z₂, e₂`. -/

/-- Odd functions, `p ≤ 1/20`. -/
def rowO : Consts where
  p0 := 1 / 20
  odd := true
  mb := 1.8
  a4 := 0.0354
  a6 := 0.00126
  cs := 0.025
  c4 := 0.00032
  cm := 0.82
  lD := 0.37
  ε := 0.11
  c12 := 0.0002
  bn := 0.18
  n1 := 0.68
  n2 := 3.6
  n3 := 0.034
  cH := 0.085
  yn := 0.021
  r1 := 2.24
  r2 := 33

/-- Functions of mean zero, `p ≤ 1/50`. -/
def rowB : Consts where
  p0 := 1 / 50
  odd := false
  mb := 2
  a4 := 0.0391
  a6 := 0.002
  cs := 0.0264
  c4 := 0.0001
  cm := 0.807
  lD := 0.54
  ε := 0.069
  c12 := 0.00005
  bn := 0.18
  n1 := 0.68
  n2 := 3.6
  n3 := 0.034
  cH := 0.085
  yn := 0.075
  r1 := 2.27
  r2 := 34

/-- The ranges for odd functions: `b` from .4 to 1.8, from .18 to .4, up to .18. -/
def O1 : Stage := { b0 := 0.4, b1 := 1.8, y1 := 0.745, J2 := 2.8, J3 := 2.8, td := 0.368, tb := 0.0017, lb := 0.012, z2 := 0, e2 := 0 }
def O2 : Stage := { b0 := 0.18, b1 := 0.4, y1 := 0.773, J2 := 2.2, J3 := 2.2, td := 0.368, tb := 0.00001, lb := 0.0164, z2 := 0, e2 := 0 }
def O3 : Stage := { b0 := 0, b1 := 0.18, y1 := 0.777, J2 := 2.1, J3 := 2.1, td := 0.368, tb := 0.00001, lb := 0.0164, z2 := 0, e2 := 0 }

/-- The ranges for functions of mean zero; `e2 = .03325 (1 + .1173 b1)`. -/
def B0 : Stage := { b0 := 1.5, b1 := 2, y1 := 0.7103, J2 := 1.68, J3 := 2.19, td := 0.23, tb := 0.00125, lb := 0.018, z2 := 8.6, e2 := 0.0411 }
def B1 : Stage := { b0 := 1, b1 := 1.5, y1 := 0.7138, J2 := 1.68, J3 := 2.19, td := 0.23, tb := 0.00125, lb := 0.018, z2 := 9, e2 := 0.0391 }
def B2 : Stage := { b0 := 0.5, b1 := 1, y1 := 0.7173, J2 := 1.53, J3 := 1.97, td := 0.23, tb := 0.00009, lb := 0.0191, z2 := 10.9, e2 := 0.0372 }
def B3 : Stage := { b0 := 0.18, b1 := 0.5, y1 := 0.7207, J2 := 1.49, J3 := 1.91, td := 0.23, tb := 0.00009, lb := 0.0191, z2 := 10.7, e2 := 0.0353 }
def B4' : Stage := { b0 := 0, b1 := 0.18, y1 := 0.7229, J2 := 1.47, J3 := 1.88, td := 0.23, tb := 0.00009, lb := 0.0191, z2 := 10.7, e2 := 0.034 }

end
end Halfspace.Erasure.Wide

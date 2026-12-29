import Erasure.Main

/-!
# The steps of the odd theorem at larger `p` 

The constants are the fields of `Consts`, so that the same assembly serves `p ≤ 1/200` and `p ≤ 1/100`. `d` is `√p`, `b` is `B4 v / p`.
The law of the masks and the signs together is `EQ p`; at `p = 1` it is the mean over the cube.
-/
namespace Halfspace.Erasure.OP
open Real Finset Noise ErasureStatement
noncomputable section
variable {n : ℕ}

/-! ## Definitions -/

/-- The mean over the masks and the signs. -/
def EQ (p : ℝ) (F : Finset (Fin n) → Cube n → ℝ) : ℝ := EI p fun I => Ex (F I)

/-- The normalized form `∑ i, v i * Y i`, with `Y i = X i / √p` on the mask and `0` elsewhere. -/
def zq (p : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := lin (restr v I) x / √p

/-- The capped loss `A` on the cube: the cost with the cap 2. -/
def cap (f : Cube n → ℝ) (v : Fin n → ℝ) : ℝ := Ex fun x => (1 - f x * Real.sign (lin v x)) * min |lin v x| 2

/-- The capped loss on the masks. -/
def capQ (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) : ℝ :=
  EQ p fun I x => (1 - g I x * Real.sign (zq p v I x)) * min |zq p v I x| 2

/-- The star norm with the weights `a ^ (j - 3)`, `a = 1/10`, on the levels from 3. -/
def starA (L : Finset (Fin n) → ℝ) : ℝ :=
  √(∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), (1 / 10 : ℝ) ^ (A.card - 3) * L A ^ 2)

/-- The constants. -/
structure Consts where
  /-- the range of `p` -/
  p0 : ℝ
  /-- the cutoff of `b` -/
  b0 : ℝ
  /-- absolute mean on the cube -/
  ca : ℝ
  /-- gain of the absolute mean on the masks -/
  cs : ℝ
  /-- the part of the capped loss kept by the scalar products -/
  cA : ℝ
  /-- scalar product on the cube -/
  w1 : ℝ
  /-- scalar product on the masks -/
  w : ℝ
  /-- linear residual: `L ≤ A + cL √A` -/
  cL : ℝ
  /-- norm on the cube -/
  xB : ℝ
  xD : ℝ
  /-- norm on the masks -/
  yb : ℝ
  yD : ℝ

/-- The deficit `D` on the cube. -/
def Df (c : Consts) (f : Cube n → ℝ) (v : Fin n → ℝ) : ℝ := k0 + c.ca * B4 v - (Ex fun x => |lin v x|) + cap f v

/-- The deficit on the masks. -/
def Dg (c : Consts) (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) : ℝ :=
  k0 * (1 - c.cs * (B4 v / p)) - (EQ p fun I x => |zq p v I x|) + capQ p g v

/-- The admissible directions. -/
structure Dir (p : ℝ) (v : Fin n → ℝ) : Prop where
  unit : ∑ i, v i ^ 2 = 1
  pos : ∀ i, 0 ≤ v i
  small : ∀ i, v i ^ 2 ≤ 5 / 2 * p

/-- The admissible predictions on the masks. -/
structure Pred (g : Finset (Fin n) → Cube n → ℝ) : Prop where
  le : ∀ I x, |g I x| ≤ 1
  dep : ∀ I, Dep I (g I)
  mono : ∀ I, Monotone (g I)

/-! ## The steps -/

/-- Sorting the sections in each coordinate. The function need not be odd. -/
def Sorting : Prop :=
  ∀ (n : ℕ) (p : ℝ) (f : Cube n → ℝ), 0 < p → p ≤ 1 → (∀ x, |f x| ≤ 1) →
    ∃ f' : Cube n → ℝ, Monotone f' ∧ (∀ x, |f' x| ≤ 1) ∧ Ex f' = Ex f ∧ ((∀ x, f (opp x) = -f x) → ∀ x, f' (opp x) = -f' x) ∧ Phi p f ≤ Phi p f'

/-- The mean on the cube. -/
def Mean (c : Consts) : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), Dir c.p0 v → (Ex fun x => |lin v x|) ≤ k0 + c.ca * B4 v

/-- The mean on the masks. -/
def MeanQ (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Dir p v → (EQ p fun I x => |zq p v I x|) ≤ k0 * (1 - c.cs * (B4 v / p))

/-- The norm estimate on the cube. -/
def Norm (c : Consts) : Prop :=
  ∀ (n : ℕ) (f : Cube n → ℝ) (v : Fin n → ℝ), (∀ x, |f x| ≤ 1) → Dir c.p0 v → B4 v ≤ c.b0 * c.p0 →
    starA (fun A => coeff f A - Hc v A) ≤ c.xB * √(B4 v) + c.xD * √(Df c f v)

/-- The norm estimate on the masks. -/
def NormQ (c : Consts) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Pred g → Dir p v → B4 v / p ≤ c.b0 →
    starA (fun A => qc p g A - Hc v A) ≤ c.yb * √(B4 v / p) + c.yD * √(Dg c p g v)

/-- The scalar product on the cube. -/
def Product (c : Consts) : Prop :=
  ∀ (n : ℕ) (f : Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → (∀ x, |f x| ≤ 1) → Monotone f → Dir p v →
    (Ex fun x => f x * H (fun i => √p * v i) x) ≤
      G √p + √p * (k0 * ((Ex fun x => |lin v x|) - k0) - c.cA * cap f v + c.w1 * p * B4 v)

/-- The scalar product on the masks. -/
def ProductQ (c : Consts) : Prop :=
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Pred g → Dir p v → B4 v / p ≤ c.b0 →
    (EQ p fun I x => g I x * H (restr v I) x) ≤
      G √p + √p * (k0 * ((EQ p fun I x => |zq p v I x|) - k0) - c.cA * capQ p g v + c.w * p * (B4 v / p))

/-- The loss in the linear part against the capped loss, on the cube and on the masks. -/
def Linear (c : Consts) : Prop :=
  (∀ (n : ℕ) (f : Cube n → ℝ) (v : Fin n → ℝ), (∀ x, |f x| ≤ 1) → Dir c.p0 v →
    (Ex fun x => |lin v x|) - (Ex fun x => f x * lin v x) ≤ cap f v + c.cL * √(cap f v)) ∧
  ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → Pred g → Dir p v → B4 v / p ≤ c.b0 →
    (EQ p fun I x => |zq p v I x|) - (EQ p fun I x => g I x * zq p v I x) ≤ capQ p g v + c.cL * √(capQ p g v)

/-- The collision bound. -/
def Collision (c : Consts) : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ) (d : ℝ), ∑ i, v i ^ 2 = 1 → 0 < d → d ^ 2 ≤ c.p0 → G d - d ^ 3 * B4 v ≤ J v d

/-- The level 2, needed only for functions of mean zero that are not odd. No oddness is assumed anywhere else in this file. -/
def LevelTwoQ (c : Consts) (z s : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Cube n → ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ c.p0 → (∀ x, |f x| ≤ 1) → Pred g → Dir p v →
    B4 v / p ≤ c.b0 → ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A ≤ z * √(Df c f v * (Dg c p g v + s * (B4 v / p)))

/-- All steps. -/
structure Steps (c : Consts) : Prop where
  sorting : Sorting
  mean : Mean c
  meanQ : MeanQ c
  norm : Norm c
  normQ : NormQ c
  product : Product c
  productQ : ProductQ c
  linear : Linear c
  collision : Collision c

/-! ## What the numbers must satisfy -/

/-- `e` is the square root of the constant in the linear residual, `δ` the bound for a deficit. -/
structure Numbers (c : Consts) (e δ : ℝ) : Prop where
  p0_pos : 0 < c.p0
  p0_le : c.p0 ≤ 1 / 100
  ca_nn : 0 ≤ c.ca
  cs_nn : 0 ≤ c.cs
  cA_le : c.cA ≤ 0.79
  cL_nn : 0 ≤ c.cL
  xB_nn : 0 ≤ c.xB
  xD_nn : 0 ≤ c.xD
  yb_nn : 0 ≤ c.yb
  yD_nn : 0 ≤ c.yD
  e_nn : 0 ≤ e
  δ_nn : 0 ≤ δ
  /-- the fourth sum is small -/
  cutoff : ∀ p b, 0 < p → p ≤ c.p0 → 0 ≤ b → b ≤ 5 / 2 → 2 / π * (1 + p / 6) - p ≤ (1 - p) * (k0 - (k0 * c.cs - c.ca * p) / 2 * b) ^ 2 → b ≤ c.b0
  /-- the deficits are small: `x ≤ X`, `y ≤ k0`, `x y ≥ 2/π - p` -/
  deficit : c.p0 + 0.8 * (c.ca * c.b0 * c.p0) ≤ 0.79 * δ
  linear : √δ + c.cL ≤ e
  final : ∀ p d b α β γ, 0 < d → p = d ^ 2 → p ≤ c.p0 → 0 < α → 0 ≤ β → 0 ≤ γ → b = α ^ 2 → b ≤ c.b0 →
    -(2 / π * c.cs) * b - c.cA * (β ^ 2 + γ ^ 2) + p * (k0 * c.ca + c.w) * b + (c.w1 + 1) * p ^ 2 * b + e * β * (e * γ + c.cs * k0 * b)
      + p * ((c.xB * (d * α) + c.xD * β) * (c.yb * α + c.yD * γ)) < 0

end
end Halfspace.Erasure.OP

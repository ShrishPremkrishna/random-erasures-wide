import Wide.Interfaces
import Half.Moment

/-! # Means of shifted functions as elements of a commutative algebra (Lemma 6.1)

An element of `Alg` is a finite combination of shifts, `ev φ a` its value on `φ` at zero. `op α β v` is `α` times the identity plus `β` times the mean of the two shifts by `v`. -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ}

abbrev Alg := AddMonoidAlgebra ℝ ℝ

/-- The value at zero. -/
def ev (φ : ℝ → ℝ) (a : Alg) : ℝ := a.coeff.sum fun c r => r * φ c

/-- `α` plus `β` times the mean of the shifts by `v` and `-v`. -/
def op (α β v : ℝ) : Alg := .single 0 α + .single v (β / 2) + .single (-v) (β / 2)

theorem ev_add (φ : ℝ → ℝ) (a b : Alg) : ev φ (a + b) = ev φ a + ev φ b := by
  rw [ev, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> intros <;> simp [ev, add_mul]

theorem ev_single (φ : ℝ → ℝ) (c r : ℝ) : ev φ (.single c r) = r * φ c := by simp [ev]

theorem ev_zero (φ : ℝ → ℝ) : ev φ 0 = 0 := by simp [ev]

theorem ev_smul (φ : ℝ → ℝ) (r : ℝ) (a : Alg) : ev φ (r • a) = r * ev φ a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [ev_zero]
  | add a b ha hb => rw [smul_add, ev_add, ha, hb, ev_add]; ring
  | single c s => rw [AddMonoidAlgebra.smul_single, ev_single, ev_single, smul_eq_mul]; ring

theorem ev_sum {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι) (a : ι → Alg) : ev φ (∑ i ∈ s, a i) = ∑ i ∈ s, ev φ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ev_add, ih]

theorem ev_mul_single (φ : ℝ → ℝ) (a : Alg) (c r : ℝ) : ev φ (a * .single c r) = r * ev (fun z => φ (z + c)) a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [ev_zero]
  | add a b ha hb => rw [add_mul, ev_add, ha, hb, ev_add]; ring
  | single c' s => rw [AddMonoidAlgebra.single_mul_single, ev_single, ev_single]; ring

theorem ev_lin (φ ψ : ℝ → ℝ) (r s : ℝ) (a : Alg) : ev (fun z => r * φ z + s * ψ z) a = r * ev φ a + s * ev ψ a := by
  simp only [ev, Finsupp.sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ev_fun (φ : ℝ → ℝ) (r : ℝ) (a : Alg) : ev (fun z => r * φ z) a = r * ev φ a := by
  simp only [ev, Finsupp.sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- One factor acts on the function. -/
theorem ev_op (φ : ℝ → ℝ) (a : Alg) (α β v : ℝ) : ev φ (a * op α β v) = α * ev φ a + β * ev (fun z => (φ (z + v) + φ (z - v)) / 2) a := by
  have h := ev_lin (fun z => φ (z + v)) (fun z => φ (z - v)) (1 / 2) (1 / 2) a
  rw [op, mul_add, mul_add, ev_add, ev_add, ev_mul_single, ev_mul_single, ev_mul_single]
  have e : ev (fun z => (φ (z + v) + φ (z - v)) / 2) a = ev (fun z => 1 / 2 * φ (z + v) + 1 / 2 * φ (z - v)) a := by congr 1; funext z; ring
  rw [e, h]; simp only [add_zero, sub_eq_add_neg]; ring

/-- A combination with nonnegative weights. -/
def Nn (a : Alg) : Prop := ∀ φ : ℝ → ℝ, (∀ z, 0 ≤ φ z) → 0 ≤ ev φ a

theorem Nn.one : Nn 1 := fun φ h => by rw [AddMonoidAlgebra.one_def, ev_single, one_mul]; exact h 0

theorem Nn.op {a : Alg} (ha : Nn a) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (v : ℝ) : Nn (a * op α β v) := fun φ h => by
  rw [ev_op]
  exact add_nonneg (mul_nonneg hα (ha _ h)) (mul_nonneg hβ (ha _ fun z => div_nonneg (add_nonneg (h _) (h _)) zero_le_two))

theorem Nn.prod {ι : Type*} (s : Finset ι) {α β v : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i) (hβ : ∀ i ∈ s, 0 ≤ β i) : Nn (∏ i ∈ s, Wide.op (α i) (β i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nn.one
  | insert i s hi ih =>
    rw [prod_insert hi, mul_comm]
    exact (ih (fun j hj => hα j (mem_insert_of_mem hj)) fun j hj => hβ j (mem_insert_of_mem hj)).op (hα i (mem_insert_self i s)) (hβ i (mem_insert_self i s)) _

theorem Nn.mono {a : Alg} (ha : Nn a) {φ ψ : ℝ → ℝ} (h : ∀ z, φ z ≤ ψ z) : ev φ a ≤ ev ψ a := by
  have h1 := ha (fun z => 1 * ψ z + -1 * φ z) fun z => by linarith [h z]
  rw [ev_lin] at h1; linarith

/-- The characteristic function of a product. -/
theorem ev_cos {ι : Type*} (s : Finset ι) (α β v : ι → ℝ) (u : ℝ) : ev (fun z => cos (z * u)) (∏ i ∈ s, op (α i) (β i) (v i)) = ∏ i ∈ s, (α i + β i * cos (v i * u)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def, ev_single]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, mul_comm, ev_op, ih]
    have h := ev_lin (fun z => cos (z * u)) (fun _ => 0) (cos (v i * u)) 0 (∏ i ∈ s, op (α i) (β i) (v i))
    have e : (fun z => (cos ((z + v i) * u) + cos ((z - v i) * u)) / 2) = fun z => cos (v i * u) * cos (z * u) + 0 * 0 := by
      funext z; rw [add_mul, sub_mul, cos_add, cos_sub]; ring
    rw [e, h, ih]; ring

/-- Integrals over the frequency. -/
theorem ev_int (a : Alg) (f : ℝ → ℝ) (hf : ∀ z, IntegrableOn (fun u => f u * cos (z * u)) (Set.Ioi 0)) :
    IntegrableOn (fun u => f u * ev (fun z => cos (z * u)) a) (Set.Ioi 0) ∧
    ev (fun z => ∫ u in Set.Ioi (0 : ℝ), f u * cos (z * u)) a = ∫ u in Set.Ioi (0 : ℝ), f u * ev (fun z => cos (z * u)) a := by
  have e : ∀ u, f u * ev (fun z => cos (z * u)) a = ∑ c ∈ a.coeff.support, a.coeff c * (f u * cos (c * u)) := fun u => by
    rw [ev, Finsupp.sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun c _ => (hf c).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun c _ => (hf c).const_mul _]
  simp only [integral_const_mul]; rfl

/-! ## The law of the masks -/

theorem half_shift (w : ℝ) : op 0 1 w = ∑ b : Bool, (.single (w * sg b) (1 / 2) : Alg) := by
  simp [op, sg, add_comm]

theorem prod_single {ι : Type*} (s : Finset ι) (w r : ι → ℝ) : ∏ i ∈ s, (.single (w i) (r i) : Alg) = .single (∑ i ∈ s, w i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i s hi ih => rw [prod_insert hi, ih, AddMonoidAlgebra.single_mul_single, sum_insert hi, prod_insert hi]

theorem ev_signs (φ : ℝ → ℝ) (w : Fin n → ℝ) : ev φ (∏ i, op 0 1 (w i)) = Ex fun x => φ (lin w x) := by
  rw [prod_congr rfl fun i _ => half_shift (w i), prod_univ_sum, Fintype.piFinset_univ, ev_sum, Ex, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_single, ev_single, prod_const, card_univ, Fintype.card_fin, lin, one_div, inv_pow]; ring

/-- The mean over masks and signs, with a factor for each absent coordinate. -/
theorem ev_masks (φ : ℝ → ℝ) (v γ : Fin n → ℝ) (p : ℝ) :
    ev φ (∏ i, op ((1 - p) * γ i) p (v i)) = EI p fun I => (∏ i ∈ univ \ I, γ i) * Ex fun x => φ (lin (restr v I) x) := by
  have e : ∀ i, op ((1 - p) * γ i) p (v i) = p • op 0 1 (v i) + ((1 - p) * γ i) • (1 : Alg) := fun i => by
    simp only [op, smul_add, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.one_def, smul_eq_mul, mul_one, AddMonoidAlgebra.single_zero, zero_add]
    rw [show p * (1 / 2) = p / 2 by ring]; abel
  rw [prod_congr rfl fun i _ => e i, prod_add, powerset_univ, ev_sum, EI]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_smul, prod_smul, prod_const_one, prod_const, smul_mul_smul_comm, mul_one, ev_smul]
  have r1 : ∀ i ∈ I, restr v I i = v i := fun i hi => by simp [restr, hi]
  have r2 : ∀ i ∉ I, restr v I i = 0 := fun i hi => by simp [restr, hi]
  have h1 : ∏ i ∈ I, op 0 1 (v i) = ∏ i, op 0 1 (restr v I i) := by
    rw [← prod_mul_prod_compl I (fun i => op 0 1 (restr v I i)), prod_congr (s₁ := I) rfl fun i hi => show op 0 1 (restr v I i) = op 0 1 (v i) by rw [r1 i hi],
      prod_eq_one (s := Iᶜ) fun i hi => ?_, mul_one]
    rw [r2 i (mem_compl.1 hi), op, AddMonoidAlgebra.one_def, neg_zero, AddMonoidAlgebra.single_zero, zero_add, ← AddMonoidAlgebra.single_add]; norm_num
  rw [h1, ev_signs, prod_mul_distrib, prod_const, mu_eq, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]; ring

end
end Halfspace.Erasure.Wide

import Noise.Defs

/-! The density of the noise law relative to the uniform cube, and the spectral formula. -/

namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def kernel (t : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, (1 + t * sg (x i) * sg (y i))

def T (t : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  Ex fun y => kernel t x y * g y

theorem kernel_nonneg {t : ℝ} (ht : |t| ≤ 1) (x y : Cube n) : 0 ≤ kernel t x y := by
  apply prod_nonneg
  intro i _
  have h : |t * sg (x i) * sg (y i)| ≤ 1 := by simpa only [abs_mul, abs_sg, mul_one]
  linarith [(abs_le.mp h).1]

theorem kernel_comm (t : ℝ) (x y : Cube n) : kernel t x y = kernel t y x :=
  prod_congr rfl fun _ _ => by ring

theorem kernel_mean (t : ℝ) (x : Cube n) : Ex (kernel t x) = 1 := by
  unfold kernel
  rw [Ex_prod (fun i b => 1 + t * sg (x i) * sg b)]
  apply prod_eq_one
  intro i _
  simp only [sg, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem T_const (t c : ℝ) (x : Cube n) : T t (fun _ => c) x = c := by
  rw [T, Ex_mul_right, kernel_mean, one_mul]

theorem T_mono {t : ℝ} (ht : |t| ≤ 1) {f g : Cube n → ℝ} (h : ∀ y, f y ≤ g y)
    (x : Cube n) : T t f x ≤ T t g x :=
  Ex_mono fun y => mul_le_mul_of_nonneg_left (h y) (kernel_nonneg ht x y)

theorem T_nonneg {t : ℝ} (ht : |t| ≤ 1) {g : Cube n → ℝ} (h : ∀ y, 0 ≤ g y)
    (x : Cube n) : 0 ≤ T t g x := Ex_nonneg fun y => mul_nonneg (kernel_nonneg ht x y) (h y)

theorem abs_T_le {t : ℝ} (ht : |t| ≤ 1) (g : Cube n → ℝ) (x : Cube n) :
    |T t g x| ≤ T t (fun y => |g y|) x := by
  refine (abs_Ex_le _).trans (Ex_mono fun y => ?_)
  rw [abs_mul, abs_of_nonneg (kernel_nonneg ht x y)]

theorem Ex_swap (F : Cube n → Cube n → ℝ) :
    Ex (fun x => Ex (F x)) = Ex (fun y => Ex fun x => F x y) := by
  simp only [Ex, ← sum_div]
  rw [sum_comm]

theorem T_adj (t : ℝ) (f g : Cube n → ℝ) :
    Ex (fun x => f x * T t g x) = Ex (fun y => T t f y * g y) := by
  simp only [T, ← Ex_mul_left, ← Ex_mul_right]
  rw [Ex_swap]
  refine Ex_congr fun y => Ex_congr fun x => ?_
  rw [kernel_comm t x y]
  ring

theorem kernel_comp (t s : ℝ) (x z : Cube n) :
    Ex (fun y => kernel t x y * kernel s y z) = kernel (t * s) x z := by
  simp only [kernel, ← prod_mul_distrib]
  rw [Ex_prod (fun i b => (1 + t * sg (x i) * sg b) * (1 + s * sg b * sg (z i)))]
  refine prod_congr rfl fun i _ => ?_
  simp only [sg, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem T_comp (t s : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T t (T s g) x = T (t * s) g x := by
  simp only [T, ← Ex_mul_left]
  rw [Ex_swap]
  refine Ex_congr fun z => ?_
  simp only [← mul_assoc, Ex_mul_right, kernel_comp]

theorem kernel_expand (t : ℝ) (x y : Cube n) :
    kernel t x y = ∑ A : Finset (Fin n), t ^ A.card * walsh A x * walsh A y := by
  simp only [kernel, prod_one_add, powerset_univ, prod_mul_distrib, prod_const, walsh]

theorem T_expand (t : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T t g x = ∑ A : Finset (Fin n), t ^ A.card * walsh A x * coeff g A := by
  simp only [T, kernel_expand, sum_mul]
  rw [Ex_sum univ (fun A y => t ^ A.card * walsh A x * walsh A y * g y)]
  refine sum_congr rfl fun A _ => ?_
  simp only [coeff, ← Ex_mul_left]
  exact Ex_congr fun y => by ring

/-- With the uniform input, the spectral sum is the expectation of the product of
the two function values under independent sign flips of probability (1-r)/2. -/
theorem stab_eq_kernel (r : ℝ) (f : Cube n → ℝ) :
    stab r f = Ex (fun x => f x * Ex (fun y => kernel r x y * f y)) := by
  change stab r f = Ex (fun x => f x * T r f x)
  simp only [stab, T_expand, mul_sum]
  rw [Ex_sum univ (fun A x => f x * (r ^ A.card * walsh A x * coeff f A))]
  refine sum_congr rfl fun A _ => ?_
  rw [sq, ← mul_assoc, mul_right_comm]
  conv_lhs => rhs; unfold coeff
  rw [← Ex_mul_left]
  exact Ex_congr fun x => by ring

theorem stab_sq (t : ℝ) (f : Cube n → ℝ) :
    stab (t ^ 2) f = Ex (fun x => (T t f x) ^ 2) := by
  simp only [sq, ← T_adj, T_comp]
  exact stab_eq_kernel _ _

theorem stab_square_bound (t : ℝ) (f g : Cube n → ℝ) :
    2 * Ex (fun x => f x * T t g x) - Ex (fun x => g x ^ 2) ≤ stab (t ^ 2) f := by
  rw [T_adj, stab_sq, ← Ex_mul_left, ← Ex_sub]
  exact Ex_mono fun x => by nlinarith [sq_nonneg (T t f x - g x)]

end
end Halfspace.Noise

import Half.Defs

/-! # Algebra of `dot`, `lin` and `Ex` -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

section dot
variable (a b c : Fin n → ℝ) (r : ℝ)

theorem dot_comm : dot a b = dot b a := sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add_left : dot (a + b) c = dot a c + dot b c := by simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right : dot a (b + c) = dot a b + dot a c := by simp [dot, mul_add, sum_add_distrib]

theorem dot_sub_left : dot (a - b) c = dot a c - dot b c := by simp [dot, sub_mul, sum_sub_distrib]

theorem dot_sub_right : dot a (b - c) = dot a b - dot a c := by simp [dot, mul_sub, sum_sub_distrib]

theorem dot_smul_left : dot (r • a) b = r * dot a b := by simp [dot, mul_sum, mul_assoc]

theorem dot_smul_right : dot a (r • b) = r * dot a b := by simp [dot, mul_sum, mul_left_comm]

theorem dot_add_self : dot (a + b) (a + b) = dot a a + 2 * dot a b + dot b b := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm b a]; ring

theorem dot_sub_self : dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm b a]; ring

@[simp] theorem dot_zero_left : dot 0 a = 0 := by simp [dot]

@[simp] theorem dot_zero_right : dot a 0 = 0 := by simp [dot]

theorem dot_self_nonneg : 0 ≤ dot a a := sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_eq : dot a a = ∑ i, a i ^ 2 := sum_congr rfl fun _ _ => (sq _).symm

theorem dot_self_eq_zero : dot a a = 0 ↔ a = 0 := by
  rw [dot, sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _]
  simp [funext_iff]

theorem dot_cs : dot a b ^ 2 ≤ dot a a * dot b b := by
  rw [dot_self_eq, dot_self_eq]; exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_dot_le : |dot a b| ≤ √(dot a a) * √(dot b b) := by
  rw [← sqrt_mul (dot_self_nonneg a), ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (dot_cs a b)

theorem sq_le_dot (i : Fin n) : a i ^ 2 ≤ dot a a := by
  rw [dot_self_eq]; exact single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

end dot

section lin
variable (a b : Fin n → ℝ) (r : ℝ) (x : Cube n)

theorem lin_add : lin (a + b) x = lin a x + lin b x := by simp [lin, add_mul, sum_add_distrib]

theorem lin_sub : lin (a - b) x = lin a x - lin b x := by simp [lin, sub_mul, sum_sub_distrib]

theorem lin_smul : lin (r • a) x = r * lin a x := by simp [lin, mul_sum, mul_assoc]

@[simp] theorem lin_zero : lin (0 : Fin n → ℝ) x = 0 := by simp [lin]

theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

end lin

section Ex
variable (F G : Cube n → ℝ) (r : ℝ)

theorem Ex_add : Ex (fun x => F x + G x) = Ex F + Ex G := by simp [Ex, sum_add_distrib, add_div]

theorem Ex_sub : Ex (fun x => F x - G x) = Ex F - Ex G := by simp [Ex, sum_sub_distrib, sub_div]

theorem Ex_neg : Ex (fun x => -F x) = -Ex F := by simp [Ex, neg_div]

theorem Ex_mul_left : Ex (fun x => r * F x) = r * Ex F := by simp [Ex, ← mul_sum, mul_div_assoc]

theorem Ex_mul_right : Ex (fun x => F x * r) = Ex F * r := by simp [Ex, ← sum_mul, div_mul_eq_mul_div]

theorem Ex_div : Ex (fun x => F x / r) = Ex F / r := by simp only [div_eq_mul_inv, Ex_mul_right]

@[simp] theorem Ex_const : Ex (fun _ : Cube n => r) = r := by simp [Ex]

theorem Ex_sum {ι : Type*} (s : Finset ι) (F : ι → Cube n → ℝ) : Ex (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Ex (F i) := by
  simp only [Ex]; rw [sum_comm, sum_div]

variable {F G}

theorem Ex_congr (h : ∀ x, F x = G x) : Ex F = Ex G := by rw [funext h]

theorem Ex_mono (h : ∀ x, F x ≤ G x) : Ex F ≤ Ex G := by unfold Ex; gcongr; exact h _

theorem Ex_nonneg (h : ∀ x, 0 ≤ F x) : 0 ≤ Ex F := div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem abs_Ex_le (F : Cube n → ℝ) : |Ex F| ≤ Ex fun x => |F x| := by
  unfold Ex; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]; gcongr; exact abs_sum_le_sum_abs _ _

/-- Cauchy and Schwarz. -/
theorem Ex_cs (F G : Cube n → ℝ) : Ex (fun x => F x * G x) ^ 2 ≤ Ex (fun x => F x ^ 2) * Ex (fun x => G x ^ 2) := by
  unfold Ex; rw [div_pow, div_mul_div_comm, ← sq]; gcongr; exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- A mean that is positive has a point where the function is not zero. -/
theorem exists_of_Ex_ne_zero (h : Ex F ≠ 0) : ∃ x, F x ≠ 0 := by
  by_contra hc; push Not at hc; exact h (by simp [Ex, hc])

/-- The mean does not change under an involution of the cube, or any other permutation. -/
theorem Ex_equiv (e : Cube n ≃ Cube n) (F : Cube n → ℝ) : Ex (fun x => F (e x)) = Ex F := by
  unfold Ex; rw [Equiv.sum_comp e F]

end Ex

theorem k0_sq : k0 ^ 2 = 2 / π := sq_sqrt (by positivity)

theorem k0_pos : 0 < k0 := sqrt_pos.2 (by positivity)

theorem Lat.N_eq {n : ℕ → ℕ} (L : Lat n) (m : ℕ) : L.N m = dot (L.kr m) (L.kr m) := (dot_self_eq _).symm

theorem Lat.N_top {n : ℕ → ℕ} (L : Lat n) : Filter.Tendsto L.N Filter.atTop Filter.atTop := L.top

theorem Lat.N_nonneg {n : ℕ → ℕ} (L : Lat n) (m : ℕ) : 0 ≤ L.N m := sum_nonneg fun _ _ => sq_nonneg _

end Halfspace

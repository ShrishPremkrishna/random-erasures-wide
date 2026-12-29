import Half.Basic
import Half.Fourier1d

/-! # The distance to the lattice `π ℤ ^ n` -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem dpi_le_int (y : ℝ) (z : ℤ) : dpi y ≤ |y - π * z| := by
  have e : ∀ w : ℝ, |y - π * w| = π * |y / π - w| := fun w => by
    rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos]; congr 1; field_simp
  rw [dpi, e, e]; exact mul_le_mul_of_nonneg_left (round_le _ _) pi_pos.le

theorem dpi_le_abs_self (y : ℝ) : dpi y ≤ |y| := by simpa using dpi_le_int y 0

theorem dpi_add_le_add (y z : ℝ) : dpi (y + z) ≤ dpi y + dpi z := by
  refine (dpi_le_int _ (round (y / π) + round (z / π))).trans ?_
  push_cast
  rw [show y + z - π * (round (y / π) + round (z / π)) = (y - π * round (y / π)) + (z - π * round (z / π)) by ring]
  exact abs_add_le _ _

theorem dpi_neg_eq (y : ℝ) : dpi (-y) = dpi y := by
  have h : ∀ y : ℝ, dpi (-y) ≤ dpi y := fun y => by
    refine (dpi_le_int _ (-round (y / π))).trans (le_of_eq ?_)
    rw [dpi, ← abs_neg]; congr 1; push_cast; ring
  exact le_antisymm (h y) (by simpa using h (-y))

theorem dpi_eq {y : ℝ} (h : |y| ≤ π / 2) : dpi y = |y| := by
  refine le_antisymm (dpi_le_abs_self y) ?_
  unfold dpi
  generalize round (y / π) = z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have h2 : |π * (z : ℝ)| - |y| ≤ |y - π * z| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos pi_pos] at h2
    nlinarith [pi_pos]

theorem continuous_dpi : Continuous dpi := by
  have : dpi = fun y => arccos |cos y| := by
    funext y; rw [abs_cos_dpi, arccos_cos (dpi_nonneg y) ((dpi_le y).trans (by linarith [pi_pos]))]
  rw [this]; exact continuous_arccos.comp continuous_cos.abs

theorem periodic_dpi : Function.Periodic dpi π := fun y => by
  have h : ∀ y, dpi (y + π) ≤ dpi y := fun y => by
    refine (dpi_le_int _ (round (y / π) + 1)).trans (le_of_eq ?_)
    rw [dpi]; congr 1; push_cast; ring
  refine le_antisymm (h y) ?_
  refine (dpi_le_int _ (round ((y + π) / π) - 1)).trans (le_of_eq ?_)
  rw [dpi]; congr 1; push_cast; ring

/-- The triangle inequality for the length. -/
theorem sqrt_dot_add_le (a b : Fin n → ℝ) : √(dot (a + b) (a + b)) ≤ √(dot a a) + √(dot b b) := by
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (dot_self_nonneg a), sq_sqrt (dot_self_nonneg b), dot_add_self]
  linarith [(le_abs_self _).trans (abs_dot_le a b)]

theorem D_eq_dot (a : Fin n → ℝ) (t : ℝ) : D a t = √(dot (fun i => dpi (t * a i)) fun i => dpi (t * a i)) := by
  rw [D, dot_self_eq]

theorem zero_le_D (a : Fin n → ℝ) (t : ℝ) : 0 ≤ D a t := sqrt_nonneg _

theorem D_sq_eq (a : Fin n → ℝ) (t : ℝ) : D a t ^ 2 = ∑ i, dpi (t * a i) ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem D_mono_of {a b : Fin n → ℝ} {t s : ℝ} (c : Fin n → ℝ) (h : ∀ i, dpi (t * a i) ≤ dpi (s * b i) + |c i|) :
    D a t ≤ D b s + √(dot c c) := by
  have e : dot c c = dot (fun i => |c i|) fun i => |c i| := sum_congr rfl fun i _ => (abs_mul_abs_self _).symm
  rw [D_eq_dot, D_eq_dot, e]
  refine le_trans (sqrt_le_sqrt ?_) (sqrt_dot_add_le _ _)
  exact sum_le_sum fun i _ => mul_self_le_mul_self (dpi_nonneg _) (h i)

theorem D_neg_eq (a : Fin n → ℝ) (t : ℝ) : D a (-t) = D a t := by simp only [D, neg_mul, dpi_neg_eq]

theorem D_add_le (a : Fin n → ℝ) (t s : ℝ) : D a (t + s) ≤ D a t + D a s := by
  have := D_mono_of (a := a) (b := a) (t := t + s) (s := t) (fun i => dpi (s * a i)) fun i => by
    rw [add_mul, abs_of_nonneg (dpi_nonneg _)]; exact dpi_add_le_add _ _
  rwa [← D_eq_dot] at this

theorem D_sub_le (a : Fin n → ℝ) (t s : ℝ) : D a (t - s) ≤ D a t + D a s := by
  rw [sub_eq_add_neg, ← D_neg_eq a s]; exact D_add_le _ _ _

/-- Changing the vector. -/
theorem D_add_vec (a b : Fin n → ℝ) (t : ℝ) : D (a + b) t ≤ D a t + |t| * √(dot b b) := by
  refine (D_mono_of (a := a + b) (b := a) (t := t) (s := t) (t • b) fun i => ?_).trans (le_of_eq ?_)
  · rw [Pi.add_apply, mul_add, Pi.smul_apply, smul_eq_mul]
    exact (dpi_add_le_add _ _).trans (add_le_add le_rfl (dpi_le_abs_self _))
  · rw [dot_smul_left, dot_smul_right, ← mul_assoc, sqrt_mul (mul_self_nonneg t), sqrt_mul_self_eq_abs]

theorem D_smul (a : Fin n → ℝ) (r t : ℝ) : D (r • a) t = D a (t * r) := by
  simp only [D, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem D_small (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {t : ℝ} (h : ∀ i, |t * a i| ≤ π / 2) : D a t = |t| := by
  rw [D, sum_congr rfl fun i _ => by rw [dpi_eq (h i), sq_abs, mul_pow], ← mul_sum, ha, mul_one, sqrt_sq_eq_abs]

theorem continuous_D (a : Fin n → ℝ) : Continuous (D a) :=
  continuous_sqrt.comp (continuous_finsetSum _ fun _ _ => (continuous_dpi.comp (continuous_mul_const _)).pow 2)

/-- The product of the cosines is small away from the lattice. -/
theorem abs_prod_cos_le (a : Fin n → ℝ) (t : ℝ) : |∏ i, cos (t * a i)| ≤ exp (-(D a t) ^ 2 / 2) := by
  rw [abs_prod, D_sq_eq, neg_div, sum_div, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [← neg_div]; exact abs_cos_le _

end Halfspace

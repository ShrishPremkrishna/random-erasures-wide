import Wide.Interfaces
import Erasure.Moments
import Half.Cube

/-! # Moments of `T` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem zq_sq (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) : (EQ p fun I x => zq p v I x ^ 2) = 1 := by
  have h : ∀ I : Finset (Fin n), (Ex fun x => zq p v I x ^ 2) = uu p v I ^ 2 := fun I => by
    have e : ∀ x, zq p v I x ^ 2 = lin (restr v I) x ^ 2 / p := fun x => by rw [zq, div_pow, sq_sqrt hp.le]
    rw [Ex_congr e, Ex_div, Ex_sq, dot_self_eq, sum_restr v I two_ne_zero, uu_sq hp]; rfl
  rw [EQ, EI_congr h, EI_uu_sq hp hv]

theorem zq_four (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : (EQ p fun I x => zq p v I x ^ 4) ≤ 3 + B4 v / p := by
  have h : ∀ I : Finset (Fin n), (Ex fun x => zq p v I x ^ 4) = 3 * (uu p v I ^ 2 - 1) ^ 2 + 6 * uu p v I ^ 2 - 3 - 2 / p ^ 2 * ∑ i, restr v I i ^ 4 := fun I => by
    have e : ∀ x, zq p v I x ^ 4 = lin (restr v I) x ^ 4 / p ^ 2 := fun x => by rw [zq, div_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, sq_sqrt hp.le]
    rw [Ex_congr e, Ex_div, Halfspace.Ex_four, dot_self_eq, sum_restr v I two_ne_zero, uu_sq hp]
    change (3 * msq v I ^ 2 - _) / _ = _
    field_simp; ring
  have h1 : (EI p fun I => ∑ i, restr v I i ^ 4) = p * B4 v := by
    rw [EI_sum, B4, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := EI_ind p {i}
    simp only [singleton_subset_iff, card_singleton, pow_one] at h2
    have e : ∀ I : Finset (Fin n), restr v I i ^ 4 = (if i ∈ I then 1 else 0) * v i ^ 4 := fun I => by rw [restr]; split_ifs <;> simp
    rw [EI_congr e, EI_mul_right, h2]
  rw [EQ, EI_congr h, EI_sub, EI_sub, EI_add, EI_mul_left, EI_mul_left, EI_const, EI_mul_left, h1, EI_uu_sq hp hv]
  have h3 := EI_dev hp hp1 hv
  have e : 2 / p ^ 2 * (p * B4 v) = 2 * (B4 v / p) := by field_simp
  rw [e]; linarith

/-- The third absolute moment. -/
theorem zq_three (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) {M : ℝ} (hM : 0 < M) (h : 3 + B4 v / p ≤ M ^ 2) : (EQ p fun I x => |zq p v I x| ^ 3) ≤ M := by
  have h1 := EQ_mono (F := fun I x => |zq p v I x| ^ 3) (K := fun I x => M / 2 * zq p v I x ^ 2 + 1 / (2 * M) * zq p v I x ^ 4) hp.le hp1 fun I x => by
    have e : M / 2 * zq p v I x ^ 2 + 1 / (2 * M) * zq p v I x ^ 4 - |zq p v I x| ^ 3 = 1 / (2 * M) * (|zq p v I x| * (M - |zq p v I x|)) ^ 2 := by
      rw [← sq_abs (zq p v I x), show zq p v I x ^ 4 = |zq p v I x| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]; field_simp; ring
    have : 0 ≤ 1 / (2 * M) * (|zq p v I x| * (M - |zq p v I x|)) ^ 2 := by positivity
    linarith
  rw [EQ_add, EQ_mul_left, EQ_mul_left, zq_sq hp hv] at h1
  refine h1.trans ?_
  have h2 : 1 / (2 * M) * (EQ p fun I x => zq p v I x ^ 4) ≤ 1 / (2 * M) * M ^ 2 := by gcongr; exact (zq_four hp hp1 hv).trans h
  have e : 1 / (2 * M) * M ^ 2 = M / 2 := by field_simp
  linarith

theorem zq_one (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : (EQ p fun I x => |zq p v I x|) ≤ 1 := by
  have h1 := EQ_mono (F := fun I x => |zq p v I x|) (K := fun I x => 1 / 2 * zq p v I x ^ 2 + 1 / 2) hp.le hp1 fun I x => by
    rw [← sq_abs]; nlinarith [sq_nonneg (|zq p v I x| - 1)]
  rw [EQ_add, EQ_mul_left, zq_sq hp hv, EQ_const] at h1; linarith

end
end Halfspace.Erasure.Wide

import Erasure.Analytic.SignMean
import Erasure.Analytic.Conc
import Erasure.Interfaces
import Erasure.Walsh

/-!
# The noise operator at `s = 3/4` as a mean over biased bits, and two tools

`T_bias` rewrites `T s F X`, `shifted` is the shifted sign mean, `small` the small ball, `opt` the choice of the cut, `nrm_le` the mean square.
-/
namespace Halfspace.Analytic
open Real Finset Halfspace.Noise Halfspace.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-- `√(1 - s ^ 2)` for `s = 3/4`. -/
def rho : ℝ := √7 / 4

lemma rho_sq : rho ^ 2 = 7 / 16 := by rw [rho, div_pow, sq_sqrt (by norm_num)]; norm_num
lemma rho_pos : 0 < rho := by unfold rho; positivity
lemma rho_low : 0.6614 < rho := by nlinarith [rho_sq, rho_pos]
lemma rho_high : rho < 0.6615 := by nlinarith [rho_sq, rho_pos]

def bias (X : Cube n) (i : Fin n) : ℝ := 3 / 4 * sg (X i)

lemma T_bias (F : Cube n → ℝ) (X : Cube n) : T (3 / 4) F X = Eb (bias X) F := rfl

lemma unit_bias (hv : ∑ i, v i ^ 2 = 1) (X : Cube n) : Unit (fun i => v i / rho) (bias X) (9 / 16) where
  sq i := by rw [bias, mul_pow, sg_sq]; norm_num
  lt := by norm_num
  one := by
    simp only [div_pow, rho_sq]
    rw [← sum_mul, ← sum_div, hv]; norm_num

lemma four_bias (v : Fin n → ℝ) : ∑ i, (v i / rho) ^ 2 * (1 - 9 / 16) * (v i / rho) ^ 2 = 16 / 7 * B4 v := by
  rw [B4, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow, rho_sq]; ring

lemma cen_bias (v : Fin n → ℝ) (X y : Cube n) :
    cen (fun i => v i / rho) (bias X) y = (lin v y - 3 / 4 * lin v X) / rho := by
  simp only [cen, lin, bias]
  rw [mul_sum, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => by ring

lemma B4_pos (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v := by
  rcases (sum_nonneg fun i _ => by positivity : 0 ≤ B4 v).eq_or_lt with h | h
  · have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h.symm
    rw [sum_eq_zero fun i hi => by rw [pow_eq_zero_iff (by norm_num)] at *; exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (h1 i hi)] at hv
    norm_num at hv
  · exact h

/-- The mean of a shifted sign under the noise. -/
lemma shifted (hv : ∑ i, v i ^ 2 = 1) (X : Cube n) (c : ℝ) :
    |T (3 / 4) (fun y => Real.sign (lin v y + c)) X - Q1 ((3 / 4 * lin v X + c) / rho)| ≤
      6.6 / rho * √(B4 v) := by
  have hB := sqrt_pos.2 (B4_pos hv)
  have hr := rho_pos
  have h := (unit_bias hv X).sign_mean (r := 2 / rho * √(B4 v)) (by positivity) (by
    rw [four_bias, mul_pow, div_pow, rho_sq, sq_sqrt (B4_pos hv).le]; linarith)
    (-((3 / 4 * lin v X + c) / rho))
  rw [Q1_odd] at h
  have e (y : Cube n) : Real.sign (cen (fun i => v i / rho) (bias X) y - -((3 / 4 * lin v X + c) / rho)) =
      Real.sign (lin v y + c) := by
    rw [cen_bias, ← sign_smul (inv_pos.2 hr) (lin v y + c)]; congr 1; ring
  simp only [e] at h
  rw [T_bias]
  refine h.trans_eq ?_
  ring

/-- The small ball under the noise. -/
lemma small (hv : ∑ i, v i ^ 2 = 1) (X : Cube n) {t : ℝ} (ht : 0 ≤ t) :
    T (3 / 4) (fun y => if |lin v y| ≤ t then 1 else 0) X ≤ t / rho + 1.8899 * √(B4 v) := by
  have hB := sqrt_pos.2 (B4_pos hv)
  have hr := rho_pos
  have h := (unit_bias hv X).conc (r := 1.8899 * √(B4 v)) (by positivity) (by
    rw [four_bias, mul_pow, sq_sqrt (B4_pos hv).le]; linarith [B4_pos hv])
    (-(3 / 4 * lin v X / rho)) (w := t / rho) (by positivity)
  have e (y : Cube n) : ind (-(3 / 4 * lin v X / rho)) (t / rho) (cen (fun i => v i / rho) (bias X) y) =
      if |lin v y| ≤ t then 1 else 0 := by
    have : |cen (fun i => v i / rho) (bias X) y - -(3 / 4 * lin v X / rho)| = |lin v y| / rho := by
      rw [cen_bias, ← abs_of_pos hr, ← abs_div, abs_of_pos hr]; congr 1; ring
    unfold ind; rw [this]; simp only [div_le_div_iff_of_pos_right hr]
  simp only [e] at h
  exact h

/-- Small balls for uniform signs. -/
theorem small_ball (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    Ex (fun x => if |lin v x| ≤ t then (1 : ℝ) else 0) ≤ t + √(B4 v) := by
  have hB := sqrt_pos.2 (B4_pos hv)
  have hu : Unit v 0 0 := ⟨fun _ => by simp, by norm_num, by simpa using hv⟩
  have h := hu.conc (r := √(B4 v)) hB (by
    rw [sq_sqrt (B4_pos hv).le, B4]
    apply le_of_eq; rw [add_zero, one_mul]; exact sum_congr rfl fun i _ => by ring) 0 ht
  rw [Eb_zero] at h
  have e (y : Cube n) : ind 0 t (cen v 0 y) = if |lin v y| ≤ t then 1 else 0 := by
    have : cen v 0 y - 0 = lin v y := by simp [cen, lin]
    unfold ind; rw [this]
  simp only [e] at h
  exact h

/-- Uniform signs: the mean of a shifted sign. -/
theorem sign_mean_unif (hv : ∑ i, v i ^ 2 = 1) (z : ℝ) :
    |Ex (fun x => Real.sign (lin v x - z)) + Q1 z| ≤ 6.6 * √(B4 v) := by
  have hB := sqrt_pos.2 (B4_pos hv)
  have hu : Unit v 0 0 := ⟨fun _ => by simp, by norm_num, by simpa using hv⟩
  have h := hu.sign_mean (r := 2 * √(B4 v)) (by positivity) (by
    rw [mul_pow, sq_sqrt (B4_pos hv).le, B4]
    apply le_of_eq; congr 1
    · norm_num
    · exact sum_congr rfl fun i _ => by ring) z
  rw [Eb_zero] at h
  have e (y : Cube n) : cen v 0 y = lin v y := by simp [cen, lin]
  simp only [e] at h
  refine h.trans_eq ?_
  ring

/-- The choice of the cut `t`. -/
lemma opt {D E L A : ℝ} (hE : 0 ≤ E) (hL : 1 ≤ L) (hA : 0 ≤ A) (hD : D ≤ 2)
    (h : ∀ t, 0 < t → t ≤ 1 → D ≤ E + L * t + A / t) : D ≤ E + 2 * √(L * A) := by
  have hL0 : 0 < L := by linarith
  rcases hA.eq_or_lt with rfl | hA
  · rw [mul_zero, sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h (min 1 (ε / L)) (by positivity) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / L)) hL0.le
    rw [mul_div_cancel₀ _ hL0.ne'] at h2
    rw [zero_div] at h1; linarith
  · by_cases hAL : A ≤ L
    · have ht : 0 < √(A / L) := sqrt_pos.2 (by positivity)
      have h1 := h _ ht (sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact (div_le_one hL0).2 hAL⟩)
      have e1 : L * √(A / L) = √(L * A) := by
        rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have := mul_self_sqrt (show 0 ≤ A / L by positivity)
        linear_combination -L ^ 2 * this - (by field_simp : L ^ 2 * (A / L) = L * A)
      have e2 : A / √(A / L) = √(L * A) := by
        rw [← e1, div_eq_iff ht.ne']
        have := mul_self_sqrt (show 0 ≤ A / L by positivity)
        linear_combination -L * this - (by field_simp : L * (A / L) = A)
      rw [e1, e2] at h1; linarith
    · have : 1 ≤ √(L * A) := by
        rw [one_le_sqrt]; nlinarith [not_le.1 hAL]
      linarith

/-- The mean square of a function bounded by `α + β √(A x)`. -/
lemma nrm_le {G A : Cube n → ℝ} {α β a : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ x, 0 ≤ A x) (ha : Ex A ≤ a)
    (h : ∀ x, |G x| ≤ α + β * √(A x)) : nrm G ≤ α + β * √a := by
  have ha0 : 0 ≤ a := (Ex_nonneg hA).trans ha
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : Ex (fun x => √(A x)) ≤ √a := by
    refine le_sqrt_of_sq_le ?_
    have := Ex_cs (fun x => √(A x)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Ex_const, sq_sqrt (hA _)] at this
    linarith
  have h2 : Ex (fun x => G x ^ 2) ≤ Ex fun x => α ^ 2 + 2 * α * β * √(A x) + β ^ 2 * A x := Ex_mono fun x => by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h x) 2).trans_eq ?_
    rw [add_sq, mul_pow, sq_sqrt (hA x)]; ring
  rw [Ex_add (F := fun x => α ^ 2 + 2 * α * β * √(A x)), Ex_add (F := fun _ => α ^ 2), Ex_const, Ex_mul_left, Ex_mul_left] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * α * β by positivity)
  have h4 := mul_le_mul_of_nonneg_left ha (sq_nonneg β)
  have h5 := sq_sqrt ha0
  nlinarith

lemma Ex_T (F : Cube n → ℝ) (s : ℝ) : Ex (T s F) = Ex F := by
  have h := T_adj s (fun _ => 1) F
  simp only [T_const, one_mul] at h
  exact h

end
end Halfspace.Analytic

import Wide.StarMult

/-! # Moments of the multiplier: `∫ k(2x) sin^(2j) x dx` in closed form (Lemma 7.5) -/
namespace Halfspace.Erasure.Wide
open Real Finset MeasureTheory
noncomputable section

/-- `(-1)^N (e^(-y) - Σ_{j<N} (-y)^j / j!) ≥ 0`. -/
theorem exp_neg_alt (N : ℕ) : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ (-1) ^ N * (exp (-y) - ∑ j ∈ range N, (-y) ^ j / j.factorial) := by
  induction N with
  | zero => intro y _; simp [(exp_pos _).le]
  | succ N ih =>
    intro y hy
    refine mono0 (f := fun y => (-1) ^ (N + 1) * (exp (-y) - ∑ j ∈ range (N + 1), (-y) ^ j / j.factorial)) (f' := fun y => (-1) ^ N * (exp (-y) - ∑ j ∈ range N, (-y) ^ j / j.factorial))
      (fun y => ?_) ?_ (fun y hy => ih hy) hy
    · have h1 : HasDerivAt (fun y : ℝ => ∑ j ∈ range (N + 1), (-y) ^ j / j.factorial) (-∑ j ∈ range N, (-y) ^ j / j.factorial) y := by
        have h2 : ∀ j ∈ range (N + 1), HasDerivAt (fun y : ℝ => (-y) ^ j / j.factorial) (j * (-y) ^ (j - 1) * (-1) / j.factorial) y := fun j _ =>
          (((hasDerivAt_id y).neg.pow j).div_const _).congr_deriv (by simp)
        refine (HasDerivAt.fun_sum h2).congr_deriv ?_
        rw [sum_range_succ', ← sum_neg_distrib]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
        have : (j.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      refine (((hasDerivAt_id y).neg.exp.sub h1).const_mul _).congr_deriv ?_
      simp only [id_eq, Pi.neg_apply, pow_succ]; ring
    · rw [sum_range_succ']; simp

def An (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π, sin x ^ n
def Dn (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π, x ^ 2 * sin x ^ n

theorem An_step (n : ℕ) : An (n + 2) = (n + 1) / (n + 2) * An n := by
  rw [An, An, integral_sin_pow]; simp

theorem An_one : An 1 = 2 := by simp [An, integral_sin]; norm_num

theorem Dn_step (n : ℕ) : (n + 2) * Dn (n + 2) = (n + 1) * Dn n - 2 / (n + 2) * An (n + 2) := by
  have hn : (n + 2 : ℝ) ≠ 0 := by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => -(x ^ 2 * (sin x ^ (n + 1) * cos x)) + 2 / (n + 2) * (x * sin x ^ (n + 2)))
    (f' := fun x => (n + 2) * (x ^ 2 * sin x ^ (n + 2)) - (n + 1) * (x ^ 2 * sin x ^ n) + 2 / (n + 2) * sin x ^ (n + 2)) (fun x _ => by
      refine (((hasDerivAt_pow 2 x).mul (((hasDerivAt_sin x).pow (n + 1)).mul (hasDerivAt_cos x))).neg.add (((hasDerivAt_id x).mul ((hasDerivAt_sin x).pow (n + 2))).const_mul (2 / (n + 2 : ℝ)))).congr_deriv ?_
      have := cos_sq' x
      simp only [id, Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, show 2 - 1 = 1 by norm_num]
      push_cast
      field_simp
      linear_combination (-(n + 1 : ℝ) * (n + 2) * x ^ 2 * sin x ^ n) * this) (by apply Continuous.intervalIntegrable; fun_prop)
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π := fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)), intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [sin_pi, sin_zero] at h
  change (n + 2 : ℝ) * Dn (n + 2) - (n + 1) * Dn n + 2 / (n + 2) * An (n + 2) = _ at h
  simp at h; linarith

theorem Dn_one : Dn 1 = π ^ 2 - 4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => -(x ^ 2 * cos x) + 2 * (x * sin x) + 2 * cos x) (f' := fun x => x ^ 2 * sin x ^ 1) (fun x _ => by
    refine (((hasDerivAt_pow 2 x).mul (hasDerivAt_cos x)).neg.add (((hasDerivAt_id x).mul (hasDerivAt_sin x)).const_mul 2) |>.add ((hasDerivAt_cos x).const_mul 2)).congr_deriv ?_
    simp only [id]; push_cast; ring) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [Dn, h]; simp; ring

/-- The continuous form of `k(2x) sin^(n+1) x`, `n = 2j - 1`. -/
def Fn (n : ℕ) (x : ℝ) : ℝ := x ^ 2 * (sin x + (π - x) * cos x) * sin x ^ n / π

theorem Fn_eq (n : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < π) : Fn n x = kk x * sin x ^ (n + 2) := by
  have := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have := pi_pos.ne'
  rw [Fn, kk, pow_add]; field_simp

theorem Fn_int (n : ℕ) : 2 * ∫ x in (0 : ℝ)..π, Fn n x = 2 / ((n + 1) * π) * ((n + 4) * Dn (n + 1) - π ^ 2 * An (n + 1)) := by
  have hp := pi_pos.ne'
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π := fun f hf => hf.intervalIntegrable _ _
  -- the first moment by reflection
  have hX : ∫ x in (0 : ℝ)..π, x * sin x ^ (n + 1) = π / 2 * An (n + 1) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun x => x * sin x ^ (n + 1)) π
    simp only [sin_pi_sub, sub_self, sub_zero] at h1
    have h2 : ∫ x in (0 : ℝ)..π, (π - x) * sin x ^ (n + 1) = π * An (n + 1) - ∫ x in (0 : ℝ)..π, x * sin x ^ (n + 1) := by
      rw [An, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
      exact intervalIntegral.integral_congr fun x _ => by ring
    linarith
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => x ^ 2 * (π - x) * sin x ^ (n + 1) / (n + 1) / π)
    (f' := fun x => Fn n x - ((n + 4) / ((n + 1) * π) * (x ^ 2 * sin x ^ (n + 1)) - 2 / (n + 1) * (x * sin x ^ (n + 1)))) (fun x _ => by
      refine ((((((hasDerivAt_pow 2 x).mul ((hasDerivAt_id x).const_sub π)).mul ((hasDerivAt_sin x).pow (n + 1)))).div_const (n + 1 : ℝ)).div_const π).congr_deriv ?_
      simp only [id, Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel, Fn, show 2 - 1 = 1 by norm_num]; push_cast; field_simp; ring) (by apply Continuous.intervalIntegrable; unfold Fn; fun_prop)
  rw [intervalIntegral.integral_sub (ii _ (by unfold Fn; fun_prop)) (ii _ (by fun_prop)), intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hX] at h
  change (∫ x in (0 : ℝ)..π, Fn n x) - ((n + 4) / ((n + 1) * π) * Dn (n + 1) - 2 / (n + 1) * (π / 2 * An (n + 1))) = _ at h
  simp at h
  have h3 : ∫ x in (0 : ℝ)..π, Fn n x = (n + 4) / ((n + 1) * π) * Dn (n + 1) - 2 / (n + 1) * (π / 2 * An (n + 1)) := by linarith
  rw [h3]; field_simp

theorem Dn_val {n : ℕ} {α β γ α' β' : ℝ} (hA : An (n + 2) = γ) (hD : Dn n = α * π ^ 2 - β) (h1 : α' = (n + 1) / (n + 2) * α) (h2 : β' = (n + 1) / (n + 2) * β + 2 * γ / (n + 2) ^ 2) :
    Dn (n + 2) = α' * π ^ 2 - β' := by
  have h := Dn_step n
  have hn : (n + 2 : ℝ) ≠ 0 := by positivity
  rw [hA, hD] at h
  rw [h1, h2]
  refine mul_left_cancel₀ hn (h.trans ?_)
  field_simp; ring

theorem Fn_val {n : ℕ} {α β γ : ℝ} (hA : An (n + 1) = γ) (hD : Dn (n + 1) = α * π ^ 2 - β) :
    2 * ∫ x in (0 : ℝ)..π, Fn n x = 2 / (n + 1) * ((n + 4) * α - γ) * π - 2 * (n + 4) / (n + 1) * β * (1 / π) := by
  have hp := pi_pos.ne'
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [Fn_int, hA, hD]; field_simp; ring

/-- The moments from the first to the tenth, rounded: up for even `j`, down for odd `j`. -/
theorem moments : 59511 / 25000 ≤ 2 * (∫ x in (0 : ℝ)..π, Fn 0 x) ∧ 2 * (∫ x in (0 : ℝ)..π, Fn 2 x) ≤ 29 / 16 ∧ 151987 / 100000 ≤ 2 * (∫ x in (0 : ℝ)..π, Fn 4 x) ∧
    2 * (∫ x in (0 : ℝ)..π, Fn 6 x) ≤ 834 / 625 ∧ 120349 / 100000 ≤ 2 * (∫ x in (0 : ℝ)..π, Fn 8 x) ∧ 2 * (∫ x in (0 : ℝ)..π, Fn 10 x) ≤ 1381 / 1250 ∧
    20539 / 20000 ≤ 2 * (∫ x in (0 : ℝ)..π, Fn 12 x) ∧ 2 * (∫ x in (0 : ℝ)..π, Fn 14 x) ≤ 48177 / 50000 ∧ 91057 / 100000 ≤ 2 * (∫ x in (0 : ℝ)..π, Fn 16 x) ∧
    2 * (∫ x in (0 : ℝ)..π, Fn 18 x) ≤ 21637 / 25000 := by
  have hp := pi_pos
  have i1 : 1 / π ≤ 1 / 3.141592 := by gcongr; exact pi_gt_d6.le
  have i2 : 1 / 3.141593 ≤ 1 / π := by gcongr; exact pi_lt_d6.le
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have a1 := An_one
  have d1 : Dn 1 = 1 * π ^ 2 - 4 := by rw [Dn_one]; ring
  have a3 : An 3 = 4 / 3 := by rw [An_step 1, a1]; norm_num
  have d3 : Dn 3 = 2 / 3 * π ^ 2 - 80 / 27 := Dn_val a3 d1 (by norm_num) (by norm_num)
  have a5 : An 5 = 16 / 15 := by rw [An_step 3, a3]; norm_num
  have d5 : Dn 5 = 8 / 15 * π ^ 2 - 8288 / 3375 := Dn_val a5 d3 (by norm_num) (by norm_num)
  have a7 : An 7 = 32 / 35 := by rw [An_step 5, a5]; norm_num
  have d7 : Dn 7 = 16 / 35 * π ^ 2 - 826624 / 385875 := Dn_val a7 d5 (by norm_num) (by norm_num)
  have a9 : An 9 = 256 / 315 := by rw [An_step 7, a7]; norm_num
  have d9 : Dn 9 = 128 / 315 * π ^ 2 - 60144128 / 31255875 := Dn_val a9 d7 (by norm_num) (by norm_num)
  have a11 : An 11 = 512 / 693 := by rw [An_step 9, a9]; norm_num
  have d11 : Dn 11 = 256 / 693 * π ^ 2 - 14656485376 / 8320313925 := Dn_val a11 d9 (by norm_num) (by norm_num)
  have a13 : An 13 = 2048 / 3003 := by rw [An_step 11, a11]; norm_num
  have d13 : Dn 13 = 1024 / 3003 * π ^ 2 - 9956961611776 / 6093243231075 := Dn_val a13 d11 (by norm_num) (by norm_num)
  have a15 : An 15 = 4096 / 6435 := by rw [An_step 13, a13]; norm_num
  have d15 : Dn 15 = 2048 / 6435 * π ^ 2 - 3997559750656 / 2611389956175 := Dn_val a15 d13 (by norm_num) (by norm_num)
  have a17 : An 17 = 65536 / 109395 := by rw [An_step 15, a15]; norm_num
  have d17 : Dn 17 = 32768 / 109395 * π ^ 2 - 18537906668437504 / 12829758854687775 := Dn_val a17 d15 (by norm_num) (by norm_num)
  have a19 : An 19 = 131072 / 230945 := by rw [An_step 17, a17]; norm_num
  have d19 : Dn 19 = 65536 / 230945 * π ^ 2 - 13415112655063482368 / 9777701776033716525 := Dn_val a19 d17 (by norm_num) (by norm_num)
  norm_num at i1 i2 p1 p2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fn_val a1 d1]; norm_num; linarith
  · rw [Fn_val a3 d3]; norm_num; linarith
  · rw [Fn_val a5 d5]; norm_num; linarith
  · rw [Fn_val a7 d7]; norm_num; linarith
  · rw [Fn_val a9 d9]; norm_num; linarith
  · rw [Fn_val a11 d11]; norm_num; linarith
  · rw [Fn_val a13 d13]; norm_num; linarith
  · rw [Fn_val a15 d15]; norm_num; linarith
  · rw [Fn_val a17 d17]; norm_num; linarith
  · rw [Fn_val a19 d19]; norm_num; linarith

end
end Halfspace.Erasure.Wide

import Wide.StarTest
import Wide.StarSel
import Wide.StarDamp

/-! # The error of the derivative against `H` at one frequency (Section 7) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The band. -/
def TS (b : ℝ) : ℝ := 2 * π / √b

theorem TS_pos {b : ℝ} (hb : 0 < b) : 0 < TS b := by unfold TS; positivity

/-- The sum over all levels from 3. -/
theorem all_levels {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), σ ^ (S.card - 3) * ∏ i ∈ S, w i ≤ 1 / 6 * (∑ i, w i) ^ 3 * exp (σ * ∑ i, w i) := by
  set W := ∑ i, w i with hW
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => hw i
  rcases hW0.eq_or_lt with h | h
  · refine (sum_nonpos fun S hS => ?_).trans (by positivity)
    have hS := (mem_filter.1 hS).2
    obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
    have : w i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h.symm i (mem_univ i)
    rw [prod_eq_zero hi this, mul_zero]
  · have h1 : ∑ i, √(w i / W) ^ 2 = 1 := by
      rw [sum_congr rfl fun i _ => sq_sqrt (div_nonneg (hw i) h.le), ← sum_div, ← hW, div_self h.ne']
    have h2 := level_sum (by norm_num : (0 : ℝ) ≤ 1 / 6) hσ h.le (wt_one h1)
    refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h2
    rw [mul_one, prod_congr rfl fun i _ => sq_sqrt (div_nonneg (hw i) h.le), prod_div_distrib, prod_const]; field_simp

/-- The size of one selected factor. -/
theorem factor_sq (hp : 0 < p) (hp1 : p ≤ 1 / 20) (u : ℝ) : (u * (sinc (u / √p) / fc p (u / √p))) ^ 2 ≤ 2 * (1 - |ph p u|) := by
  have hf := fc_range hp hp1 (u / √p)
  have e : ph p u = fc p (u / √p) := rfl
  have h1 : u * (sinc (u / √p) / fc p (u / √p)) = hh p u / fc p (u / √p) := by rw [hh_eq hp]; ring
  rw [h1, e, abs_of_nonneg (by linarith), div_pow, div_le_iff₀ (by have : 0 < fc p (u / √p) := by linarith
                                                                   positivity), hh, mul_pow, sq_sqrt hp.le, sin_sq]
  unfold fc
  set c := cos (u / √p)
  have h2 := cos_le_one (u / √p)
  have h3 : 0 ≤ p * (1 - c) := mul_nonneg hp.le (by linarith)
  have h4 : 1 - 2 * (p * (1 - c)) ≤ (1 - p * (1 - c)) ^ 2 := by nlinarith [sq_nonneg (p * (1 - c))]
  have h5 : 1 + c ≤ 2 * (1 - p * (1 - c)) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 h3]

theorem err_one (hp : 0 < p) (hp1 : p ≤ 1 / 20) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (hb : 0 < B4 v / p) {t : ℝ} (ht : 0 < t) (hN : exp (-t ^ 2 / 2) ≤ phi p v t) :
    √(ErA p v (TS (B4 v / p)) t) ≤ (B4 v / p * t ^ 2 / 24 / √6 + t * √(B4 v / p) / 4) * (t ^ 3 * exp (-(23 / 50 * t ^ 2)))
      + km (t / TS (B4 v / p)) * (phi p v t - exp (-t ^ 2 / 2)) * (√((2 * damp p v t) ^ 3 / 6) * exp (2 / 25 * damp p v t)) := by
  set b := B4 v / p with hbd
  have hT := TS_pos hb
  set e := exp (-t ^ 2 / 2) with he
  have he0 : 0 < e := exp_pos _
  set k := km (t / TS b) with hk
  have k0 : 0 ≤ k := km_nn _
  have k1 : k ≤ 1 := km_le _
  have k2 : 1 - k ≤ b * t ^ 2 / 24 := by
    refine (km_quad (div_pos ht hT)).trans (le_of_eq ?_)
    rw [TS, div_div_eq_mul_div, div_pow, mul_pow t, sq_sqrt hb.le]; field_simp; ring
  set x : Fin n → ℝ := fun i => t * v i / √p with hx
  set A : Finset (Fin n) → ℝ := fun S => ∏ i ∈ S, sinc (x i) / fc p (x i) with hA
  have hf := fun i => fc_range hp hp1 (x i)
  have A1 : ∀ S, |A S| ≤ 1 := fun S => by rw [hA, abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ratio_le hp hp1 (x i)
  have A2 : ∀ S, 0 ≤ 1 - A S := fun S => by linarith [(abs_le.1 (A1 S)).2]
  have split : ∀ S : Finset (Fin n), (∏ i ∈ S, sinc (t * v i / √p)) * ∏ i ∈ univ \ S, ph p (t * v i) = phi p v t * A S := fun S => by
    have h1 := prod_sdiff (subset_univ S) (f := fun i => ph p (t * v i))
    have h2 : (∏ i ∈ S, ph p (t * v i)) * A S = ∏ i ∈ S, sinc (x i) := by
      rw [hA, ← prod_mul_distrib]; refine prod_congr rfl fun i _ => ?_
      change fc p (x i) * _ = _
      have : fc p (x i) ≠ 0 := by have := hf i; linarith
      field_simp
    rw [phi, ← h1, mul_assoc, h2]; ring
  have h0 : √(ErA p v (TS b) t) = NA v t fun S => k * (phi p v t * A S) - e := by
    rw [ErA, NA]; congr 1; refine sum_congr rfl fun S _ => ?_
    rw [pr_eq hp, split]; simp only [he, hk]; ring
  rw [h0]
  set R := k * (phi p v t - e) with hR
  have R0 : 0 ≤ R := mul_nonneg k0 (by linarith)
  have h1 : (NA v t fun S => k * (phi p v t * A S) - e) ≤ NA v t fun S => ((1 - k) * e + (1 - A S) * e) + R * |A S| := by
    refine NA_mono v t fun S _ => ?_
    have h2 : k * (phi p v t * A S) - e = R * A S - (k * (1 - A S) * e + (1 - k) * e) := by rw [hR]; ring
    have h4 : |R * A S| = R * |A S| := by rw [abs_mul, abs_of_nonneg R0]
    have h5 : 0 ≤ k * (1 - A S) * e + (1 - k) * e := by
      have := A2 S
      have : 0 ≤ 1 - k := by linarith
      positivity
    have h6 : k * (1 - A S) * e ≤ 1 * (1 - A S) * e := by have := A2 S; gcongr
    rw [h2]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h5, h4]; linarith
  have hB := B4_nonneg v
  have q3 : e * exp (1 * t ^ 2 / 25) = exp (-(23 / 50 * t ^ 2)) := by rw [he, ← exp_add]; congr 1; ring
  refine h1.trans ((NA_add _ _ _ _).trans (add_le_add ((NA_add _ _ _ _).trans ?_) ?_))
  · have k1 := NA_le v ht.le (F := fun _ => (1 - k) * e) (G := fun _ => 1) (D := ((1 - k) * e) ^ 2) (ρ := 1) (by positivity) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 6) (fun S _ => by simp) (wt_one hv)
    have k2' := NA_le v ht.le (F := fun S => (1 - A S) * e) (G := fun S => ∑ i ∈ S, v i ^ 2) (D := t ^ 2 / (8 * p) * e ^ 2) (ρ := 1) (K := B4 v / 2) (by positivity) zero_le_one (by positivity)
      (fun S _ => by
        have a1 := sel_le hp hp1 S x
        have a2 : (∑ i ∈ S, x i ^ 2) / 8 = t ^ 2 / (8 * p) * ∑ i ∈ S, v i ^ 2 := by
          rw [mul_sum, sum_div]; refine sum_congr rfl fun i _ => ?_
          rw [hx]; simp only; rw [div_pow, sq_sqrt hp.le]; field_simp
        rw [a2] at a1
        rw [one_pow, mul_one, mul_pow]
        calc _ ≤ (t ^ 2 / (8 * p) * ∑ i ∈ S, v i ^ 2) * e ^ 2 := by gcongr
          _ = _ := by ring)
      (fun m => (wt_mark hv (fun i => sq_nonneg (v i)) m).trans (le_of_eq (by rw [B4]; congr 2; exact sum_congr rfl fun i _ => by ring)))
    have q1 : √(((1 - k) * e) ^ 2 * (1 / 6) * 1 ^ 3) = (1 - k) * e / √6 := by
      rw [one_pow, mul_one, sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg (by linarith) he0.le), sqrt_div zero_le_one, sqrt_one]; ring
    have q2 : √(t ^ 2 / (8 * p) * e ^ 2 * (B4 v / 2) * 1 ^ 3) = t * e * √b / 4 := by
      rw [show t ^ 2 / (8 * p) * e ^ 2 * (B4 v / 2) * 1 ^ 3 = (t * e / 4) ^ 2 * b by rw [hbd]; field_simp; ring, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]; ring
    rw [q1] at k1; rw [q2] at k2'
    refine (add_le_add k1 k2').trans ?_
    calc _ = ((1 - k) / √6 + t * √b / 4) * (t ^ 3 * (e * exp (1 * t ^ 2 / 25))) := by ring
      _ ≤ _ := by rw [q3]; gcongr
  · set μ := damp p v t with hμ
    set m : Fin n → ℝ := fun i => 2 * (1 - |ph p (t * v i)|) with hm
    have m0 : ∀ i, 0 ≤ m i := fun i => (sq_nonneg _).trans (factor_sq hp hp1 (t * v i))
    have ms : ∑ i, m i = 2 * μ := by rw [hm, ← mul_sum, hμ, damp]
    have h2 := all_levels m0 (by norm_num : (0 : ℝ) ≤ 2 / 25)
    rw [ms] at h2
    have μ0 : 0 ≤ 2 * μ := ms ▸ sum_nonneg fun i _ => m0 i
    change _ ≤ R * _
    clear_value R
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow R, mul_pow √_, sq_sqrt (by positivity), ← exp_natCast_mul]
    calc _ ≤ R ^ 2 * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (2 / 25 : ℝ) ^ (S.card - 3) * ∏ i ∈ S, m i := by
          rw [mul_sum]; refine sum_le_sum fun S _ => ?_
          have h3 : (t ^ S.card * ∏ i ∈ S, v i) ^ 2 * A S ^ 2 ≤ ∏ i ∈ S, m i := by
            rw [← mul_pow, hA, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_pow]
            exact prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => factor_sq hp hp1 (t * v i)
          calc _ = R ^ 2 * ((2 / 25 : ℝ) ^ (S.card - 3) * ((t ^ S.card * ∏ i ∈ S, v i) ^ 2 * A S ^ 2)) := by rw [mul_pow R, sq_abs]; ring
            _ ≤ _ := by gcongr
      _ ≤ R ^ 2 * (1 / 6 * (2 * μ) ^ 3 * exp (2 / 25 * (2 * μ))) := by gcongr
      _ = _ := by rw [show ((2 : ℕ) : ℝ) * (2 / 25 * μ) = 2 / 25 * (2 * μ) by push_cast; ring]; ring

end
end Halfspace.Erasure.Wide

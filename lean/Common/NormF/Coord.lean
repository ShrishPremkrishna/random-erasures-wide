import Common.CaseQ
import Erasure.Analytic.AbsMean

/-! # The case F, one frequency 

`p = 1`: the factors are cosines. The damping, the product formula for the region above `b ^ (-1/4)`, and the third error below it. -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ}

theorem ph_one (u : ℝ) : ph 1 u = cos u := by simp [ph]
theorem hh_one (u : ℝ) : hh 1 u = sin u := by simp [hh]

theorem abs_cos_le (x : ℝ) : |cos x| ≤ 1 - x ^ 2 / 2 + x ^ 4 / 10 := by
  have key : ∀ x : ℝ, 0 ≤ x → |cos x| ≤ 1 - x ^ 2 / 2 + x ^ 4 / 10 := fun x hx => by
    refine abs_le'.2 ⟨(cos_upper4 x).trans (by have : 0 ≤ x ^ 4 := by positivity
                                               linarith), ?_⟩
    rcases le_total x (π / 2) with h | h
    · have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
      nlinarith [sq_nonneg (x ^ 2 - 5 / 2)]
    · have h1 := sin_le (x := x - π / 2) (by linarith)
      rw [sin_sub_pi_div_two] at h1
      nlinarith [sq_nonneg (x ^ 2 - 3.8), sq_nonneg (x - 1.92), pi_gt_d2]
  have := key |x| (abs_nonneg x)
  rwa [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring] at this

variable {v : Fin n → ℝ}

/-- The damping in the case F. -/
theorem damp_F (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : t ^ 2 / 2 - B4 v * t ^ 4 / 10 ≤ damp 1 v t := by
  have h : ∀ i, (t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 10 ≤ 1 - |ph 1 (t * v i)| := fun i => by
    rw [ph_one]; linarith [abs_cos_le (t * v i)]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib, B4]; congr 1
  · rw [show t ^ 2 / 2 = t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  · rw [show (∑ i, v i ^ 4) * t ^ 4 / 10 = t ^ 4 / 10 * ∑ i, v i ^ 4 by ring, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- `|φ| ≤ e ^ (-μ)`. -/
theorem phi_abs_le (v : Fin n → ℝ) (p t : ℝ) : |phi p v t| ≤ exp (-damp p v t) := by
  rw [phi, abs_prod, damp, ← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by linarith [add_one_le_exp (-(1 - |ph p (t * v i)|))]

/-- The product formula. -/
theorem prod_F (v : Fin n → ℝ) (t : ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (1 / 10 : ℝ) ^ (S.card - 3) * pr 1 v S t ^ 2 ≤ 1000 * exp (-(9 / 10 * damp 1 v t)) := by
  have h1 : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (1 / 10 : ℝ) ^ (S.card - 3) * pr 1 v S t ^ 2 =
      1000 * ((∏ i ∈ S, sin (t * v i) ^ 2 / 10) * ∏ i ∈ univ \ S, cos (t * v i) ^ 2) := fun S hS => by
    have hS := (mem_filter.1 hS).2
    have e : (1 / 10 : ℝ) ^ S.card = (1 / 10) ^ 3 * (1 / 10) ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
    have e2 : ∏ i ∈ S, sin (t * v i) ^ 2 / 10 = (1 / 10) ^ S.card * (∏ i ∈ S, sin (t * v i)) ^ 2 := by
      rw [← prod_pow, ← prod_const, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by ring
    rw [e2, e, prod_pow, pr]; simp only [ph_one, hh_one]; ring
  rw [sum_congr rfl h1]
  refine (sum_le_univ_sum_of_nonneg fun S => by positivity).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 := prod_add (fun i => sin (t * v i) ^ 2 / 10) (fun i => cos (t * v i) ^ 2) (univ : Finset (Fin n))
  rw [powerset_univ] at h2
  rw [← h2, damp, mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [ph_one]
  have h3 := sin_sq_add_cos_sq (t * v i)
  have h4 := abs_cos_le_one (t * v i)
  have h5 : cos (t * v i) ^ 2 ≤ |cos (t * v i)| := by rw [← sq_abs]; nlinarith [abs_nonneg (cos (t * v i))]
  linarith [add_one_le_exp (-(9 / 10 * (1 - |cos (t * v i)|)))]

/-- The third error in the case F, below `b ^ (-1/4)`. -/
theorem third_F (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, v i ^ 2 ≤ 1 / 80) {t : ℝ} (ht : 0 < t) (hb : B4 v * t ^ 4 ≤ 1) :
    (NN v t fun S => (∏ i ∈ univ \ S, ph 1 (t * v i)) - exp (-t ^ 2 / 2)) ≤
      (B4 v * t ^ 4 / 3 * √(1 / 6) + √(3 / 640) * √(B4 v) * t ^ 2) * (t ^ 3 * exp (-(1 / 3 * t ^ 2))) := by
  simp only [ph_one]
  have hB := B4_nonneg v
  set b := B4 v with hbd
  set e := exp (-t ^ 2 / 2) with he
  have he0 : 0 < e := exp_pos _
  have hx4 : ∀ i, (t * v i) ^ 4 ≤ 1 := fun i => by
    refine le_trans ?_ hb
    rw [mul_pow, mul_comm]; gcongr
    exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
  have hx2 : ∀ i, (t * v i) ^ 2 ≤ 1 := fun i => by nlinarith [hx4 i, sq_nonneg (t * v i)]
  have hx1 : ∀ i, |t * v i| ≤ 1 := fun i => by have := hx2 i; rwa [← sq_abs, sq_le_one_iff₀ (abs_nonneg _)] at this
  have hx2' : ∀ i, (t * v i) ^ 2 ≤ t ^ 2 / 80 := fun i => by
    rw [mul_pow]; have := mul_le_mul_of_nonneg_left (hs i) (sq_nonneg t); linarith
  -- one coordinate
  set E : Fin n → ℝ := fun i => exp (-(t * v i) ^ 2 / 2) with hE
  have E0 : ∀ i, 0 < E i := fun i => exp_pos _
  have E1 : ∀ i, E i ≤ 1 := fun i => exp_le_one_iff.2 (by have := sq_nonneg (t * v i); linarith)
  have E2 : ∀ i, 1 - E i ≤ (t * v i) ^ 2 / 2 := fun i => by have := add_one_le_exp (-(t * v i) ^ 2 / 2); simp only [hE]; linarith
  set a : Fin n → ℝ := fun i => cos (t * v i) / E i with ha
  have a1 : ∀ i, |a i| ≤ 1 ∧ 1 - a i ≤ (t * v i) ^ 4 / 3 := fun i => by
    have h1 := Analytic.cos_low (x := t * v i) ((hx1 i).trans (by linarith [pi_gt_three]))
    have h2 := cos_le_quartic (y := t * v i) ((hx1 i).trans_lt (by linarith [pi_gt_three]))
    have h3 : cos (t * v i) ≤ E i := h2.trans (exp_le_exp.2 (by have : 0 ≤ (t * v i) ^ 4 := by positivity
                                                                linarith))
    have h4 : 0 ≤ cos (t * v i) := le_trans (mul_nonneg (exp_pos _).le (by linarith [hx4 i])) h1
    refine ⟨?_, ?_⟩
    · rw [ha, abs_of_nonneg (div_nonneg h4 (E0 i).le)]; exact (div_le_one (E0 i)).2 h3
    · have : 1 - (t * v i) ^ 4 / 3 ≤ a i := (le_div_iff₀ (E0 i)).2 (by rw [mul_comm]; exact h1)
      linarith
  -- the Gaussian outside `S`
  set g : Finset (Fin n) → ℝ := fun S => ∏ i ∈ S, exp ((t * v i) ^ 2 / 2) with hg
  have g0 : ∀ S, 0 < g S := fun S => prod_pos fun i _ => exp_pos _
  have hall : ∏ i, E i = e := by
    rw [he, hE, ← exp_sum]; congr 1
    rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hgS : ∀ S, (∏ i ∈ S, E i) * g S = 1 := fun S => by
    rw [hg, ← prod_mul_distrib]; exact prod_eq_one fun i _ => by rw [hE, ← exp_add]; simp [neg_div]
  have hout : ∀ S, ∏ i ∈ univ \ S, E i = e * g S := fun S => by
    have h1 := prod_sdiff (subset_univ S) (f := E)
    rw [hall] at h1; rw [← h1, mul_assoc, hgS, mul_one]
  have split : (NN v t fun S => (∏ i ∈ univ \ S, cos (t * v i)) - e) ≤ NN v t fun S => b * t ^ 4 / 3 * e * g S + e * g S * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2) := by
    refine NN_mono v t fun S _ => ?_
    have h1 : ∏ i ∈ univ \ S, cos (t * v i) = e * g S * ∏ i ∈ univ \ S, a i := by
      rw [← hout, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by rw [ha]; have := (E0 i).ne'; field_simp
    have h2 := prod_bounds (univ \ S) (a := a) fun i => (a1 i).1
    have h3 : ∑ i ∈ univ \ S, (1 - a i) ≤ b * t ^ 4 / 3 := by
      refine (sum_le_sum fun i _ => (a1 i).2).trans ((sum_le_univ_sum_of_nonneg fun i => by positivity).trans (le_of_eq ?_))
      rw [hbd, B4, sum_mul, sum_div]; exact sum_congr rfl fun i _ => by ring
    have h4 := prod_bounds S (a := E) fun i => by rw [abs_of_pos (E0 i)]; exact E1 i
    have h5 : ∑ i ∈ S, (1 - E i) ≤ t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2 := by
      rw [mul_sum]; exact sum_le_sum fun i _ => (E2 i).trans (le_of_eq (by ring))
    have h6 : e = e * g S * ∏ i ∈ S, E i := by rw [mul_assoc, mul_comm (g S), hgS, mul_one]
    have hG : 0 < e * g S := mul_pos he0 (g0 S)
    have k1 : e * g S * (1 - ∏ i ∈ univ \ S, a i) ≤ e * g S * (b * t ^ 4 / 3) := by gcongr; exact h2.2.trans h3
    have k2 : e * g S * (1 - ∏ i ∈ S, E i) ≤ e * g S * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2) := by gcongr; exact h4.2.trans h5
    have k3 : 0 ≤ e * g S * (1 - ∏ i ∈ univ \ S, a i) := mul_nonneg hG.le (by linarith [(abs_le.1 h2.1).2])
    have k4 : 0 ≤ e * g S * (1 - ∏ i ∈ S, E i) := mul_nonneg hG.le (by linarith [(abs_le.1 h4.1).2])
    rw [h1, abs_le]; constructor <;> linarith
  -- the geometric bound
  set r := min (exp (t ^ 2 / 80)) (exp 1) with hr
  have r0 : 0 < r := lt_min (exp_pos _) (exp_pos _)
  have hgr : ∀ S : Finset (Fin n), g S ^ 2 ≤ r ^ S.card := fun S => by
    rw [hg, ← prod_pow, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [← exp_natCast_mul]
    exact le_min (exp_le_exp.2 (by push_cast; linarith [hx2' i])) (exp_le_exp.2 (by push_cast; linarith [hx2 i]))
  refine split.trans ((NN_add _ _ _ _).trans ?_)
  have k1 := NN_le v ht.le (F := fun S => b * t ^ 4 / 3 * e * g S) (G := fun _ => 1) (D := (b * t ^ 4 / 3 * e) ^ 2) (ρ := r) (by positivity) r0.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (fun S _ => by rw [mul_pow, mul_one]; gcongr; exact hgr S) (wt_one hv)
  have hB6 : ∑ i, v i ^ 2 * v i ^ 4 ≤ 1 / 80 * b := by
    rw [hbd, B4, mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (by positivity)
  have k2 := NN_le v ht.le (F := fun S => e * g S * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2)) (G := fun S => S.card * ∑ i ∈ S, v i ^ 4)
    (D := e ^ 2 * (t ^ 4 / 4)) (ρ := r) (K := 3 / 2 * (1 / 80 * b)) (by positivity) r0.le (by positivity)
    (fun S _ => by
      have h1 := sum_sq_le S fun i => v i ^ 2
      have h2 : ∑ i ∈ S, (v i ^ 2) ^ 2 = ∑ i ∈ S, v i ^ 4 := sum_congr rfl fun i _ => by ring
      rw [h2] at h1
      calc _ = e ^ 2 * (t ^ 4 / 4) * g S ^ 2 * (∑ i ∈ S, v i ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact hgr S)
    (fun m => (wt_mark2 hv (fun i => by positivity : ∀ i, 0 ≤ v i ^ 4) m).trans (by gcongr))
  have q0 : e * √(r ^ 3) * exp (r * t ^ 2 / 20) ≤ exp (-(1 / 3 * t ^ 2)) := by
    have h1 : √(r ^ 3) ≤ exp (3 * t ^ 2 / 160) := by
      refine sqrt_le_iff.2 ⟨(exp_pos _).le, ?_⟩
      calc r ^ 3 ≤ exp (t ^ 2 / 80) ^ 3 := by gcongr; exact min_le_left _ _
        _ = _ := by rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : r ≤ 2.7182818286 := (min_le_right _ _).trans exp_one_lt_d9.le
    have h3 : r * t ^ 2 ≤ 2.7182818286 * t ^ 2 := by gcongr
    calc _ ≤ e * exp (3 * t ^ 2 / 160) * exp (r * t ^ 2 / 20) := by gcongr
      _ = exp (-t ^ 2 / 2 + 3 * t ^ 2 / 160 + r * t ^ 2 / 20) := by rw [exp_add, exp_add]
      _ ≤ _ := exp_le_exp.2 (by have := sq_nonneg t; linarith)
  have q1 : √((b * t ^ 4 / 3 * e) ^ 2 * (1 / 6) * r ^ 3) = b * t ^ 4 / 3 * e * √(1 / 6) * √(r ^ 3) := by
    rw [sqrt_mul (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  have q2 : √(e ^ 2 * (t ^ 4 / 4) * (3 / 2 * (1 / 80 * b)) * r ^ 3) = e * t ^ 2 * (√(3 / 640) * √b) * √(r ^ 3) := by
    rw [sqrt_mul (by positivity), show e ^ 2 * (t ^ 4 / 4) * (3 / 2 * (1 / 80 * b)) = (e * t ^ 2) ^ 2 * (3 / 640 * b) by ring, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), sqrt_mul (by norm_num)]
  rw [q1] at k1; rw [q2] at k2
  refine (add_le_add k1 k2).trans ?_
  calc _ = (b * t ^ 4 / 3 * √(1 / 6) + √(3 / 640) * √b * t ^ 2) * (t ^ 3 * (e * √(r ^ 3) * exp (r * t ^ 2 / 20))) := by ring
    _ ≤ _ := by gcongr

end
end Halfspace.Erasure.OP

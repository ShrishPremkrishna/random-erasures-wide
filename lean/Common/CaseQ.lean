import Common.Err
import Common.Gauss

/-! # The case Q, one frequency -/
namespace Halfspace.Erasure.OP
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem cos_upper4 (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    set h : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x with hh
    have hd : ∀ x, HasDerivAt h (sin x - (x - x ^ 3 / 6)) x := fun x => by
      refine ((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 x).div_const 24) |>.sub (hasDerivAt_cos x)).congr_deriv ?_
      push_cast; ring
    have hm : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hd x).deriv]; linarith [sin_gt_sub_cube hx]
    have := hm (Set.mem_Ici.2 le_rfl) hx hx
    simp only [hh, cos_zero] at this; norm_num at this; linarith
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [cos_neg] at this; exact this.trans (le_of_eq (by ring))

/-- One coordinate, from above. -/
theorem ph_upper (hp : 0 < p) (u : ℝ) : ph p u ≤ exp (-(u ^ 2 / 2) + u ^ 4 / (24 * p)) := by
  have h1 := cos_upper4 (u / √p)
  have e2 : (u / √p) ^ 2 = u ^ 2 / p := by rw [div_pow, sq_sqrt hp.le]
  have e4 : (u / √p) ^ 4 = u ^ 4 / p ^ 2 := by rw [show (u / √p) ^ 4 = ((u / √p) ^ 2) ^ 2 by ring, e2]; ring
  rw [e2, e4] at h1
  have h2 : p * (1 - cos (u / √p)) ≥ p * (u ^ 2 / p / 2 - u ^ 4 / p ^ 2 / 24) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h3 : p * (u ^ 2 / p / 2 - u ^ 4 / p ^ 2 / 24) = u ^ 2 / 2 - u ^ 4 / (24 * p) := by field_simp
  rw [h3] at h2
  have h4 := add_one_le_exp (-(p * (1 - cos (u / √p))))
  rw [ph]
  refine (by linarith : _ ≤ exp (-(p * (1 - cos (u / √p))))).trans (exp_le_exp.2 (by linarith))

/-- One coordinate, from below. -/
theorem ph_lower (hp : 0 < p) (hp1 : p ≤ 1 / 200) (u : ℝ) : exp (-(u ^ 2 / 2)) ≤ ph p u := by
  set x := u / √p with hx
  have e2 : u ^ 2 = p * x ^ 2 := by rw [hx, div_pow, sq_sqrt hp.le]; field_simp
  rw [ph, e2]
  have hq : ∀ w : ℝ, 0 ≤ w → exp (-w) ≤ 1 - w + w ^ 2 / 2 := fun w hw => by
    have h1 := quadratic_le_exp_of_nonneg hw
    rw [exp_neg]
    refine (inv_le_iff_one_le_mul₀' (exp_pos _)).2 ?_
    have h2 : 0 ≤ 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
    calc (1 : ℝ) ≤ (1 + w + w ^ 2 / 2) * (1 - w + w ^ 2 / 2) := by nlinarith [sq_nonneg (w ^ 2)]
      _ ≤ _ := by gcongr
  rcases le_total (x ^ 2) 29 with h | h
  · have h1 := cos_lower6 x
    have h2 := hq (p * x ^ 2 / 2) (by positivity)
    have h3 : x ^ 6 / 720 ≤ (1 / 24 - p / 8) * x ^ 4 := by
      have : x ^ 6 = x ^ 2 * x ^ 4 := by ring
      rw [this]
      have h4 : x ^ 2 / 720 ≤ 1 / 24 - p / 8 := by linarith
      have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ x ^ 4)
      linarith
    have h5 : p * (1 - cos x) ≤ p * (x ^ 2 / 2 - p / 8 * x ^ 4) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    calc _ ≤ _ := h2
      _ = 1 - p * (x ^ 2 / 2 - p / 8 * x ^ 4) := by ring
      _ ≤ _ := by linarith
  · have h1 : exp (-(p * x ^ 2 / 2)) ≤ exp (-(29 / 2 * p)) := exp_le_exp.2 (by nlinarith)
    have h2 := hq (29 / 2 * p) (by positivity)
    have h3 : p * (1 - cos x) ≤ p * 2 := by gcongr; linarith [neg_one_le_cos x]
    nlinarith

variable {v : Fin n → ℝ}

theorem phi_lower (hp : 0 < p) (hp1 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : exp (-t ^ 2 / 2) ≤ phi p v t := by
  have h1 : exp (-t ^ 2 / 2) = ∏ i, exp (-((t * v i) ^ 2 / 2)) := by
    rw [← exp_sum]; congr 1
    rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h1, phi]; exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ph_lower hp hp1 _

theorem phi_upper (hp : 0 < p) (hp1 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : phi p v t ≤ exp (-t ^ 2 / 2 + B4 v / p * t ^ 4 / 24) := by
  have h1 : exp (-t ^ 2 / 2 + B4 v / p * t ^ 4 / 24) = ∏ i, exp (-((t * v i) ^ 2 / 2) + (t * v i) ^ 4 / (24 * p)) := by
    rw [← exp_sum]; congr 1
    rw [sum_add_distrib, B4]; congr 1
    · rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
    · rw [show (∑ i, v i ^ 4) / p * t ^ 4 / 24 = t ^ 4 / (24 * p) * ∑ i, v i ^ 4 by field_simp, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h1, phi]; exact prod_le_prod₀ (fun _ _ => (exp_pos _).le.trans (ph_lower hp hp1 _)) fun i _ => ph_upper hp _

/-- The damping in the case Q. -/
theorem damp_lower (hp : 0 < p) (hp1 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : t ^ 2 / 2 - B4 v / p * t ^ 4 / 24 ≤ damp p v t := by
  have h : ∀ i, (t * v i) ^ 2 / 2 - (t * v i) ^ 4 / (24 * p) ≤ 1 - |ph p (t * v i)| := fun i => by
    rw [abs_of_nonneg ((exp_pos _).le.trans (ph_lower hp hp1 _)), ph]
    have h1 := cos_upper4 (t * v i / √p)
    have e2 : (t * v i / √p) ^ 2 = (t * v i) ^ 2 / p := by rw [div_pow, sq_sqrt hp.le]
    have e4 : (t * v i / √p) ^ 4 = (t * v i) ^ 4 / p ^ 2 := by rw [show (t * v i / √p) ^ 4 = ((t * v i / √p) ^ 2) ^ 2 by ring, e2]; ring
    rw [e2, e4] at h1
    have h2 : p * (1 - cos (t * v i / √p)) ≥ p * ((t * v i) ^ 2 / p / 2 - (t * v i) ^ 4 / p ^ 2 / 24) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    have h3 : p * ((t * v i) ^ 2 / p / 2 - (t * v i) ^ 4 / p ^ 2 / 24) = (t * v i) ^ 2 / 2 - (t * v i) ^ 4 / (24 * p) := by field_simp
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib, B4]; congr 1
  · rw [show t ^ 2 / 2 = t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
  · rw [show (∑ i, v i ^ 4) / p * t ^ 4 / 24 = t ^ 4 / (24 * p) * ∑ i, v i ^ 4 by field_simp, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- The third error in the case Q, in the norm at one frequency. -/
theorem third_Q (hp : 0 < p) (hp1 : p ≤ 1 / 200) (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, v i ^ 2 ≤ 5 / 2 * p) {t : ℝ} (ht : 0 < t) :
    (NN v t fun S => (∏ i ∈ univ \ S, ph p (t * v i)) - exp (-t ^ 2 / 2)) ≤
      (B4 v / p * t ^ 4 / 24 * √(1 / 6) * exp (t ^ 2 / 20) + 51 / 50 * p * √(B4 v / p) * t ^ 2 * exp (103 / 100 * t ^ 2 / 20)) * (t ^ 3 * exp (-t ^ 2 / 2 + B4 v / p * t ^ 4 / 24)) := by
  set b := B4 v / p with hb
  have hb0 : 0 ≤ b := div_nonneg (B4_nonneg v) hp.le
  set e := exp (-t ^ 2 / 2) with he
  set E := exp (-t ^ 2 / 2 + b * t ^ 4 / 24) with hE
  have hE0 : 0 < E := exp_pos _
  have hph : ∀ i, 1 - 2 * p ≤ ph p (t * v i) := fun i => by rw [ph]; have := neg_one_le_cos (t * v i / √p); nlinarith
  have hph1 : ∀ i, |ph p (t * v i)| ≤ 1 := fun i => abs_le.2 ⟨by linarith [hph i], by rw [ph]; have := cos_le_one (t * v i / √p); nlinarith⟩
  have hpp : ∀ i, 0 < ph p (t * v i) := fun i => by linarith [hph i]
  have hφl := phi_lower hp hp1 hv t
  have hφu := phi_upper hp hp1 hv t
  have h12 : 0 < 1 - 2 * p := by linarith
  set r := (1 - 2 * p)⁻¹ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 103 / 100 := by
    have : (1 - 2 * p)⁻¹ ≤ (99 / 100)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    calc r ≤ ((99 / 100)⁻¹) ^ 2 := by rw [hr]; gcongr
      _ ≤ _ := by norm_num
  -- the two parts
  have split : (NN v t fun S => (∏ i ∈ univ \ S, ph p (t * v i)) - e) ≤ NN v t fun S => b * t ^ 4 / 24 * E + E * (1 - 2 * p)⁻¹ ^ S.card * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2) := by
    refine NN_mono v t fun S _ => ?_
    set q := ∏ i ∈ univ \ S, ph p (t * v i)
    have hq : (∏ i ∈ S, ph p (t * v i)) * q = phi p v t := by rw [phi, ← prod_mul_prod_compl S, compl_eq_univ_sdiff]
    have q0 : 0 < q := prod_pos fun i _ => hpp i
    have s0 : 0 < ∏ i ∈ S, ph p (t * v i) := prod_pos fun i _ => hpp i
    have s1 := prod_bounds S hph1
    have s2 : (1 - 2 * p) ^ S.card ≤ ∏ i ∈ S, ph p (t * v i) := by
      rw [← prod_const]; exact prod_le_prod₀ (fun _ _ => h12.le) fun i _ => hph i
    have s3 : ∑ i ∈ S, (1 - ph p (t * v i)) ≤ t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun i _ => ?_
      have h1 := one_sub_sq_div_two_le_cos (x := t * v i / √p)
      have h2 : p * (1 - cos (t * v i / √p)) ≤ p * ((t * v i / √p) ^ 2 / 2) := by gcongr; linarith
      rw [div_pow, sq_sqrt hp.le] at h2
      rw [ph]; refine (by linarith : _ ≤ p * ((t * v i) ^ 2 / p / 2)).trans (le_of_eq (by field_simp))
    have h1 : q ≤ E * (1 - 2 * p)⁻¹ ^ S.card := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ ≤ q * ∏ i ∈ S, ph p (t * v i) := by gcongr
        _ = phi p v t := by rw [mul_comm, hq]
        _ ≤ E := hφu
    have h2 : q - phi p v t ≤ E * (1 - 2 * p)⁻¹ ^ S.card * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2) := by
      calc q - phi p v t = q * (1 - ∏ i ∈ S, ph p (t * v i)) := by rw [← hq]; ring
        _ ≤ _ := by
          refine mul_le_mul h1 (s1.2.trans s3) (by linarith [(abs_le.1 s1.1).2]) (by positivity)
    have h3 : phi p v t - e ≤ b * t ^ 4 / 24 * E := by
      have h4 : e = E * exp (-(b * t ^ 4 / 24)) := by rw [hE, he, ← exp_add]; congr 1; ring
      have h5 := add_one_le_exp (-(b * t ^ 4 / 24))
      have h6 : E * (-(b * t ^ 4 / 24) + 1) ≤ e := by rw [h4]; gcongr
      linarith
    have h7 : phi p v t ≤ q := by rw [← hq]; exact mul_le_of_le_one_left q0.le (abs_le.1 s1.1).2
    rw [abs_of_nonneg (by linarith)]; linarith
  refine split.trans ((NN_add _ _ _ _).trans ?_)
  have k1 := NN_le v ht.le (F := fun _ => b * t ^ 4 / 24 * E) (G := fun _ => 1) (D := (b * t ^ 4 / 24 * E) ^ 2) (ρ := 1) (by positivity) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 6) (fun S _ => by simp) (wt_one hv)
  have hB6 : ∑ i, v i ^ 2 * v i ^ 4 ≤ 5 / 2 * p * B4 v := by
    rw [B4, mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (by positivity)
  have k2 := NN_le v ht.le (F := fun S => E * (1 - 2 * p)⁻¹ ^ S.card * (t ^ 2 / 2 * ∑ i ∈ S, v i ^ 2)) (G := fun S => S.card * ∑ i ∈ S, v i ^ 4)
    (D := E ^ 2 * (t ^ 4 / 4)) (ρ := r) (K := 3 / 2 * (5 / 2 * p * B4 v)) (by positivity) hr0.le (by have := B4_nonneg v; positivity)
    (fun S _ => by
      have h1 := sum_sq_le S fun i => v i ^ 2
      have h2 : ∑ i ∈ S, (v i ^ 2) ^ 2 = ∑ i ∈ S, v i ^ 4 := sum_congr rfl fun i _ => by ring
      rw [h2] at h1
      have h3 : r ^ S.card = ((1 - 2 * p)⁻¹ ^ S.card) ^ 2 := by rw [hr, ← pow_mul, ← pow_mul, mul_comm 2 S.card]
      rw [h3]
      calc _ = E ^ 2 * (t ^ 4 / 4) * ((1 - 2 * p)⁻¹ ^ S.card) ^ 2 * (∑ i ∈ S, v i ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr)
    (fun m => (wt_mark2 hv (fun i => by positivity : ∀ i, 0 ≤ v i ^ 4) m).trans (by gcongr))
  have q1 : √((b * t ^ 4 / 24 * E) ^ 2 * (1 / 6) * 1 ^ 3) = b * t ^ 4 / 24 * E * √(1 / 6) := by
    rw [one_pow, mul_one, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  have q2 : √(E ^ 2 * (t ^ 4 / 4) * (3 / 2 * (5 / 2 * p * B4 v)) * r ^ 3) ≤ E * t ^ 2 * (51 / 50 * p * √b) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hBb : B4 v = p * b := by rw [hb]; field_simp
    have h1 : r ^ 3 ≤ (103 / 100) ^ 3 := by gcongr
    calc _ ≤ E ^ 2 * (t ^ 4 / 4) * (3 / 2 * (5 / 2 * p * B4 v)) * (103 / 100) ^ 3 := by have := B4_nonneg v; gcongr
      _ = (15 / 16 * (103 / 100) ^ 3) * (E ^ 2 * t ^ 4 * p ^ 2 * b) := by rw [hBb]; ring
      _ ≤ (51 / 50) ^ 2 * (E ^ 2 * t ^ 4 * p ^ 2 * b) := by gcongr; norm_num
      _ = (51 / 50) ^ 2 * (E ^ 2 * t ^ 4 * p ^ 2 * √b ^ 2) := by rw [sq_sqrt hb0]
      _ = _ := by ring
  rw [q1] at k1
  have k3 := k2.trans (mul_le_mul q2 (by gcongr : t ^ 3 * exp (r * t ^ 2 / 20) ≤ t ^ 3 * exp (103 / 100 * t ^ 2 / 20)) (by positivity) (by positivity))
  refine (add_le_add k1 k3).trans (le_of_eq ?_)
  rw [one_mul]; ring

end
end Halfspace.Erasure.OP

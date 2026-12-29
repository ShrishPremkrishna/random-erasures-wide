import Half.Defs

/-! # Integrals of one variable, and bounds for the cosine -/

namespace Halfspace

open Real MeasureTheory Filter Topology

/-! ### Bounds for the cosine -/

lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) {b : ℝ}
    (hf : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f' x) : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f x := by
  intro x hx hb
  have hm : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    have := interior_subset hy
    exact hf y this.1 this.2
  exact h0.trans (hm ⟨le_rfl, hx.trans hb⟩ ⟨hx, hb⟩ hx)

lemma tan_quartic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : cos y * (y + y ^ 3 / 3) ≤ sin y := by
  have hs : ∀ y, 0 ≤ y → y ≤ π / 2 → 0 ≤ sin y := fun y a b => sin_nonneg_of_nonneg_of_le_pi a (by linarith)
  have hc : ∀ y, 0 ≤ y → y ≤ π / 2 → 0 ≤ cos y := fun y a b => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b
  have p := le_of_deriv_nonneg (f := fun y => sin y * (1 + y ^ 2 / 3) - y * cos y)
    (f' := fun y => y ^ 2 * cos y / 3 + 5 * y / 3 * sin y) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_sin y).mul (((hasDerivAt_pow 2 y).div_const 3).const_add 1)).sub
        ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => by have := hs y a b; have := hc y a b; positivity)
  have q := le_of_deriv_nonneg (f := fun y => sin y - cos y * (y + y ^ 3 / 3))
    (f' := fun y => y * (sin y * (1 + y ^ 2 / 3) - y * cos y)) (b := π / 2)
    (fun y => by
      have h := (hasDerivAt_sin y).sub
        ((hasDerivAt_cos y).mul ((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 3)))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg a (p y a b)) y h0 h1
  linarith

/-- the bound with the fourth-order term, on the closed interval -/
theorem cos_le_quartic' {y : ℝ} (h : |y| ≤ π / 2) : cos y ≤ exp (-y ^ 2 / 2 - y ^ 4 / 12) := by
  have q := le_of_deriv_nonneg (f := fun y => 1 - cos y * exp (y ^ 2 / 2 + y ^ 4 / 12))
    (f' := fun y => (sin y - cos y * (y + y ^ 3 / 3)) * exp (y ^ 2 / 2 + y ^ 4 / 12)) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_cos y).mul
        (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 12)).exp).const_sub 1
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg (by linarith [tan_quartic a b]) (exp_pos _).le)
      |y| (abs_nonneg y) h
  rw [cos_abs, sq_abs, show |y| ^ 4 = y ^ 4 from Even.pow_abs (by decide) y] at q
  rw [show -y ^ 2 / 2 - y ^ 4 / 12 = -(y ^ 2 / 2 + y ^ 4 / 12) by ring, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith

theorem cos_le_quartic {y : ℝ} (h : |y| < π / 2) : cos y ≤ exp (-y ^ 2 / 2 - y ^ 4 / 12) := cos_le_quartic' h.le

lemma sin_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have c1 : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ cos x := fun _ => one_sub_sq_div_two_le_cos
  have s1 := fun x hx => le_of_deriv_nonneg (f := fun y => sin y - (y - y ^ 3 / 6)) (f' := fun y => cos y - (1 - y ^ 2 / 2)) (b := x)
    (fun y => by
      have h := (hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y _ _ => by have := c1 y; linarith) x hx le_rfl
  have c2 := fun x hx => le_of_deriv_nonneg (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
      (f' := fun y => sin y - (y - y ^ 3 / 6)) (b := x)
      (fun y => by
        have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
        refine h.congr_deriv ?_
        simp; ring) (by simp) (fun y hy _ => s1 y hy) x hx le_rfl
  have := le_of_deriv_nonneg (f := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (b := x)
    (fun y => by
      have h := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y hy _ => c2 y hy) x hx le_rfl
  linarith

lemma cos_lower6 (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := le_of_deriv_nonneg (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (b := |x|)
    (fun y => by
      have h := (hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y hy _ => by linarith [sin_upper hy]) |x| (abs_nonneg x) le_rfl
  rw [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 from Even.pow_abs (by decide) x,
    show |x| ^ 6 = x ^ 6 from Even.pow_abs (by decide) x] at this
  linarith

theorem cos_ge_quartic {y : ℝ} (h : |y| ≤ 1) : exp (-y ^ 2 / 2 - y ^ 4 / 6) ≤ cos y := by
  have q := le_of_deriv_nonneg (f := fun y => cos y * exp (y ^ 2 / 2 + y ^ 4 / 6) - 1)
    (f' := fun y => (cos y * (y + 2 * y ^ 3 / 3) - sin y) * exp (y ^ 2 / 2 + y ^ 4 / 6)) (b := 1)
    (fun y => by
      have h := ((hasDerivAt_cos y).mul
        (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 6)).exp).sub_const 1
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg (by
        have h1 := mul_le_mul_of_nonneg_right (cos_lower6 y) (by positivity : 0 ≤ y + 2 * y ^ 3 / 3)
        have h2 := sin_upper a
        have h3 : 0 ≤ y ^ 3 * (1 - y ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        have h4 : 0 ≤ y ^ 7 * (1 - y ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        have h5 : 0 ≤ y ^ 7 := by positivity
        nlinarith) (exp_pos _).le)
      |y| (abs_nonneg y) h
  rw [cos_abs, sq_abs, show |y| ^ 4 = y ^ 4 from Even.pow_abs (by decide) y] at q
  rw [show -y ^ 2 / 2 - y ^ 4 / 6 = -(y ^ 2 / 2 + y ^ 4 / 6) by ring, exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  linarith

lemma dpi_nonneg (y : ℝ) : 0 ≤ dpi y := abs_nonneg _

lemma dpi_le (y : ℝ) : dpi y ≤ π / 2 := by
  have h := abs_sub_round (y / π)
  have e : y - π * round (y / π) = π * (y / π - round (y / π)) := by field_simp
  rw [dpi, e, abs_mul, abs_of_pos pi_pos]
  nlinarith [pi_pos]

lemma abs_cos_dpi (y : ℝ) : |cos y| = cos (dpi y) := by
  have h : |cos (dpi y)| = |cos y| := by
    rw [dpi, cos_abs, mul_comm, cos_sub_int_mul_pi, abs_mul]
    simp
  rw [← h, abs_of_nonneg]
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [dpi_nonneg y, pi_pos]) (dpi_le y)

theorem abs_cos_le (y : ℝ) : |cos y| ≤ exp (-(dpi y) ^ 2 / 2) := by
  rw [abs_cos_dpi]
  refine (cos_le_quartic' (by rw [abs_of_nonneg (dpi_nonneg y)]; exact dpi_le y)).trans (exp_le_exp.2 ?_)
  have : 0 ≤ dpi y ^ 4 := by positivity
  linarith

/-! ### Two integer formulas -/

/-- `(1 - cos (j u)) / (1 - cos u)` as a trigonometric polynomial -/
noncomputable def fej : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | (n + 2), u => 2 * fej (n + 1) u - fej n u + 2 * cos ((n + 1 : ℕ) * u)

lemma fej_mul (u : ℝ) : ∀ n : ℕ, (1 - cos u) * fej n u = 1 - cos (n * u)
  | 0 => by simp [fej]
  | 1 => by simp [fej]
  | (n + 2) => by
    have h1 := fej_mul u n
    have h2 := fej_mul u (n + 1)
    have e1 : ((n + 2 : ℕ) : ℝ) * u = (n + 1 : ℕ) * u + u := by push_cast; ring
    have e2 : (n : ℝ) * u = (n + 1 : ℕ) * u - u := by push_cast; ring
    rw [e2, cos_sub] at h1
    rw [e1, cos_add, fej]
    linear_combination 2 * h2 - h1

lemma fej_cont : ∀ n : ℕ, Continuous (fej n)
  | 0 => by simp only [show fej 0 = fun _ => 0 from rfl]; exact continuous_const
  | 1 => by simp only [show fej 1 = fun _ => 1 from rfl]; exact continuous_const
  | (n + 2) => by
    have h1 := fej_cont n
    have h2 := fej_cont (n + 1)
    rw [show fej (n + 2) = fun u => 2 * fej (n + 1) u - fej n u + 2 * cos ((n + 1 : ℕ) * u) from rfl]
    fun_prop

lemma int_cos_nat (n : ℕ) (hn : n ≠ 0) : ∫ u in (0 : ℝ)..π, cos (n * u) = 0 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun u => cos u) this]
  simp [integral_cos, sin_nat_mul_pi]

lemma fej_int : ∀ n : ℕ, ∫ u in (0 : ℝ)..π, fej n u = n * π
  | 0 => by simp [fej]
  | 1 => by simp [fej]
  | (n + 2) => by
    have h1 := fej_int n
    have h2 := fej_int (n + 1)
    have i1 := (fej_cont n).intervalIntegrable 0 π (μ := volume)
    have i2 := (fej_cont (n + 1)).intervalIntegrable 0 π (μ := volume)
    have i3 : IntervalIntegrable (fun u => 2 * cos ((n + 1 : ℕ) * u)) volume 0 π :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [fej]
    rw [intervalIntegral.integral_add ((i2.const_mul 2).sub i1) i3, intervalIntegral.integral_sub (i2.const_mul 2) i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos_nat _ (by omega), h1, h2]
    push_cast; ring

lemma cos_lt_one {u : ℝ} (h : u ∈ Set.Ioo 0 π) : cos u < 1 := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1
  rwa [cos_zero] at this

lemma int_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Set.Ioo a b, f u = g u) :
    ∫ u in a..b, f u = ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem natAbs_eq_int (j : ℤ) : |(j : ℝ)| = (1 / π) * ∫ u in (0 : ℝ)..π, (1 - cos (j * u)) / (1 - cos u) := by
  have h : ∫ u in (0 : ℝ)..π, (1 - cos (j * u)) / (1 - cos u) = ∫ u in (0 : ℝ)..π, fej j.natAbs u := by
    refine int_congr pi_pos.le fun u hu => ?_
    have := cos_lt_one hu
    have e : cos (j * u) = cos (j.natAbs * u) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice (j : ℝ) with h | h <;> rw [h]
      rw [neg_mul, cos_neg]
    rw [div_eq_iff (by linarith), e, ← fej_mul]; ring
  rw [h, fej_int, Nat.cast_natAbs, Int.cast_abs]
  field_simp

/-- `sin (n u) cot (u/2)` as a trigonometric polynomial -/
noncomputable def cfe : ℕ → ℝ → ℝ
  | 0, _ => 0
  | (n + 1), u => cfe n u + (cos ((n + 1 : ℕ) * u) + cos (n * u))

lemma cfe_mul (u : ℝ) : ∀ n : ℕ, sin (u / 2) * cfe n u = sin (n * u) * cos (u / 2)
  | 0 => by simp [cfe]
  | (n + 1) => by
    have h1 := cfe_mul u n
    have e1 : ((n + 1 : ℕ) : ℝ) * u = n * u + 2 * (u / 2) := by push_cast; ring
    rw [cfe, mul_add, h1, e1, sin_add, cos_add, sin_two_mul, cos_two_mul]
    have := sin_sq_add_cos_sq (u / 2)
    linear_combination (-2 * cos (u / 2) * sin (n * u)) * this

lemma cfe_cont : ∀ n : ℕ, Continuous (cfe n)
  | 0 => by simp only [show cfe 0 = fun _ => 0 from rfl]; exact continuous_const
  | (n + 1) => by
    have h1 := cfe_cont n
    rw [show cfe (n + 1) = fun u => cfe n u + (cos ((n + 1 : ℕ) * u) + cos (n * u)) from rfl]
    fun_prop

lemma cfe_int : ∀ n : ℕ, n ≠ 0 → ∫ u in (0 : ℝ)..π, cfe n u = π
  | 0 => by simp
  | 1 => by
    intro _
    simp only [cfe]
    rw [intervalIntegral.integral_congr (g := fun u => cos u + 1) (by intro u _; simp)]
    rw [intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _) (by simp)]
    simp
  | (n + 2) => by
    intro _
    have h1 := cfe_int (n + 1) (by omega)
    have i1 := (cfe_cont (n + 1)).intervalIntegrable 0 π (μ := volume)
    have i2 : ∀ m : ℕ, IntervalIntegrable (fun u => cos (m * u)) volume 0 π :=
      fun m => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [show cfe (n + 2) = fun u => cfe (n + 1) u + (cos ((n + 2 : ℕ) * u) + cos ((n + 1 : ℕ) * u)) from rfl]
    rw [intervalIntegral.integral_add i1 ((i2 _).add (i2 _)), intervalIntegral.integral_add (i2 _) (i2 _), h1,
      int_cos_nat _ (by omega), int_cos_nat _ (by omega)]
    ring

lemma sin_half_pos {u : ℝ} (h : u ∈ Set.Ioo 0 π) : 0 < sin (u / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2, pi_pos])

lemma sign_nat_int (n : ℕ) (hn : n ≠ 0) : ∫ u in (0 : ℝ)..π, sin (n * u) * cot (u / 2) = π := by
  refine (int_congr pi_pos.le fun u hu => ?_).trans (cfe_int n hn)
  have := sin_half_pos hu
  rw [cot_eq_cos_div_sin, ← mul_div_assoc, div_eq_iff this.ne', ← cfe_mul]; ring

theorem sign_eq_int (j : ℤ) : Real.sign (j : ℝ) = (1 / π) * ∫ u in (0 : ℝ)..π, sin (j * u) * cot (u / 2) := by
  rcases lt_trichotomy j 0 with h | h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    have e : (j : ℝ) = -(n : ℝ) := by
      have : j = -(n : ℤ) := by omega
      rw [this]; push_cast; ring
    have hn0 : n ≠ 0 := by omega
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [e, Real.sign_of_neg (by linarith)]
    simp only [neg_mul, sin_neg]
    rw [intervalIntegral.integral_neg, sign_nat_int n hn0]
    field_simp
  · subst h; simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.le
    have e : (j : ℝ) = (n : ℝ) := by rw [hn]; push_cast; ring
    have hn0 : n ≠ 0 := by omega
    rw [e, Real.sign_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0), sign_nat_int n hn0]
    field_simp

/-! ### The cosecant -/

lemma hasDerivAt_cosec {u : ℝ} (hu : 0 < u) (hs : sin u ≠ 0) :
    HasDerivAt (fun u => 1 / u - cos u / sin u) (1 / sin u ^ 2 - 1 / u ^ 2) u := by
  have h := ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu.ne').sub ((hasDerivAt_cos u).div (hasDerivAt_sin u) hs)
  refine h.congr_deriv ?_
  have := sin_sq_add_cos_sq u
  simp only [id]
  field_simp
  linear_combination u ^ 2 * this

lemma cosec_nonneg {u : ℝ} (hu : 0 < u) (hs : 0 < sin u) : 0 ≤ 1 / sin u ^ 2 - 1 / u ^ 2 := by
  have : sin u ≤ u := sin_le hu.le
  rw [sub_nonneg]; gcongr

lemma cosec_contAt : ContinuousWithinAt (fun u => 1 / u - cos u / sin u) (Set.Ioi 0) 0 := by
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ 1 / u - cos u / sin u ∧ 1 / u - cos u / sin u ≤ u := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hs : u - u ^ 3 / 4 < sin u := by
      have := sin_gt_sub_cube hu.1; have := pow_pos hu.1 3; linarith
    have hs0 : 0 < sin u := by nlinarith [hu.1, hu.2, mul_pos hu.1 hu.1, pow_pos hu.1 3, mul_lt_mul'' hu.2 hu.2 hu.1.le hu.1.le]
    have c1 := one_sub_sq_div_two_le_cos (x := u)
    have t := tan_quartic hu.1.le (by linarith [hu.2, pi_gt_three])
    have c0 : 0 ≤ cos u := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hu.1, pi_pos]) (by linarith [hu.2, pi_gt_three])
    have s1 : sin u ≤ u := sin_le hu.1.le
    rw [div_sub_div _ _ hu.1.ne' hs0.ne']
    have hu0 := hu.1
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.2]
    constructor
    · refine div_nonneg ?_ (by positivity)
      have : 0 ≤ cos u * u ^ 3 := by positivity
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      have a := mul_le_mul_of_nonneg_left c1 hu0.le
      have b := mul_le_mul_of_nonneg_left hs.le (by positivity : 0 ≤ u * u)
      have : u ^ 5 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu.2.le (by norm_num)
      nlinarith
  rw [ContinuousWithinAt]
  simp only [div_zero, sin_zero, sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

lemma cosec_integrable : IntegrableOn (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) (Set.Ioc 0 (π / 2)) := by
  have hs : ∀ u : ℝ, 0 < u → u ≤ π / 2 → 0 < sin u := fun u a b => sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun u => 1 / u - cos u / sin u) ?_
    (fun u hu => hasDerivAt_cosec hu.1 (hs u hu.1 hu.2.le).ne') (fun u hu => cosec_nonneg hu.1 (hs u hu.1 hu.2.le))
  intro u hu
  rcases hu.1.eq_or_lt with h | h
  · subst h
    exact (continuousWithinAt_Ioi_iff_Ici.1 cosec_contAt).mono Set.Icc_subset_Ici_self
  · exact (hasDerivAt_cosec h (hs u h hu.2).ne').continuousAt.continuousWithinAt

theorem int_cosec : ∫ u in (0 : ℝ)..(π / 2), (1 / sin u ^ 2 - 1 / u ^ 2) = 2 / π := by
  have hs : ∀ u : ℝ, 0 < u → u ≤ π / 2 → 0 < sin u := fun u a b => sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  have h2 : 0 < π / 2 := by positivity
  have hc := cosec_contAt
  rw [ContinuousWithinAt] at hc
  have hl := (hasDerivAt_cosec h2 (hs _ h2 le_rfl).ne').continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := fun u => 1 / u - cos u / sin u) h2
    (fun u hu => hasDerivAt_cosec hu.1 (hs u hu.1 hu.2.le).ne')
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le).2 cosec_integrable) hc hl]
  simp

/-! ### Integrals over the half line -/

lemma gauss_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -((1 - exp (-t ^ 2 / 2)) / t)) ((1 - exp (-t ^ 2 / 2)) / t ^ 2 - exp (-t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => exp (-t ^ 2 / 2)) (exp (-t ^ 2 / 2) * -t) t := by
    have := (((hasDerivAt_pow 2 t).neg).div_const 2).exp
    refine this.congr_deriv ?_
    simp; ring
  have h := ((h1.const_sub 1).div (hasDerivAt_id t) ht.ne').neg
  refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

lemma one_sub_exp_bounds (t : ℝ) : 0 ≤ 1 - exp (-t ^ 2 / 2) ∧ 1 - exp (-t ^ 2 / 2) ≤ t ^ 2 / 2 ∧ 1 - exp (-t ^ 2 / 2) ≤ 1 := by
  have h1 := add_one_le_exp (-t ^ 2 / 2)
  have h2 : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  have h3 := exp_pos (-t ^ 2 / 2)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma gauss_int_Ioi : ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2 / 2) = √(π / 2) := by
  have := integral_gaussian_Ioi (1 / 2)
  rw [show (fun t : ℝ => exp (-t ^ 2 / 2)) = fun t => exp (-(1 / 2) * t ^ 2) by ext; ring_nf, this]
  rw [show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]; ring

lemma gauss_integrable : Integrable (fun t : ℝ => exp (-t ^ 2 / 2)) := by
  have := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  rwa [show (fun t : ℝ => exp (-t ^ 2 / 2)) = fun t => exp (-(1 / 2) * t ^ 2) by ext; ring_nf]

/-- integrable majorant `min 1 t^2 / t^2` -/
lemma min_integrable : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun t ht => ?_) measurableSet_Ioc
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h2 : 0 < t ^ 2 := pow_pos ht.1 2
    simp only [min_eq_right this]; exact (div_self h2.ne').symm
  have h1 : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : 1 < t := ht
    have : 1 ≤ t ^ 2 := by nlinarith
    simp only [min_eq_left this]
    rw [rpow_neg (by linarith), one_div]; norm_cast
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h0.union h1

lemma div_sq_integrable {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (h1 : ∀ t, |g t| ≤ C) (h2 : ∀ t, |g t| ≤ C * t ^ 2) :
    IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi 0) := by
  refine Integrable.mono' (min_integrable.const_mul C) ?_ ?_
  · exact (hg.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg t), ← mul_div_assoc]
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
    gcongr
    rcases min_choice 1 (t ^ 2) with h | h <;> rw [h]
    · linarith [h1 t]
    · exact h2 t

lemma one_sub_gauss_integrable : IntegrableOn (fun t : ℝ => (1 - exp (-t ^ 2 / 2)) / t ^ 2) (Set.Ioi 0) := by
  refine div_sq_integrable (C := 1) (by fun_prop) (fun t => ?_) (fun t => ?_) <;>
    obtain ⟨a, b, c⟩ := one_sub_exp_bounds t <;> rw [abs_of_nonneg a]
  · exact c
  · nlinarith [sq_nonneg t]

lemma one_sub_gauss_int : ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2 = √(π / 2) := by
  have hz : ∀ t : ℝ, 0 ≤ t → |-((1 - exp (-t ^ 2 / 2)) / t)| ≤ t := fun t ht => by
    obtain ⟨a, b, c⟩ := one_sub_exp_bounds t
    rw [abs_neg, abs_of_nonneg (by positivity)]
    rcases ht.eq_or_lt with h | h
    · simp [← h]
    · rw [div_le_iff₀ h]; nlinarith
  have hc : ContinuousWithinAt (fun t : ℝ => -((1 - exp (-t ^ 2 / 2)) / t)) (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt]
    simp only [div_zero, neg_zero]
    refine squeeze_zero_norm' (a := fun t => t) ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    filter_upwards [self_mem_nhdsWithin] with t ht using hz t ht
  have hi : Tendsto (fun t : ℝ => -((1 - exp (-t ^ 2 / 2)) / t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => t⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨a, b, c⟩ := one_sub_exp_bounds t
    rw [norm_neg, norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
    gcongr
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun t ht => gauss_deriv ht)
    (one_sub_gauss_integrable.sub gauss_integrable.integrableOn) hi
  rw [integral_sub one_sub_gauss_integrable gauss_integrable.integrableOn, gauss_int_Ioi] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero, sub_self] at h
  linarith

theorem k0_eq_int : k0 = (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2 := by
  rw [one_sub_gauss_int, k0]
  refine (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 ?_
  have := mul_self_sqrt (show 0 ≤ π / 2 by positivity)
  calc _ = (2 / π) ^ 2 * (√(π / 2) * √(π / 2)) := by ring
    _ = _ := by rw [this]; field_simp

lemma one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - cos t := by linarith [cos_le_one t]

lemma laplace_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => r * exp (-(r * t)) * (1 - cos t)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), r * exp (-(r * t)) * (1 - cos t) = (1 + r ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun t => -exp (-(r * t)) + r * (exp (-(r * t)) * (r * cos t - sin t)) / (1 + r ^ 2) with hF
  have hd : ∀ t, HasDerivAt F (r * exp (-(r * t)) * (1 - cos t)) t := fun t => by
    have h1 : HasDerivAt (fun t => exp (-(r * t))) (exp (-(r * t)) * -r) t := by
      have := (((hasDerivAt_id t).const_mul r).neg).exp
      simpa using this
    have h := h1.neg.add (((h1.mul (((hasDerivAt_cos t).const_mul r).sub (hasDerivAt_sin t))).const_mul r).div_const (1 + r ^ 2))
    refine h.congr_deriv ?_
    have : 1 + r ^ 2 ≠ 0 := by positivity
    simp only [Pi.sub_apply]
    field_simp; ring
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 := (hd 0).continuousAt.continuousWithinAt
  have he : Tendsto (fun t => exp (-(r * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have hl : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => exp (-(r * t)) * (r * cos t - sin t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => exp (-(r * t)) * (r + 1)) (fun t => ?_) (by simpa using he.mul_const (r + 1))
      rw [norm_mul, norm_eq_abs, abs_of_pos (exp_pos _), norm_eq_abs]
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hr]
      nlinarith [abs_cos_le_one t, abs_sin_le_one t]
    simpa [hF] using he.neg.add ((h2.const_mul r).div_const (1 + r ^ 2))
  have hn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ r * exp (-(r * t)) * (1 - cos t) := fun t _ =>
    mul_nonneg (by positivity) (one_sub_cos_nonneg t)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun t _ => hd t) hn hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun t _ => hd t) hi hl]
  have : 1 + r ^ 2 ≠ 0 := by positivity
  simp [hF]; field_simp; ring

lemma laplace_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => r * exp (-(r * t))) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), r * exp (-(r * t)) = 1 / t ^ 2 := by
  set F : ℝ → ℝ := fun r => -(r * exp (-(r * t))) / t - exp (-(r * t)) / t ^ 2 with hF
  have hd : ∀ r, HasDerivAt F (r * exp (-(r * t))) r := fun r => by
    have h1 : HasDerivAt (fun r => exp (-(r * t))) (exp (-(r * t)) * -t) r := by
      have := (((hasDerivAt_id r).mul_const t).neg).exp
      simpa using this
    have h := ((((hasDerivAt_id r).mul h1).neg).div_const t).sub (h1.div_const (t ^ 2))
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 := (hd 0).continuousAt.continuousWithinAt
  have hm : Tendsto (fun r : ℝ => r * t) atTop atTop := tendsto_id.atTop_mul_const ht
  have he : Tendsto (fun r => exp (-(r * t))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hl : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun r => r * exp (-(r * t))) atTop (𝓝 0) := by
      have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hm).div_const t
      simp only [zero_div] at this
      refine this.congr fun r => ?_
      simp only [Function.comp, pow_one]; field_simp
    simpa [hF] using (h2.neg.div_const t).sub (he.div_const (t ^ 2))
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun r _ => hd r) (fun r (hr : 0 < r) => by positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun r _ => hd r) hi hl]
  simp [hF]

lemma one_sub_cos_integrable (y : ℝ) : IntegrableOn (fun t : ℝ => (1 - cos (t * y)) / t ^ 2) (Set.Ioi 0) := by
  refine div_sq_integrable (C := 2 + y ^ 2) (by fun_prop) (fun t => ?_) (fun t => ?_) <;> rw [abs_of_nonneg (one_sub_cos_nonneg _)]
  · nlinarith [neg_one_le_cos (t * y), sq_nonneg y]
  · nlinarith [one_sub_sq_div_two_le_cos (x := t * y), sq_nonneg t, sq_nonneg (t * y)]

lemma one_sub_cos_int : ∫ t in Set.Ioi (0 : ℝ), (1 - cos t) / t ^ 2 = π / 2 := by
  have key : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - cos t) / t ^ 2) = ENNReal.ofReal (π / 2) := by
    calc _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r * t)) * (1 - cos t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          obtain ⟨a, b⟩ := laplace_exp ht
          rw [← ofReal_integral_eq_lintegral_ofReal (a.mul_const _), integral_mul_const, b]
          · congr 1; ring
          · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 0 < r)
            exact mul_nonneg (by positivity) (one_sub_cos_nonneg t)
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r * t)) * (1 - cos t)) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          unfold Function.uncurry; fun_prop
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          obtain ⟨a, b⟩ := laplace_int hr
          rw [← ofReal_integral_eq_lintegral_ofReal a, b]
          filter_upwards with t
          exact mul_nonneg (mul_nonneg (le_of_lt hr) (exp_pos _).le) (one_sub_cos_nonneg t)
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn, integral_Ioi_inv_one_add_sq]
          · simp
          · filter_upwards with r; positivity
  have hi : IntegrableOn (fun t : ℝ => (1 - cos t) / t ^ 2) (Set.Ioi 0) := by simpa using one_sub_cos_integrable 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi] at key
  · rwa [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)) (by positivity)] at key
  · filter_upwards with t using div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)

theorem abs_eq_int (y : ℝ) : |y| = (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * y)) / t ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : 0 < |y| := abs_pos.2 hy
  have h := integral_comp_mul_right_Ioi (fun t => (1 - cos t) / t ^ 2) 0 hy'
  rw [zero_mul, one_sub_cos_int] at h
  have e : ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * y)) / t ^ 2 = |y| ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * |y|)) / (t * |y|) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have : cos (t * |y|) = cos (t * y) := by
      rcases abs_choice y with h | h <;> rw [h]
      rw [mul_neg, cos_neg]
    simp only [this]; field_simp
  rw [e, h, smul_eq_mul]
  field_simp

end Halfspace

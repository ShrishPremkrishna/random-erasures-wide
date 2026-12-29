import Wide.Signed.Eight
import Wide.Signed.CharSp
import Wide.Signed.HI

/-! # The price of the tents: (6.8) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory Filter Halfspace.Erasure.Scalar
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem fac_pos (hp : 0 ≤ p) (hp1 : p ≤ 1 / 20) (u : ℝ) : 0.9 ≤ 1 - p * (1 - cos u) := by nlinarith [neg_one_le_cos u, cos_le_one u]

theorem Hh_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1 / 20) (v : Fin n → ℝ) (i : Fin n) : 0 ≤ Hh p v i :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u _ =>
    mul_nonneg (div_nonneg (by linarith [cos_le_one (v i * u)]) (sq_nonneg _)) (prod_nonneg fun j _ => by linarith [fac_pos hp hp1 (v j * u)]))

/-- The mean of the tent against `δ`. -/
theorem Hh_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (i : Fin n) :
    Hh p v i ≤ √p * (k0 / 2 * (v i ^ 2 / p) * (1 - v i ^ 2 / p / 18 + (v i ^ 2 / p) ^ 2 / 120) + 20 / 9 * del p v) := by
  have hd := sqrt_pos.2 hp
  set c := v i / √p with hc
  have hc2 : c ^ 2 = v i ^ 2 / p := by rw [hc, div_pow, sq_sqrt hp.le]
  set g : ℝ → ℝ := fun s => (1 - cos (c * s)) / (1 - p * (1 - cos (c * s))) / s ^ 2 * OP.phi p v s with hg
  have e : ∀ u, (1 - cos (v i * u)) / u ^ 2 * ∏ j ∈ univ.erase i, (1 - p * (1 - cos (v j * u))) = p * g (√p * u) := fun u => by
    have h1 : OP.phi p v (√p * u) = (1 - p * (1 - cos (v i * u))) * ∏ j ∈ univ.erase i, (1 - p * (1 - cos (v j * u))) := by
      rw [mul_prod_erase univ (fun j => 1 - p * (1 - cos (v j * u))) (mem_univ i), OP.phi]
      refine prod_congr rfl fun j _ => ?_
      rw [ph, show √p * u * v j / √p = v j * u by field_simp]
    have h2 : c * (√p * u) = v i * u := by rw [hc]; field_simp
    have h3 := fac_pos hp.le hp1 (v i * u)
    have h4 : 1 - p * (1 - cos (v i * u)) ≠ 0 := by linarith
    simp only [hg]
    rw [h1, h2, mul_pow, sq_sqrt hp.le]
    generalize ∏ j ∈ univ.erase i, (1 - p * (1 - cos (v j * u))) = X
    generalize 1 - p * (1 - cos (v i * u)) = Y at *
    field_simp
  have i0 := Hh_integrable p h0 i
  simp only [e] at i0
  have i1 : IntegrableOn g (Set.Ioi 0) := by
    have h : IntegrableOn (fun u => g (√p * u)) (Set.Ioi 0) := by
      refine (i0.const_mul (1 / p)).congr (Eventually.of_forall fun u => ?_)
      simp only; field_simp
    have := (integrableOn_Ioi_comp_mul_left_iff g 0 hd).1 h
    rwa [mul_zero] at this
  have e1 : Hh p v i = √p * (2 / π * ∫ s in Set.Ioi (0 : ℝ), g s) := by
    rw [Hh]; simp only [e]
    have h := integral_comp_mul_left_Ioi g 0 hd
    rw [mul_zero, smul_eq_mul] at h
    rw [integral_const_mul, h]
    have : p = √p * √p := (mul_self_sqrt hp.le).symm
    nth_rw 1 [this]; field_simp
  obtain ⟨i2, e2⟩ := del_eq (p := p) v
  have h3 := HI.le ⟨i1, rfl⟩ ((((Mo0.mul (c ^ 2 / 2)).sub (Mo2.mul (c ^ 4 / 36))).add (Mo4.mul (c ^ 6 / 720))).add (HI.mul ⟨i2, rfl⟩ (20 / 9))) fun s hs => by
    have h5 := tent_mult hp.le hp1 (c * s)
    have h6 := fac_pos hp.le hp1 (c * s)
    have h7 : (1 - cos (c * s)) / (1 - p * (1 - cos (c * s))) ≤ 20 / 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith [neg_one_le_cos (c * s)]
    have h8 := sub_nonneg.2 (phi_low0 hp hp1 hv s)
    simp only [hg]
    generalize (1 - cos (c * s)) / (1 - p * (1 - cos (c * s))) = m at *
    have h9 : m / s ^ 2 ≤ c ^ 2 / 2 - c ^ 4 * s ^ 2 / 36 + c ^ 6 * s ^ 4 / 720 := by
      rw [div_le_iff₀ (by positivity)]; refine h5.trans (le_of_eq (by ring))
    calc m / s ^ 2 * OP.phi p v s = m / s ^ 2 * exp (-s ^ 2 / 2) + m * ((OP.phi p v s - exp (-s ^ 2 / 2)) / s ^ 2) := by ring
      _ ≤ (c ^ 2 / 2 - c ^ 4 * s ^ 2 / 36 + c ^ 6 * s ^ 4 / 720) * exp (-s ^ 2 / 2) + 20 / 9 * ((OP.phi p v s - exp (-s ^ 2 / 2)) / s ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h9 (exp_pos _).le) (mul_le_mul_of_nonneg_right h7 (div_nonneg h8 (sq_nonneg _)))
      _ = _ := by simp only [Mo]; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / π)).trans (le_of_eq ?_)
  rw [e2, ← k0_half, ← hc2]; ring

/-- The product of the factors `R`. -/
theorem R_prod (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : ∀ i, (t * v i) ^ 2 ≤ 2.25) (i : Fin n) :
    0 ≤ ∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j)) ∧ ∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j)) ≤ exp (-((1 - p) * (1 - v i ^ 2) / 2) * t ^ 2) := by
  have h0 : ∀ j, 0 ≤ p + (1 - p) * cos (t * v j) := fun j => by
    have h1 := one_sub_sq_div_two_le_cos (x := t * v j)
    have : -0.125 ≤ cos (t * v j) := by linarith [ht j]
    have h2 := cos_low6 (t * v j)
    have h3 : (t * v j) ^ 6 ≤ 2.25 * (t * v j) ^ 4 := by
      calc _ = (t * v j) ^ 2 * (t * v j) ^ 4 := by ring
        _ ≤ _ := by gcongr; exact ht j
    have h4 : 0 ≤ cos (t * v j) := by nlinarith [sq_nonneg ((t * v j) ^ 2 - 2.25), sq_nonneg (t * v j), ht j]
    have := mul_nonneg (by linarith : 0 ≤ 1 - p) h4; linarith
  refine ⟨prod_nonneg fun j _ => h0 j, ?_⟩
  have h1 : exp (-((1 - p) * (1 - v i ^ 2) / 2) * t ^ 2) = ∏ j ∈ univ.erase i, exp (-((1 - p) * (t * v j) ^ 2 / 2)) := by
    rw [← exp_sum]; congr 1
    have h2 := add_sum_erase univ (fun j => v j ^ 2) (mem_univ i)
    rw [hv] at h2
    rw [← h2, add_sub_cancel_left, mul_sum, sum_div, ← sum_neg_distrib, sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [h1]
  refine prod_le_prod₀ (fun j _ => h0 j) fun j _ => ?_
  have := R_up (q := 1 - p) (by linarith) (by linarith) (ht j)
  refine le_trans (le_of_eq (by ring)) this

/-- One term of (6.8). -/
theorem tent_one (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) {t0 : ℝ} (h2 : ∀ i, t0 * v i ≤ 1.5) (i : Fin n) (hi : v i ^ 2 < 1) :
    IntegrableOn (fun t => Ed p t v i / t) (Set.Ioc 0 t0) ∧
    2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, Ed p t v i / t ≤ p * (1 - p) / √p * (v i ^ 2 / 2) * (k0 / √((1 - p) * (1 - v i ^ 2)) ^ 3) * Hh p v i := by
  set a := (1 - p) * (1 - v i ^ 2) with ha
  have ha0 : 0 < a := mul_pos (by linarith) (by linarith)
  have hH := Hh_nonneg hp.le hp1 v i
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp.le (by linarith)
  have hG : IntegrableOn (fun t : ℝ => p * (1 - p) * (v i ^ 2 / 2) * Hh p v i * (t ^ 2 * exp (-(a / 2) * t ^ 2))) (Set.Ioi 0) := by
    have := (TI_integrable 2 (c := a / 2) (L := 0) (by linarith)).const_mul (p * (1 - p) * (v i ^ 2 / 2) * Hh p v i)
    simp only [neg_mul]; exact this
  have hb : ∀ t ∈ Set.Ioc 0 t0, 0 ≤ Ed p t v i / t ∧ Ed p t v i / t ≤ p * (1 - p) * (v i ^ 2 / 2) * Hh p v i * (t ^ 2 * exp (-(a / 2) * t ^ 2)) := fun t ht => by
    have h3 : ∀ j, (t * v j) ^ 2 ≤ 2.25 := fun j => by
      have h4 : t * v j ≤ 1.5 := (mul_le_mul_of_nonneg_right ht.2 (h0 j)).trans (h2 j)
      have h5 : 0 ≤ t * v j := mul_nonneg ht.1.le (h0 j)
      nlinarith
    obtain ⟨r0, r1⟩ := R_prod hp hp1 hv h3 i
    have h4 := tent_mult hp.le hp1 (t * v i)
    have h5 := fac_pos hp.le hp1 (t * v i)
    have h6 : (1 - cos (t * v i)) / (1 - p + p * cos (t * v i)) ≤ t ^ 2 * (v i ^ 2 / 2) := by
      rw [show 1 - p + p * cos (t * v i) = 1 - p * (1 - cos (t * v i)) by ring]
      refine h4.trans ?_
      have : (t * v i) ^ 6 ≤ 2.25 * (t * v i) ^ 4 := by
        calc _ = (t * v i) ^ 2 * (t * v i) ^ 4 := by ring
          _ ≤ _ := by gcongr; exact h3 i
      have h7 : 0 ≤ (t * v i) ^ 4 := by positivity
      have h8 : (t * v i) ^ 2 / 2 = t ^ 2 * (v i ^ 2 / 2) := by ring
      linarith
    have h7 : 0 ≤ (1 - cos (t * v i)) / (1 - p + p * cos (t * v i)) := div_nonneg (by linarith [cos_le_one (t * v i)]) (by linarith)
    have e : Ed p t v i / t = p * (1 - p) * ((1 - cos (t * v i)) / (1 - p + p * cos (t * v i))) * (∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j))) * Hh p v i := by
      have := ht.1.ne'
      rw [Ed]
      generalize (1 - cos (t * v i)) / (1 - p + p * cos (t * v i)) = X
      field_simp
    rw [e]
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hpq h7) r0) hH, ?_⟩
    calc _ ≤ p * (1 - p) * (t ^ 2 * (v i ^ 2 / 2)) * exp (-(a / 2) * t ^ 2) * Hh p v i := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h6 hpq) r1 r0 (mul_nonneg hpq (by positivity))) hH
      _ = _ := by ring
  have hG' := hG.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 t0 ⊆ Set.Ioi 0)
  have hI : IntegrableOn (fun t => Ed p t v i / t) (Set.Ioc 0 t0) := by
    refine Integrable.mono' hG' (Measurable.aestronglyMeasurable (by unfold Ed; fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_eq_abs, abs_of_nonneg (hb t ht).1]; exact (hb t ht).2
  refine ⟨hI, ?_⟩
  have h3 := setIntegral_mono_on hI hG' measurableSet_Ioc fun t ht => (hb t ht).2
  have h4 : ∫ t in Set.Ioc (0 : ℝ) t0, p * (1 - p) * (v i ^ 2 / 2) * Hh p v i * (t ^ 2 * exp (-(a / 2) * t ^ 2)) ≤ ∫ t in Set.Ioi (0 : ℝ), p * (1 - p) * (v i ^ 2 / 2) * Hh p v i * (t ^ 2 * exp (-(a / 2) * t ^ 2)) :=
    setIntegral_mono_set hG (Eventually.of_forall fun t => mul_nonneg (mul_nonneg (mul_nonneg hpq (by positivity)) hH) (by positivity)) (Filter.Eventually.of_forall fun t ht => ht.1)
  have h5 := second ha0
  calc _ ≤ 2 / π / √p * (p * (1 - p) * (v i ^ 2 / 2) * Hh p v i * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-(a / 2) * t ^ 2)) := by gcongr; exact (h3.trans h4).trans_eq (integral_const_mul _ _)
    _ = p * (1 - p) / √p * (v i ^ 2 / 2) * (2 / π * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-(a / 2) * t ^ 2)) * Hh p v i := by ring
    _ = _ := by rw [h5]

/-- (6.8), with the two constants as hypotheses on one coordinate. -/
theorem tents (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (hδ : 0 ≤ del p v) {t0 cB cd : ℝ} (h2 : ∀ i, t0 * v i ≤ 1.5)
    (hB : ∀ i, 0.63662 * (1 - p) * (1 - v i ^ 2 / p / 18 + (v i ^ 2 / p) ^ 2 / 120) ≤ 4 * cB * √((1 - p) * (1 - v i ^ 2)) ^ 3)
    (hD : ∀ i, 0.79789 * (10 / 9) * (p * (1 - p)) ≤ cd * √((1 - p) * (1 - v i ^ 2)) ^ 3) (hi : ∀ i, v i ^ 2 < 1) :
    IntegrableOn (fun t => (∑ i, Ed p t v i) / t) (Set.Ioc 0 t0) ∧ 2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, (∑ i, Ed p t v i) / t ≤ cB * B4 v + cd * del p v := by
  have h3 := fun i => tent_one hp hp1 hv h0 h2 i (hi i)
  simp only [sum_div]
  refine ⟨integrable_finsetSum _ fun i _ => (h3 i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h3 i).1, mul_sum]
  have e : cB * B4 v + cd * del p v = ∑ i, (cB * v i ^ 4 + cd * v i ^ 2 * del p v) := by
    rw [sum_add_distrib, ← mul_sum, B4, ← sum_mul, ← mul_sum, hv, mul_one]
  rw [e]
  refine sum_le_sum fun i _ => (h3 i).2.trans ?_
  have hd := sqrt_pos.2 hp
  set S := √((1 - p) * (1 - v i ^ 2)) with hS
  have hS0 : 0 < S := sqrt_pos.2 (mul_pos (by linarith) (by linarith [hi i]))
  have hS3 : 0 < S ^ 3 := by positivity
  set y := v i ^ 2 / p with hy
  have hv2 : v i ^ 2 = p * y := by rw [hy]; field_simp
  have hq : 0 ≤ 1 - p := by linarith
  have k1 : k0 ^ 2 ≤ 0.63662 := by rw [k0_sq, div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
  have k2 := k0_num.2.le
  have hP : 0 ≤ 1 - y / 18 + y ^ 2 / 120 := by nlinarith [sq_nonneg (y - 10 / 3)]
  calc p * (1 - p) / √p * (v i ^ 2 / 2) * (k0 / S ^ 3) * Hh p v i ≤ p * (1 - p) / √p * (v i ^ 2 / 2) * (k0 / S ^ 3) * (√p * (k0 / 2 * y * (1 - y / 18 + y ^ 2 / 120) + 20 / 9 * del p v)) := by
        have := k0_pos; gcongr; exact Hh_le hp hp1 hv h0 i
    _ = (k0 ^ 2 * (1 - p) * (1 - y / 18 + y ^ 2 / 120) * (p * y) * v i ^ 2 / 4 + k0 * (10 / 9) * (p * (1 - p)) * v i ^ 2 * del p v) / S ^ 3 := by field_simp; ring
    _ ≤ (4 * cB * S ^ 3 * (p * y) * v i ^ 2 / 4 + cd * S ^ 3 * v i ^ 2 * del p v) / S ^ 3 := by
        have hpy : 0 ≤ p * y := by rw [← hv2]; positivity
        have t1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hq) hP).trans (hB i)
        have t2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (by norm_num : (0 : ℝ) ≤ 10 / 9)) (mul_nonneg hp.le hq)).trans (hD i)
        have u1 := mul_le_mul_of_nonneg_right t1 (mul_nonneg hpy (sq_nonneg (v i)))
        have u2 := mul_le_mul_of_nonneg_right t2 (mul_nonneg (sq_nonneg (v i)) hδ)
        refine div_le_div_of_nonneg_right ?_ hS3.le
        linarith
    _ = _ := by rw [← hv2]; field_simp

/-- `√x ^ 3` from below near 1. -/
theorem sqrt_cube {x : ℝ} (h0 : 0.8645 ≤ x) (h1 : x ≤ 1) : x * (0.4812 + 0.5188 * x) ≤ √x ^ 3 := by
  have h2 : 0.4812 + 0.5188 * x ≤ √x := le_sqrt_of_sq_le (by nlinarith)
  calc _ ≤ x * √x := by gcongr
    _ = _ := by nth_rw 1 [← sq_sqrt (by linarith : 0 ≤ x)]; ring

theorem tentsO (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (hδ : 0 ≤ del p v) (hs : ∀ i, v i ^ 2 ≤ 1.8 * p) {t0 : ℝ} (h2 : ∀ i, t0 * v i ≤ 1.5) :
    IntegrableOn (fun t => (∑ i, Ed p t v i) / t) (Set.Ioc 0 t0) ∧ 2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, (∑ i, Ed p t v i) / t ≤ 0.175 * B4 v + 0.053 * del p v := by
  have key : ∀ i, (1 - p) * (1 - v i ^ 2 / p / 20) * (0.4812 + 0.5188 * (0.95 * (1 - v i ^ 2 / p / 20))) ≤ √((1 - p) * (1 - v i ^ 2)) ^ 3 := fun i => by
    set y := v i ^ 2 / p with hy
    have hv2 : v i ^ 2 = p * y := by rw [hy]; field_simp
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1.8 := by rw [hy, div_le_iff₀ hp]; exact hs i
    have h3 : 1 - y / 20 ≤ 1 - v i ^ 2 := by rw [hv2]; nlinarith
    have h4 : 0.95 * (1 - y / 20) ≤ (1 - p) * (1 - v i ^ 2) := mul_le_mul (by linarith) h3 (by linarith) (by linarith)
    have h5 : (1 - p) * (1 - y / 20) ≤ (1 - p) * (1 - v i ^ 2) := mul_le_mul_of_nonneg_left h3 (by linarith)
    refine le_trans ?_ (sqrt_cube (by linarith) (by nlinarith [sq_nonneg (v i)]))
    exact mul_le_mul h5 (by linarith) (by nlinarith) (mul_nonneg (by linarith) (by linarith [hs i]))
  refine tents hp hp1 hv h0 hδ h2 (fun i => ?_) (fun i => ?_) fun i => by linarith [hs i]
  all_goals
    have h3 := key i
    have hy1 : v i ^ 2 / p ≤ 1.8 := by rw [div_le_iff₀ hp]; exact hs i
    have hy0 : 0 ≤ v i ^ 2 / p := by positivity
    generalize v i ^ 2 / p = y at *
    have hq : 0 ≤ 1 - p := by linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have : 0.63662 * (1 - y / 18 + y ^ 2 / 120) ≤ 4 * 0.175 * ((1 - y / 20) * (0.4812 + 0.5188 * (0.95 * (1 - y / 20)))) := by nlinarith [mul_nonneg hy0 (by linarith : 0 ≤ 1.8 - y)]
    nlinarith [mul_le_mul_of_nonneg_left this hq]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have : 0.79789 * (10 / 9) * (1 / 20) ≤ 0.053 * ((1 - y / 20) * (0.4812 + 0.5188 * (0.95 * (1 - y / 20)))) := by nlinarith [mul_nonneg hy0 (by linarith : 0 ≤ 1.8 - y)]
    nlinarith [mul_le_mul_of_nonneg_left this hq]

theorem tentsB (hp : 0 < p) (hp1 : p ≤ 1 / 50) (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) (hδ : 0 ≤ del p v) (hs : ∀ i, v i ^ 2 ≤ 2 * p) {t0 : ℝ} (h2 : ∀ i, t0 * v i ≤ 1.5) :
    IntegrableOn (fun t => (∑ i, Ed p t v i) / t) (Set.Ioc 0 t0) ∧ 2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, (∑ i, Ed p t v i) / t ≤ 0.172 * B4 v + 0.02 * del p v := by
  have key : ∀ i, (1 - p) * 0.96 * (0.4812 + 0.5188 * (0.98 * 0.96)) ≤ √((1 - p) * (1 - v i ^ 2)) ^ 3 := fun i => by
    have h3 : 0.96 ≤ 1 - v i ^ 2 := by linarith [hs i]
    have h4 : 0.98 * 0.96 ≤ (1 - p) * (1 - v i ^ 2) := mul_le_mul (by linarith) h3 (by norm_num) (by linarith)
    have h5 : (1 - p) * 0.96 ≤ (1 - p) * (1 - v i ^ 2) := mul_le_mul_of_nonneg_left h3 (by linarith)
    refine le_trans ?_ (sqrt_cube (by linarith) (by nlinarith [sq_nonneg (v i)]))
    exact mul_le_mul h5 (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  refine tents hp (by linarith) hv h0 hδ h2 (fun i => ?_) (fun i => ?_) fun i => by linarith [hs i]
  all_goals
    have h3 := key i
    have hy1 : v i ^ 2 / p ≤ 2 := by rw [div_le_iff₀ hp]; exact hs i
    have hy0 : 0 ≤ v i ^ 2 / p := by positivity
    generalize v i ^ 2 / p = y at *
    have hq : 0 ≤ 1 - p := by linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have : 1 - y / 18 + y ^ 2 / 120 ≤ 1 := by nlinarith [mul_nonneg hy0 (by linarith : 0 ≤ 2 - y)]
    nlinarith [mul_le_mul_of_nonneg_left this hq]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
    nlinarith

end
end Halfspace.Erasure.Wide

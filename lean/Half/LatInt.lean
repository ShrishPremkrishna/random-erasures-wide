import Half.Fourier1d
import Half.Lattice
import Half.Basic

/-! # Integrals over a period, by the inequality of means for the exponential -/

namespace Halfspace

open Real Filter MeasureTheory

/-! ### The distance to the multiples of `π` -/

lemma dpi_eq_norm (y : ℝ) : dpi y = ‖(y : AddCircle π)‖ := by
  rw [AddCircle.norm_eq, dpi, div_eq_inv_mul, mul_comm π]

lemma dpi_continuous : Continuous dpi := by
  rw [show dpi = fun y : ℝ => ‖(y : AddCircle π)‖ from funext dpi_eq_norm]
  exact continuous_norm.comp (AddCircle.continuous_mk' π)

lemma dpi_le_abs (y : ℝ) : dpi y ≤ |y| := by
  have h := round_le (y / π) 0
  have e : ∀ z : ℝ, y - π * z = π * (y / π - z) := fun z => by field_simp
  rw [dpi, e, abs_mul]
  calc _ ≤ |π| * |y / π - ((0 : ℤ) : ℝ)| := by gcongr
    _ = _ := by rw [Int.cast_zero, sub_zero, ← abs_mul]; congr 1; field_simp

lemma dpi_eq_abs {y : ℝ} (h : |y| ≤ π / 2) : dpi y = |y| := by
  rw [dpi_eq_norm]; exact (AddCircle.norm_coe_eq_abs_iff π pi_ne_zero).2 (by rwa [abs_of_pos pi_pos])

lemma dpi_add_le (x y : ℝ) : dpi (x + y) ≤ dpi x + dpi y := by
  simp only [dpi_eq_norm, AddCircle.coe_add]; exact norm_add_le _ _

lemma dpi_neg (x : ℝ) : dpi (-x) = dpi x := by simp only [dpi_eq_norm, AddCircle.coe_neg, norm_neg]

lemma dpi_periodic : Function.Periodic dpi π := fun x => by
  simp only [dpi_eq_norm, AddCircle.coe_add, AddCircle.coe_period, add_zero]

lemma D_sq {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : D a t ^ 2 = ∑ i, dpi (t * a i) ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma D_nonneg {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : 0 ≤ D a t := sqrt_nonneg _

lemma D_continuous {n : ℕ} (a : Fin n → ℝ) : Continuous (D a) :=
  continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (dpi_continuous.comp (continuous_mul_const (a i))).pow 2)

/-! ### Integrals over a period -/

lemma period_single {b : ℝ} (hb : 0 < b) (k : ℤ) (hk : k ≠ 0) : ∫ u in (0)..π, exp (-b * dpi (u * k) ^ 2) ≤ √(π / b) := by
  set f : ℝ → ℝ := fun y => exp (-b * dpi y ^ 2) with hf
  have hc : Continuous f := by have := dpi_continuous; fun_prop
  have hp : Function.Periodic f π := fun x => by simp only [hf, dpi_periodic x]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have e1 : ∫ u in (0)..π, exp (-b * dpi (u * k) ^ 2) = ∫ y in (0)..π, f y := by
    have := intervalIntegral.integral_comp_mul_right (a := 0) (b := π) f hk'
    rw [show (fun u : ℝ => exp (-b * dpi (u * k) ^ 2)) = fun u => f (u * k) from rfl, this, zero_mul]
    have h2 := hp.intervalIntegral_add_zsmul_eq k 0 (fun a b => hc.intervalIntegrable a b)
    rw [zero_add, zero_add, zsmul_eq_mul, zsmul_eq_mul, mul_comm (k : ℝ) π] at h2
    rw [h2, smul_eq_mul]; field_simp
  have e2 : ∫ y in (0)..π, f y = ∫ y in (-(π / 2))..(π / 2), f y := by
    have := hp.intervalIntegral_add_eq 0 (-(π / 2))
    rwa [zero_add, show -(π / 2) + π = π / 2 by ring] at this
  have e3 : ∫ y in (-(π / 2))..(π / 2), f y = ∫ y in (-(π / 2))..(π / 2), exp (-b * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hy
    simp only [hf]
    rw [dpi_eq_abs (abs_le.2 hy), sq_abs]
  rw [e1, e2, e3, intervalIntegral.integral_of_le (by linarith [pi_pos]), ← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb) (Eventually.of_forall fun y => (exp_pos _).le)

theorem holder_period {n : ℕ} (k : Fin n → ℤ) (hk : k ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∫ u in (0)..π, exp (-c * D (fun i => (k i : ℝ)) u ^ 2) ≤ √(π * (∑ i, (k i : ℝ) ^ 4) / c) / ∑ i, (k i : ℝ) ^ 2 := by
  classical
  set s : Finset (Fin n) := Finset.univ.filter fun i => k i ≠ 0 with hs
  obtain ⟨i0, hi0⟩ : ∃ i, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  have hne : s.Nonempty := ⟨i0, by simp [hs, hi0]⟩
  set n' : ℝ := (s.card : ℝ) with hn'
  have hn0 : 0 < n' := by rw [hn']; exact_mod_cast hne.card_pos
  have e2 : ∑ i, (k i : ℝ) ^ 2 = ∑ i ∈ s, (k i : ℝ) ^ 2 := (Finset.sum_filter_of_ne fun i _ h => by
    rintro h0; simp [h0] at h).symm
  have e4 : ∑ i, (k i : ℝ) ^ 4 = ∑ i ∈ s, (k i : ℝ) ^ 4 := (Finset.sum_filter_of_ne fun i _ h => by
    rintro h0; simp [h0] at h).symm
  have hS2 : 0 < ∑ i, (k i : ℝ) ^ 2 := by
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, ?_⟩
    have : (k i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
    positivity
  have hcs : (∑ i, (k i : ℝ) ^ 2) ^ 2 ≤ n' * ∑ i, (k i : ℝ) ^ 4 := by
    rw [e2, e4]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hpt : ∀ u, exp (-c * D (fun i => (k i : ℝ)) u ^ 2) ≤ ∑ i ∈ s, n'⁻¹ * exp (-(c * n') * dpi (u * k i) ^ 2) := fun u => by
    have h1 : -c * D (fun i => (k i : ℝ)) u ^ 2 ≤ ∑ i ∈ s, n'⁻¹ • (-(c * n') * dpi (u * k i) ^ 2) := by
      have : ∑ i ∈ s, n'⁻¹ • (-(c * n') * dpi (u * k i) ^ 2) = -c * ∑ i ∈ s, dpi (u * k i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul]; field_simp
      rw [this, D_sq, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => sq_nonneg _) hc.le
    refine (exp_le_exp.2 h1).trans ?_
    have := convexOn_exp.map_sum_le (t := s) (w := fun _ => n'⁻¹) (p := fun i => -(c * n') * dpi (u * k i) ^ 2)
      (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hn0.ne') (fun _ _ => Set.mem_univ _)
    simpa using this
  have hci : ∀ i, Continuous fun u : ℝ => n'⁻¹ * exp (-(c * n') * dpi (u * k i) ^ 2) := fun i => by
    have := dpi_continuous; fun_prop
  calc _ ≤ ∫ u in (0)..π, ∑ i ∈ s, n'⁻¹ * exp (-(c * n') * dpi (u * k i) ^ 2) := by
        refine intervalIntegral.integral_mono_on pi_pos.le ?_ ?_ fun u _ => hpt u
        · have := D_continuous (fun i => (k i : ℝ)); exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact (continuous_finsetSum _ fun i _ => hci i).intervalIntegrable _ _
    _ = ∑ i ∈ s, n'⁻¹ * ∫ u in (0)..π, exp (-(c * n') * dpi (u * k i) ^ 2) := by
        rw [intervalIntegral.integral_finsetSum fun i _ => (hci i).intervalIntegrable _ _]
        exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ i ∈ s, n'⁻¹ * √(π / (c * n')) := by
        refine Finset.sum_le_sum fun i hi => ?_
        gcongr
        exact period_single (by positivity) (k i) (by simpa [hs] using hi)
    _ = √(π / (c * n')) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hn', ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    _ ≤ √(π * (∑ i, (k i : ℝ) ^ 4) / c / (∑ i, (k i : ℝ) ^ 2) ^ 2) := by
        refine sqrt_le_sqrt ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hcs (mul_pos pi_pos hc).le]
    _ = _ := by rw [sqrt_div' _ (sq_nonneg _), sqrt_sq hS2.le]

variable {n : ℕ → ℕ}

lemma Lat.N_pos (L : Lat n) : ∀ᶠ m in atTop, 0 < L.N m := L.N_top.eventually_gt_atTop 0

lemma Lat.sqrtN_top (L : Lat n) : Tendsto (fun m => √(L.N m)) atTop atTop := tendsto_sqrt_atTop.comp L.N_top

lemma Lat.four' (L : Lat n) : ∀ᶠ m in atTop, ∑ i, L.kr m i ^ 4 ≤ L.B * L.N m := L.four

lemma Lat.B_pos (L : Lat n) : 0 < L.B := by
  obtain ⟨m, h1, h2⟩ := (L.N_pos.and L.four').exists
  by_contra h
  have h3 : ∑ i, L.kr m i ^ 4 ≤ 0 := h2.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h1.le)
  have h4 : ∀ i, L.kr m i = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
      (le_antisymm h3 (Finset.sum_nonneg fun i _ => by positivity)) i (Finset.mem_univ i)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have : L.N m = 0 := by simp [Lat.N, h4]
  linarith

/-- The integral over a period is of order `1 / √N`; the constant depends on `L.B` only. -/
theorem Lat.period_le (L : Lat n) {c : ℝ} (hc : 0 < c) : ∀ᶠ m in atTop,
    √(L.N m) * ∫ u in (0)..π, exp (-c * D (L.kr m) u ^ 2) ≤ √(π * L.B / c) := by
  filter_upwards [L.N_pos, L.four'] with m h1 h2
  have hk : L.k m ≠ 0 := fun h => by
    have : L.N m = 0 := by simp [Lat.N, Lat.kr, h]
    linarith
  have h := holder_period (L.k m) hk hc
  calc _ ≤ √(L.N m) * (√(π * (∑ i, L.kr m i ^ 4) / c) / L.N m) := by gcongr; exact h
    _ ≤ √(L.N m) * (√(π * (L.B * L.N m) / c) / L.N m) := by gcongr
    _ = _ := by
      rw [show π * (L.B * L.N m) / c = π * L.B / c * L.N m by ring, sqrt_mul (by have := L.B_pos; positivity)]
      have := mul_self_sqrt h1.le
      have h3 := sqrt_pos.2 h1
      field_simp
      rw [sq, this, mul_comm]

lemma exp_split {c R D : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : R ≤ D) :
    exp (-c * D ^ 2) ≤ exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D ^ 2) := by
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have : R ^ 2 ≤ D ^ 2 := by gcongr
  nlinarith

lemma exists_R {c K ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ R ≥ 0, exp (-(c / 2) * R ^ 2) * K ≤ ε := by
  have h : Tendsto (fun R : ℝ => exp (-(c / 2) * R ^ 2) * K) atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℝ => (c / 2) * R ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const K
  obtain ⟨R, h1, h2⟩ := ((h.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  exact ⟨R, h2, h1⟩

lemma exp_D_cont {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : Continuous fun u => exp (-c * D a u ^ 2) := by
  have := D_continuous a; fun_prop

theorem Lat.tail (L : Lat n) {c : ℝ} (hc : 0 < c) : ∀ ε > 0, ∃ C, ∀ᶠ m in atTop,
    √(L.N m) * ∫ u in {u | u ∈ Set.Icc 0 π ∧ C ≤ min u (π - u) * √(L.N m)}, exp (-c * D (L.kr m) u ^ 2) ≤ ε := by
  intro ε hε
  obtain ⟨R, hR, hR'⟩ := exists_R (K := √(π * L.B / (c / 2))) hc hε
  obtain ⟨C, hC⟩ := L.sep R
  refine ⟨C + 1, ?_⟩
  filter_upwards [hC, L.period_le (half_pos hc)] with m h1 h2
  set T := {u | u ∈ Set.Icc 0 π ∧ C + 1 ≤ min u (π - u) * √(L.N m)} with hT
  have hTs : T ⊆ Set.Icc 0 π := fun u hu => hu.1
  have hTm : MeasurableSet T := measurableSet_Icc.inter
    (measurableSet_le measurable_const ((measurable_id.min (measurable_const.sub measurable_id)).mul_const _))
  have hi : IntegrableOn (fun u => exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) (Set.Icc 0 π) :=
    ((exp_D_cont (L.kr m) (c / 2)).const_mul _).integrableOn_Icc
  have hle : ∫ u in T, exp (-c * D (L.kr m) u ^ 2)
      ≤ exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_on ((exp_D_cont (L.kr m) c).integrableOn_Icc.mono_set hTs)
      (hi.mono_set hTs) hTm fun u hu => exp_split hc hR ?_).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun u => by positivity) (Eventually.of_forall hTs))
    by_contra h
    have := h1 u hu.1 (not_le.1 h).le
    have h3 : C + 1 ≤ min u (π - u) * √(L.N m) := hu.2
    have h4 : min u (π - u) * √(L.N m) ≤ C := this
    linarith
  calc _ ≤ √(L.N m) * (exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) := by gcongr
    _ = exp (-(c / 2) * R ^ 2) * (√(L.N m) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans hR'

/-- The first resonance of an integer vector. -/
lemma lat_first {n : ℕ} (k : Fin n → ℝ) {B N q u : ℝ} (hB : 0 < B) (hN : 0 < N) (h2 : ∑ i, k i ^ 2 = N) (h4 : ∑ i, k i ^ 4 ≤ B * N)
    (hq : ∃ i, |k i| = q) (hq0 : 0 < q) (hu : 1 / q ≤ u) (hD : D k u ^ 2 ≤ √(N / B) / 4) : 1 / B ≤ u ^ 2 := by
  have hu0 : 0 < u := (by positivity : (0 : ℝ) < 1 / q).trans_le hu
  obtain ⟨i0, hi0⟩ := hq
  have hq4 : q ^ 4 ≤ B * N := by
    rw [← hi0, Even.pow_abs (by decide)]
    exact (Finset.single_le_sum (f := fun i => k i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)).trans h4
  have hq2 : q ^ 2 ≤ √(B * N) := le_sqrt_of_sq_le (by rw [← pow_mul]; exact hq4)
  have hs : √(N / B) * √(B * N) = N := by
    rw [← sqrt_mul (by positivity), show N / B * (B * N) = N ^ 2 by field_simp, sqrt_sq hN.le]
  have h1 : 1 / u ^ 2 ≤ q ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have : 1 ≤ q * u := by rwa [div_le_iff₀ hq0, mul_comm] at hu
    exact one_le_pow₀ this
  have hD' : D k u ^ 2 / u ^ 2 ≤ N / 4 := by
    calc _ = D k u ^ 2 * (1 / u ^ 2) := by ring
      _ ≤ √(N / B) / 4 * √(B * N) := by gcongr; exact h1.trans hq2
      _ = _ := by rw [div_mul_eq_mul_div, hs]
  have hpt : ∀ i, k i ^ 2 ≤ dpi (u * k i) ^ 2 / u ^ 2 + 4 * u ^ 2 / π ^ 2 * k i ^ 4 := fun i => by
    rcases le_total |u * k i| (π / 2) with h | h
    · rw [dpi_eq_abs h, sq_abs, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
      have : 0 ≤ 4 * u ^ 2 / π ^ 2 * k i ^ 4 := by positivity
      linarith
    · have h5 : (π / 2) ^ 2 ≤ u ^ 2 * k i ^ 2 := by rw [← mul_pow, ← sq_abs (u * k i)]; gcongr
      have h6 : 1 ≤ 4 * u ^ 2 / π ^ 2 * k i ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have h7 : 0 ≤ dpi (u * k i) ^ 2 / u ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg (k i))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [h2, Finset.sum_add_distrib, ← Finset.sum_div, ← D_sq, ← Finset.mul_sum] at hsum
  have h8 : 3 / 4 * N ≤ 4 * u ^ 2 / π ^ 2 * (B * N) := by
    have : 4 * u ^ 2 / π ^ 2 * ∑ i, k i ^ 4 ≤ 4 * u ^ 2 / π ^ 2 * (B * N) := by gcongr
    linarith
  have h9 : 3 / 4 ≤ 4 * u ^ 2 / π ^ 2 * B := by
    refine le_of_mul_le_mul_right (a := N) ?_ hN; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h9
  rw [div_le_iff₀ hB]
  nlinarith [pi_gt_three]

theorem Lat.far (L : Lat n) {c : ℝ} (hc : 0 < c) : ∀ ε > 0, ∀ᶠ m in atTop, ∀ q > 0, (∀ i, |L.kr m i| ≤ q) → (∃ i, |L.kr m i| = q) →
    √(L.N m) * ∫ u in Set.Icc (1 / q) (π / 2), exp (-c * D (L.kr m) u ^ 2) / u ^ 2 ≤ ε := by
  intro ε hε
  have hB := L.B_pos
  obtain ⟨R, hR, hR'⟩ := exists_R (K := L.B * √(π * L.B / (c / 2))) hc (half_pos hε)
  obtain ⟨C, hC⟩ := L.sep R
  have hlim : Tendsto (fun m => √(L.N m) * (√(L.B * L.N m) * exp (-(c * √(L.N m / L.B) / 4)) * π)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2 * exp (-x)) atTop (nhds 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun m => c * √(L.N m / L.B) / 4) atTop atTop := by
      have := (L.sqrtN_top.atTop_div_const (sqrt_pos.2 hB)).const_mul_atTop (show 0 < c / 4 by positivity)
      refine this.congr fun m => ?_
      rw [sqrt_div' _ hB.le]; ring
    have h3 := (h1.comp h2).const_mul (√L.B ^ 3 * 16 / c ^ 2 * π)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [L.N_pos] with m hm
    have hb := sqrt_pos.2 hB
    simp only [Function.comp]
    rw [sqrt_mul hB.le, sqrt_div' _ hB.le]
    field_simp
    norm_num
  filter_upwards [hC, L.period_le (half_pos hc), L.N_pos, L.four', hlim.eventually (ge_mem_nhds (half_pos hε)),
    L.sqrtN_top.eventually_gt_atTop (C * √L.B)] with m h1 h2 h3 h4 h5 h6 q hq0 hq hq'
  have hq4 : q ^ 4 ≤ L.B * L.N m := by
    obtain ⟨i0, hi0⟩ := hq'
    rw [← hi0, Even.pow_abs (by decide)]
    exact (Finset.single_le_sum (f := fun i => L.kr m i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)).trans h4
  have hq2 : q ^ 2 ≤ √(L.B * L.N m) := le_sqrt_of_sq_le (by rw [← pow_mul]; exact hq4)
  have hpt : ∀ u ∈ Set.Icc (1 / q) (π / 2), exp (-c * D (L.kr m) u ^ 2) / u ^ 2
      ≤ L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) + √(L.B * L.N m) * exp (-(c * √(L.N m / L.B) / 4)) := by
    intro u hu
    have hu0 : 0 < u := (by positivity : (0 : ℝ) < 1 / q).trans_le hu.1
    rcases le_total (D (L.kr m) u ^ 2) (√(L.N m / L.B) / 4) with h | h
    · have h7 := lat_first (L.kr m) hB h3 rfl h4 hq' hq0 hu.1 h
      have h8 : 1 / √L.B ≤ u := by
        refine le_of_sq_le_sq ?_ hu0.le
        rwa [div_pow, sq_sqrt hB.le, one_pow]
      have h9 : R ≤ D (L.kr m) u := by
        by_contra h10
        have h11 := h1 u ⟨hu0.le, by linarith [hu.2, pi_pos]⟩ (not_le.1 h10).le
        rw [min_eq_left (by linarith [hu.2])] at h11
        have h12 : u * √(L.N m) ≤ C := h11
        have hb := sqrt_pos.2 hB
        have : √(L.N m) ≤ C * √L.B := by
          rw [div_le_iff₀ hb] at h8
          calc √(L.N m) = 1 * √(L.N m) := (one_mul _).symm
            _ ≤ u * √L.B * √(L.N m) := by gcongr
            _ = u * √(L.N m) * √L.B := by ring
            _ ≤ _ := by gcongr
        linarith
      have h13 : 1 / u ^ 2 ≤ L.B := by rw [div_le_iff₀ (by positivity)]; rwa [div_le_iff₀ hB, mul_comm] at h7
      have : exp (-c * D (L.kr m) u ^ 2) / u ^ 2 ≤ L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) := by
        rw [div_eq_mul_one_div, mul_comm]
        gcongr
        exact exp_split hc hR h9
      have h14 : 0 ≤ √(L.B * L.N m) * exp (-(c * √(L.N m / L.B) / 4)) := by positivity
      linarith
    · have h7 : 1 / u ^ 2 ≤ q ^ 2 := by
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        have : 1 ≤ q * u := by have := hu.1; rwa [div_le_iff₀ hq0, mul_comm] at this
        exact one_le_pow₀ this
      have : exp (-c * D (L.kr m) u ^ 2) / u ^ 2 ≤ √(L.B * L.N m) * exp (-(c * √(L.N m / L.B) / 4)) := by
        rw [div_eq_mul_one_div, mul_comm]
        gcongr
        · exact h7.trans hq2
        · nlinarith
      have h14 : 0 ≤ L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) := by positivity
      linarith
  set K := √(L.B * L.N m) * exp (-(c * √(L.N m / L.B) / 4)) with hK
  have hKc : Continuous fun u => L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) + K :=
    (((exp_D_cont (L.kr m) (c / 2)).const_mul _).const_mul _).add continuous_const
  have hsub : Set.Icc (1 / q) (π / 2) ⊆ Set.Icc 0 π := Set.Icc_subset_Icc (by positivity) (by linarith [pi_pos])
  have hle : ∫ u in Set.Icc (1 / q) (π / 2), exp (-c * D (L.kr m) u ^ 2) / u ^ 2
      ≤ L.B * (exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) + K * π := by
    calc _ ≤ ∫ u in Set.Icc (1 / q) (π / 2), (L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) + K) := by
          refine setIntegral_mono_on ?_ hKc.integrableOn_Icc measurableSet_Icc hpt
          refine ContinuousOn.integrableOn_Icc ((exp_D_cont (L.kr m) c).continuousOn.div (by fun_prop) fun u hu => ?_)
          exact pow_ne_zero 2 ((by positivity : (0 : ℝ) < 1 / q).trans_le hu.1).ne'
      _ ≤ ∫ u in Set.Icc 0 π, (L.B * (exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) + K) :=
          setIntegral_mono_set hKc.integrableOn_Icc (Eventually.of_forall fun u => by positivity)
            (Eventually.of_forall hsub)
      _ = _ := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
            intervalIntegral.integral_add (((exp_D_cont (L.kr m) (c / 2)).const_mul _).const_mul _ |>.intervalIntegrable _ _)
              (by simp), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          simp [mul_comm]
  calc _ ≤ √(L.N m) * (L.B * (exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) + K * π) := by gcongr
    _ = exp (-(c / 2) * R ^ 2) * (L.B * (√(L.N m) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)))
        + √(L.N m) * (K * π) := by ring
    _ ≤ exp (-(c / 2) * R ^ 2) * (L.B * √(π * L.B / (c / 2))) + ε / 2 := by gcongr
    _ ≤ _ := by linarith

end Halfspace

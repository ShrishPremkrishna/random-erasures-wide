import Half.Cube
import Half.CosProd
import Half.LatInt

/-! # Slices: cosines of linear forms -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

/-! ### The formula -/

lemma int_cos_int (l : ℤ) : ∫ u in (0 : ℝ)..π, cos (l * u) = if l = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have h' : (l : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun u => cos u) h']
    simp [sin_int_mul_pi]

/-- A form with integer coefficients has integer values of the parity of the sum of the coefficients. -/
lemma lin_int {n : ℕ} (k : Fin n → ℤ) (x : Cube n) : ∃ l : ℤ, lin (fun i => (k i : ℝ)) x = (∑ i, k i : ℤ) + 2 * l := by
  refine ⟨∑ i, if x i then 0 else -k i, ?_⟩
  rw [lin, Int.cast_sum, Int.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp [sg]; ring

/-- The mean of `cos (b.x + c + (k.x - j) u)`. -/
noncomputable def slF {n : ℕ} (k b : Fin n → ℝ) (c j u : ℝ) : ℝ := Ex fun x => cos (lin b x + c + (lin k x - j) * u)

lemma slF_eq {n : ℕ} (k b : Fin n → ℝ) (c j u : ℝ) : slF k b c j u = cos (c - j * u) * ∏ i, cos (u * k i + b i) := by
  have := Ex_cos (fun i => u * k i + b i) (c - j * u)
  rw [← this, slF]
  refine Ex_congr fun x => ?_
  congr 1
  have : lin (fun i => u * k i + b i) x = u * lin k x + lin b x := by
    simp only [lin, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [this]; ring

lemma slF_cont {n : ℕ} (k b : Fin n → ℝ) (c j : ℝ) : Continuous (slF k b c j) := by
  unfold slF Ex; fun_prop

lemma integral_Ex {n : ℕ} (f : Cube n → ℝ → ℝ) (hf : ∀ x, Continuous (f x)) (a b : ℝ) :
    ∫ u in a..b, Ex (fun x => f x u) = Ex fun x => ∫ u in a..b, f x u := by
  unfold Ex
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun x _ => (hf x).intervalIntegrable _ _]

theorem slice_eq {n : ℕ} (k : Fin n → ℤ) (b : Fin n → ℝ) (c : ℝ) (j : ℤ) (hj : (∑ i, k i) % 2 = j % 2) :
    Ex (fun x => cos (lin b x + c) * (if lin (fun i => (k i : ℝ)) x = j then 1 else 0))
      = (1 / π) * ∫ u in (0)..(π / 2), (slF (fun i => (k i : ℝ)) b c j u + slF (fun i => (k i : ℝ)) b c j (-u)) := by
  set kr : Fin n → ℝ := fun i => (k i : ℝ) with hkr
  have hl : ∀ x, ∃ l : ℤ, lin kr x - j = 2 * l := fun x => by
    obtain ⟨l, hl⟩ := lin_int k x
    obtain ⟨r, hr⟩ : (2 : ℤ) ∣ (∑ i, k i) - j := Int.dvd_of_emod_eq_zero (by omega)
    refine ⟨r + l, ?_⟩
    have : ((∑ i, k i : ℤ) : ℝ) - j = 2 * r := by exact_mod_cast hr
    rw [hl]; push_cast at this ⊢; linarith
  have hper : ∀ u, slF kr b c j (u + π) = slF kr b c j u := fun u => Ex_congr fun x => by
    obtain ⟨l, hl⟩ := hl x
    rw [hl, show lin b x + c + 2 * (l : ℝ) * (u + π) = lin b x + c + 2 * l * u + l * (2 * π) by ring, cos_add_int_mul_two_pi]
  have hc := slF_cont kr b c j
  have h1 : Ex (fun x => cos (lin b x + c) * (if lin kr x = j then 1 else 0))
      = (1 / π) * ∫ u in (0)..π, (slF kr b c j u + slF kr b c j (-u)) / 2 := by
    have e : ∀ u, (slF kr b c j u + slF kr b c j (-u)) / 2 = Ex fun x => cos (lin b x + c) * cos ((lin kr x - j) * u) := fun u => by
      rw [slF, slF, ← Ex_add, ← Ex_div]
      refine Ex_congr fun x => ?_
      rw [mul_neg, ← sub_eq_add_neg, cos_add, cos_sub]; ring
    rw [intervalIntegral.integral_congr fun u _ => e u, integral_Ex _ fun x => by fun_prop, ← Ex_mul_left]
    refine Ex_congr fun x => ?_
    obtain ⟨l, hl⟩ := hl x
    have h2 := int_cos_int (2 * l)
    push_cast at h2
    rw [intervalIntegral.integral_const_mul, hl, h2]
    have h3 : lin kr x = j ↔ 2 * l = 0 := by
      rw [← sub_eq_zero, hl]; exact_mod_cast Iff.rfl
    simp only [h3]
    split_ifs
    · field_simp
    · simp
  set g : ℝ → ℝ := fun u => (slF kr b c j u + slF kr b c j (-u)) / 2 with hg
  have hgc : Continuous g := by fun_prop
  have h2 : ∫ u in (π / 2)..π, g u = ∫ u in (0)..(π / 2), g u := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) g π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hg]
    have e1 := hper (-u)
    have e2 := hper (u - π)
    rw [show -u + π = π - u by ring] at e1
    rw [sub_add_cancel] at e2
    rw [e1, show -(π - u) = u - π by ring, ← e2, add_comm]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 (π / 2)) (hgc.intervalIntegrable (π / 2) π), h2,
    ← intervalIntegral.integral_add (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [hg]; ring

/-! ### Bounds -/

lemma mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 := by nlinarith

lemma D_neg {n : ℕ} (a : Fin n → ℝ) (u : ℝ) : D a (-u) = D a u := by simp [D, dpi_neg]

lemma slF_le {n : ℕ} (k b : Fin n → ℝ) (c j u : ℝ) : |slF k b c j u| ≤ exp (dot b b / 2) * exp (-(1 / 4) * D k u ^ 2) := by
  rw [slF_eq, abs_mul, abs_prod]
  have h : ∀ i, |cos (u * k i + b i)| ≤ exp (b i ^ 2 / 2 + -(1 / 4) * dpi (u * k i) ^ 2) := fun i => by
    refine (abs_cos_le _).trans (exp_le_exp.2 ?_)
    have h1 := dpi_add_le (u * k i + b i) (-b i)
    rw [add_neg_cancel_right, dpi_neg] at h1
    have h2 := dpi_le_abs (b i)
    have h3 := dpi_nonneg (u * k i)
    have h4 := dpi_nonneg (u * k i + b i)
    have h5 : dpi (u * k i) ^ 2 ≤ (dpi (u * k i + b i) + |b i|) ^ 2 := by gcongr; linarith
    rw [← sq_abs (b i)]
    nlinarith [sq_nonneg (dpi (u * k i + b i) - |b i|)]
  calc _ ≤ 1 * ∏ i, exp (b i ^ 2 / 2 + -(1 / 4) * dpi (u * k i) ^ 2) := by
        gcongr
        · exact abs_cos_le_one _
        · exact h _
    _ = _ := by rw [one_mul, ← exp_sum, sum_add_distrib, ← mul_sum, ← sum_div, ← exp_add, D_sq, dot_self_eq]

lemma gauss_tail {N S : ℝ} (hN : 0 < N) (hS : 0 < S) :
    √N * ∫ u in Set.Ioi (S / √N), exp (-(N / 2) * u ^ 2) ≤ 2 / S := by
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  have hneg : -(√N * S / 2) < 0 := by have : 0 < √N * S / 2 := by positivity
                                      linarith
  have h : ∫ u in Set.Ioi (S / √N), exp (-(N / 2) * u ^ 2) ≤ ∫ u in Set.Ioi (S / √N), exp (-(√N * S / 2) * u) := by
    refine setIntegral_mono_on (integrable_exp_neg_mul_sq (by positivity)).integrableOn (integrableOn_exp_mul_Ioi hneg _)
      measurableSet_Ioi fun u (hu : S / √N < u) => exp_le_exp.2 ?_
    have hu' : S < u * √N := by rwa [div_lt_iff₀ hs] at hu
    have hu0 : 0 < u := (by positivity : 0 < S / √N).trans hu
    have : √N * S * u ≤ N * u ^ 2 := by
      calc _ ≤ √N * (u * √N) * u := by gcongr
        _ = √N * √N * u ^ 2 := by ring
        _ = _ := by rw [hss]
    linarith
  rw [integral_exp_mul_Ioi hneg] at h
  calc _ ≤ √N * (-exp (-(√N * S / 2) * (S / √N)) / -(√N * S / 2)) := by gcongr
    _ = exp (-(√N * S / 2) * (S / √N)) * (2 / S) := by field_simp
    _ ≤ 1 * (2 / S) := by
      gcongr
      refine exp_le_one_iff.2 ?_
      have : 0 ≤ √N * S / 2 * (S / √N) := by positivity
      linarith
    _ = _ := one_mul _

lemma gauss_half {N : ℝ} (hN : 0 < N) : k0 = √N / π * (2 * ∫ u in Set.Ioi (0 : ℝ), exp (-(N / 2) * u ^ 2)) := by
  rw [integral_gaussian_Ioi, k0]
  refine (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 ?_
  have h1 := mul_self_sqrt hN.le
  have h2 := mul_self_sqrt (show 0 ≤ π / (N / 2) by positivity)
  calc _ = √N * √N / π ^ 2 * (√(π / (N / 2)) * √(π / (N / 2))) := by ring
    _ = _ := by rw [h1, h2]; field_simp

variable {n : ℕ → ℕ}

/-- The slices see `cos (b.x + c)` as the whole cube does. All bounds are uniform. -/
theorem Lat.cos_slice (L : Lat n) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ m in atTop, ∀ (b : Fin (n m) → ℝ) (c : ℝ) (j : ℤ),
    dot b b ≤ C → |dot b (L.kr m)| ≤ δ * √(L.N m) → |(j : ℝ)| ≤ δ * √(L.N m) → j % 2 = ((L.p : ℕ) : ℤ) →
    |√(L.N m) * Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) - k0 * Ex (fun x => cos (lin b x + c))| ≤ ε := by
  obtain ⟨S0, hS0⟩ := L.tail (c := 1 / 4) (by norm_num) (ε / (4 * exp (C / 2))) (by positivity)
  set S : ℝ := max S0 (max (8 / ε) 1) with hS
  have hS1 : 1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS2 : 8 / ε ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS3 : S0 ≤ S := le_max_left _ _
  have hSp : 0 < S := by linarith
  set e2 : ℝ := ε / (4 * S) with he2
  have he2p : 0 < e2 := by positivity
  obtain ⟨μ, hμ, hprod⟩ := cos_prod_unif (max C (S ^ 2)) (half_pos he2p)
  refine ⟨min (μ / S) (e2 / 2 / S), by positivity, ?_⟩
  filter_upwards [hS0, L.N_pos, L.entry_small (μ / S) (by positivity), L.sqrtN_top.eventually_gt_atTop S] with m h1 hN h3 h4
  intro b c j hb hbk hj hjp
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  set s := √(L.N m) with hsd
  set F := slF (L.kr m) b c j with hF
  have hFc : Continuous F := slF_cont _ _ _ _
  set P := cos c * ∏ i, cos (b i) with hP
  have hP1 : |P| ≤ 1 := by
    rw [hP, abs_mul, abs_prod]
    exact mul_le_one_of (abs_cos_le_one _) (prod_nonneg fun i _ => abs_nonneg _)
      (prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _)
  set G : ℝ → ℝ := fun u => exp (-(L.N m / 2) * u ^ 2) with hG
  have hGc : Continuous G := by fun_prop
  have hGi : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  set a := S / s with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ π / 2 := by rw [ha, div_le_iff₀ hs]; nlinarith [pi_gt_three]
  -- near zero
  have near : ∀ u, |u| ≤ a → |F u - G u * P| ≤ e2 := fun u hu => by
    have hus : |u| * s ≤ S := by rwa [ha, le_div_iff₀ hs] at hu
    have q1 := hprod (n m) (fun i => u * L.kr m i) b ?_ (hb.trans (le_max_left _ _)) ?_ ?_
    · have e1 : dot (fun i => u * L.kr m i) (fun i => u * L.kr m i) = u ^ 2 * L.N m := by
        rw [dot_self_eq, Lat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e1, show -(u ^ 2 * L.N m) / 2 = -(L.N m / 2) * u ^ 2 by ring] at q1
      have q2 : |cos (c - j * u) - cos c| ≤ e2 / 2 := by
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [show c - j * u - c = -(j * u) by ring, abs_neg, abs_mul]
        have : |(j : ℝ)| ≤ e2 / 2 / S * s := hj.trans (by gcongr; exact min_le_right _ _)
        calc _ ≤ e2 / 2 / S * s * |u| := by gcongr
          _ = e2 / 2 / S * (|u| * s) := by ring
          _ ≤ e2 / 2 / S * S := by gcongr
          _ = _ := by field_simp
      have e3 : F u - G u * P = cos (c - j * u) * (∏ i, cos (u * L.kr m i + b i) - G u * ∏ i, cos (b i))
          + (cos (c - j * u) - cos c) * (G u * ∏ i, cos (b i)) := by rw [hF, slF_eq, hP]; ring
      have q3 : |G u * ∏ i, cos (b i)| ≤ 1 := by
        rw [abs_mul, abs_prod, abs_of_pos (exp_pos _)]
        refine mul_le_one_of (exp_le_one_iff.2 ?_) (prod_nonneg fun i _ => abs_nonneg _)
          (prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _)
        have : 0 ≤ L.N m / 2 * u ^ 2 := by positivity
        linarith
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * (e2 / 2) + e2 / 2 * 1 := by
            gcongr
            exact abs_cos_le_one _
        _ = _ := by ring
    · refine le_trans ?_ (le_max_right _ _)
      rw [dot_self_eq]
      calc ∑ i, (u * L.kr m i) ^ 2 = (|u| * s) ^ 2 := by
            rw [mul_pow, sq_abs, hsd, sq_sqrt hN.le, Lat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := by gcongr
    · intro i
      rw [abs_mul]
      calc _ ≤ |u| * (μ / S * s) := by gcongr; exact h3 i
        _ = μ / S * (|u| * s) := by ring
        _ ≤ μ / S * S := by gcongr
        _ = _ := by field_simp
    · have e1 : dot (fun i => u * L.kr m i) b = u * dot b (L.kr m) := by
        simp only [dot, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have : |dot b (L.kr m)| ≤ μ / S * s := hbk.trans (by gcongr; exact min_le_left _ _)
      rw [e1, abs_mul]
      calc _ ≤ |u| * (μ / S * s) := by gcongr
        _ = μ / S * (|u| * s) := by ring
        _ ≤ μ / S * S := by gcongr
        _ = _ := by field_simp
  have hpar : (∑ i, L.k m i) % 2 = j % 2 := by
    have := L.par m
    have : ((L.p : ℕ) : ℤ) % 2 = ((L.p : ℕ) : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast L.p.2)
    omega
  have hform : Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) = (1 / π) * ∫ u in (0)..(π / 2), (F u + F (-u)) :=
    slice_eq (L.k m) b c j hpar
  have hΦ : Continuous fun u => F u + F (-u) := by fun_prop
  have hΨ : Continuous fun u => 2 * (G u * P) := by fun_prop
  -- the three pieces
  have I1 : |∫ u in (0)..a, ((F u + F (-u)) - 2 * (G u * P))| ≤ 2 * e2 * a := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := 2 * e2)
      (f := fun u => (F u + F (-u)) - 2 * (G u * P)) fun u hu => by
        rw [Set.uIoc_of_le ha0.le] at hu
        have hu1 : |u| ≤ a := by rw [abs_of_pos hu.1]; exact hu.2
        have n1 := near u hu1
        have n2 := near (-u) (by rwa [abs_neg])
        have hGn : G (-u) = G u := by simp [hG]
        rw [hGn] at n2
        rw [norm_eq_abs, show F u + F (-u) - 2 * (G u * P) = (F u - G u * P) + (F (-u) - G u * P) by ring]
        exact (abs_add_le _ _).trans (by linarith)
    rwa [sub_zero, abs_of_pos ha0] at this
  have I2 : |∫ u in a..(π / 2), (F u + F (-u))| ≤ 2 * exp (C / 2) * (ε / (4 * exp (C / 2)) / s) := by
    have hpt : ∀ u, |F u + F (-u)| ≤ 2 * exp (C / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) := fun u => by
      have a1 := slF_le (L.kr m) b c j u
      have a2 := slF_le (L.kr m) b c j (-u)
      rw [D_neg] at a2
      have a3 : exp (dot b b / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) ≤ exp (C / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) := by gcongr
      exact (abs_add_le _ _).trans (by linarith)
    have hEc := exp_D_cont (L.kr m) (1 / 4)
    refine (intervalIntegral.abs_integral_le_integral_abs ha1).trans ?_
    refine (intervalIntegral.integral_mono_on ha1 (hΦ.abs.intervalIntegrable _ _) ((hEc.const_mul _).intervalIntegrable _ _)
      fun u _ => hpt u).trans ?_
    rw [intervalIntegral.integral_const_mul]
    gcongr
    rw [le_div_iff₀ hs, mul_comm]
    refine le_trans ?_ h1
    gcongr
    rw [intervalIntegral.integral_of_le ha1]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => (exp_pos _).le) (Eventually.of_forall fun u hu => ?_)
    · exact hEc.integrableOn_Icc.mono_set fun u hu => hu.1
    · have hu0 : 0 < u := ha0.trans hu.1
      refine ⟨⟨hu0.le, by linarith [hu.2, pi_pos]⟩, ?_⟩
      rw [min_eq_left (by linarith [hu.2])]
      have := hu.1
      rw [ha, div_lt_iff₀ hs] at this
      exact hS3.trans this.le
  have I3 : |∫ u in Set.Ioi a, 2 * (G u * P)| ≤ 2 * (2 / S / s) := by
    rw [integral_const_mul, integral_mul_const, abs_mul, abs_mul, abs_two]
    have h5 := gauss_tail hN hSp
    have h6 : 0 ≤ ∫ u in Set.Ioi a, G u := integral_nonneg fun u => (exp_pos _).le
    rw [abs_of_nonneg h6]
    calc _ ≤ 2 * ((2 / S / s) * 1) := by
          gcongr
          rw [le_div_iff₀ hs, mul_comm]; exact h5
      _ = _ := by ring
  have e4 : k0 * Ex (fun x => cos (lin b x + c)) = s / π * ∫ u in Set.Ioi 0, 2 * (G u * P) := by
    rw [Ex_cos, gauss_half hN, integral_const_mul, integral_mul_const]; ring
  have hi : ∀ t : Set ℝ, IntegrableOn (fun u => 2 * (G u * P)) t := fun t => ((hGi.mul_const P).const_mul 2).integrableOn
  have e5 : ∫ u in Set.Ioi 0, 2 * (G u * P) = (∫ u in (0)..a, 2 * (G u * P)) + ∫ u in Set.Ioi a, 2 * (G u * P) := by
    rw [intervalIntegral.integral_of_le ha0.le, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi _) (hi _),
      Set.Ioc_union_Ioi_eq_Ioi ha0.le]
  have e6 : s * Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) - k0 * Ex (fun x => cos (lin b x + c))
      = s / π * ((∫ u in (0)..a, ((F u + F (-u)) - 2 * (G u * P))) + (∫ u in a..(π / 2), (F u + F (-u))) - ∫ u in Set.Ioi a, 2 * (G u * P)) := by
    rw [hform, e4, e5, intervalIntegral.integral_sub (hΦ.intervalIntegrable _ _) (hΨ.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hΦ.intervalIntegrable 0 a) (hΦ.intervalIntegrable a (π / 2))]
    ring
  rw [e6, abs_mul, abs_of_pos (by positivity : 0 < s / π)]
  have hS4 : 2 / S ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hS2
    rw [div_le_iff₀ hSp]; linarith
  calc _ ≤ s / π * (2 * e2 * a + 2 * exp (C / 2) * (ε / (4 * exp (C / 2)) / s) + 2 * (2 / S / s)) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add I1 I2)) I3)
    _ = (ε + 2 * (2 / S)) / π := by rw [he2, ha]; field_simp; ring
    _ ≤ (ε + 2 * (ε / 4)) / 3 := by gcongr; exact pi_gt_three.le
    _ ≤ ε := by linarith

end Halfspace

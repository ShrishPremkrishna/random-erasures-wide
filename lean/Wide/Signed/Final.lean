import Wide.Signed.LowHigh
import Wide.Signed.Saving
import Wide.Signed.Tent
import Wide.Signed.SmoothH
import Common.Tails

/-! # The step `Signed`: (3.2) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem capQ_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) : 0 ≤ capQ p g v :=
  EQ_nonneg hp hp1 fun I x => by
    have h := abs_mul (g I x) (Real.sign (zq p v I x))
    have h7 : |g I x| * |Real.sign (zq p v I x)| ≤ 1 * 1 := mul_le_mul (hg I x) (Halfspace.Erasure.Scalar.abs_sign_le _) (abs_nonneg _) zero_le_one
    exact mul_nonneg (by linarith [le_abs_self (g I x * Real.sign (zq p v I x))]) (le_min (abs_nonneg _) zero_le_two)

/-- The cutoff `t0 = 1.5 / max v`. -/
theorem cutoff (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i, 0 ≤ v i) {M : ℝ} (hM : ∀ i, v i ^ 2 ≤ M) {s : ℝ} (hs : 0 < s) (hsM : s ^ 2 * M ≤ 2.25) :
    ∃ t0, s ≤ t0 ∧ (∀ i, t0 * v i ≤ 1.5) ∧ t0 ≤ LB v ∧ 1 ≤ B4 v * (t0 / 1.5) ^ 4 ∧ 0 < B4 v ∧ B4 v ≤ M := by
  have hne : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hv
  obtain ⟨i, hi⟩ := Finite.exists_max v
  have m0 : 0 < v i := by
    rcases (h0 i).eq_or_lt with h | h
    · have : ∀ j, v j ^ 2 = 0 := fun j => by have := h0 j; have := hi j; have : v j = 0 := by linarith
                                             rw [this]; norm_num
      simp [this] at hv
    · exact h
  have hB : v i ^ 4 ≤ B4 v := single_le_sum (f := fun j => v j ^ 4) (fun j _ => by positivity) (mem_univ i)
  have hB' : B4 v ≤ v i ^ 2 := by
    calc B4 v ≤ ∑ j, v i ^ 2 * v j ^ 2 := sum_le_sum fun j _ => by
          have : v j ^ 2 ≤ v i ^ 2 := pow_le_pow_left₀ (h0 j) (hi j) 2
          calc v j ^ 4 = v j ^ 2 * v j ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = _ := by rw [← mul_sum, hv, mul_one]
  have hB0 : 0 < B4 v := lt_of_lt_of_le (by positivity) hB
  refine ⟨1.5 / v i, ?_, fun j => ?_, ?_, ?_, hB0, hB'.trans (hM i)⟩
  · rw [le_div_iff₀ m0]
    refine le_of_sq_le_sq ?_ (by norm_num)
    calc (s * v i) ^ 2 = s ^ 2 * v i ^ 2 := by ring
      _ ≤ s ^ 2 * M := by gcongr; exact hM i
      _ ≤ _ := by linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ m0]; gcongr; exact hi j
  · have h1 : √(B4 v) ≤ v i := by rw [sqrt_le_left m0.le]; exact hB'
    rw [LB]; gcongr; norm_num
  · rw [div_div, mul_comm (v i), ← div_div, div_self (by norm_num), one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]; exact hB

/-- The extension of the Gaussian integral beyond the cutoff. -/
theorem ext_tail (hp : 0 < p) (hp1 : p ≤ 1 / 20) {t0 : ℝ} (h5 : 5 ≤ t0) (hm : 1 ≤ B4 v * (t0 / 1.5) ^ 4) : 2 / π * TI 0 ((1 - p) / 2) t0 ≤ 0.00004 * (B4 v / p) := by
  have h1 := TI0_tail (c := (1 - p) / 2) (L := t0) (by linarith) (by linarith) le_rfl
  have ht4 : 0 < t0 ^ 4 := by positivity
  have h2 : exp (-((1 - p) / 2 * t0 ^ 2)) ≤ 0.0067 / (0.475 * t0 ^ 2) ^ 2 := by
    set x := 0.475 * t0 ^ 2 with hx
    have hx1 : 11.875 ≤ x := by rw [hx]; nlinarith
    have h3 : exp (-((1 - p) / 2 * t0 ^ 2)) ≤ exp (-x) := exp_le_exp.2 (neg_le_neg (by rw [hx]; gcongr; linarith))
    refine h3.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h4 := exp_ge_sq (y := x / 3) (by linarith)
    have h5 : exp (-(2 / 3 * x)) ≤ 0.00037 := exp_up 7 64 (x := 0.91) (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num)
    calc exp (-x) * x ^ 2 ≤ exp (-x) * (18 * exp (x / 3)) := by gcongr; linarith
      _ = 18 * exp (-(2 / 3 * x)) := by rw [show -(2 / 3 * x) = -x + x / 3 by ring, exp_add]; ring
      _ ≤ _ := by linarith
  have hK : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
  have h3 : TI 0 ((1 - p) / 2) t0 ≤ 0.0067 / (0.475 * t0 ^ 2) ^ 2 / 0.95 / 5 := by
    refine h1.trans ?_
    rw [show 2 * ((1 - p) / 2) = 1 - p by ring]
    gcongr; linarith
  have h4 : 101.25 / t0 ^ 4 ≤ B4 v / p := by
    rw [div_le_div_iff₀ ht4 hp]
    have : 5.0625 ≤ B4 v * t0 ^ 4 := by rw [div_pow] at hm; norm_num at hm ⊢; linarith
    linarith
  calc _ ≤ 0.63662 * (0.0067 / (0.475 * t0 ^ 2) ^ 2 / 0.95 / 5) := mul_le_mul hK h3 (TI_nonneg 0 (by linarith)) (by norm_num)
    _ = 0.63662 * 0.0067 / 0.475 ^ 2 / 0.95 / 5 / t0 ^ 4 := by field_simp
    _ ≤ 0.00004 * (101.25 / t0 ^ 4) := by rw [← mul_div_assoc]; gcongr; norm_num
    _ ≤ _ := by gcongr

/-- The step from the parts and the arithmetic of the constants. -/
theorem signed_of {c : Consts} {s : Stage} (hchar : Char c) (hsp : Sparse c) (hsm : Smooth c) (htail : Tail c s) {Y st M γ β sv cB cd hb Bm : ℝ}
    (hY : Y ≤ s.y1) (p20 : c.p0 ≤ 1 / 20) (h5 : 5 ≤ st) (hst : st ^ 2 * (c.mb * c.p0) ≤ 2.25) (hmb : 0 ≤ c.mb) (hBm : c.mb * c.p0 ≤ 0.09) (hBm' : s.b1 * c.p0 ≤ Bm)
    (htents : ∀ (n : ℕ) (v : Fin n → ℝ) (p t0 : ℝ), 0 < p → p ≤ c.p0 → Dir c p v → 0 ≤ del p v → (∀ i, t0 * v i ≤ 1.5) →
      IntegrableOn (fun t => (∑ i, Ed p t v i) / t) (Set.Ioc 0 t0) ∧ 2 / π / √p * ∫ t in Set.Ioc (0 : ℝ) t0, (∑ i, Ed p t v i) / t ≤ cB * B4 v + cd * del p v)
    (hhigh : ∀ (n : ℕ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (p t0 : ℝ), 0 < p → p ≤ c.p0 → ∑ i, v i ^ 2 = 1 → 0 < B4 v → (∀ I x, |g I x| ≤ 1) → t0 ≤ LB v → st ≤ t0 →
      1 ≤ B4 v * (t0 / 1.5) ^ 4 → B4 v ≤ Bm → 2 / π / √p * ∫ t in t0..LB v, Sg p g v t ≤ hb * (B4 v / p))
    (hM : 0 < M) (hM2 : 3 + s.b1 ≤ M ^ 2) (hy0 : 0 ≤ Y) (hr : c.p0 * 16 * M / 6 ≤ Y) (hγ : 0 ≤ γ) (hγ' : c.p0 * (M / 6 - Y / 2) ≤ γ) (hβ : 0 ≤ β) (hβ' : c.p0 ^ 2 * M / 12 ≤ β)
    (hsv : 12 * sv ≤ 0.7978 * (3 * Y - 15 * γ - 105 * (β + Y * Bm / 24)) - 0.01662 * Y) (hsv0 : 0 ≤ 3 * Y - 15 * γ - 105 * (β + Y * Bm / 24)) (hcB : sv ≤ cB)
    (n1 : c.lD ≤ 0.6) (n2 : c.lD ≤ 0.7978 - cd - s.td) (n3 : s.lb ≤ (0.7978 - cd) * c.cs - c.c4 - 0.00004 - hb - s.tb - (cB - sv) * c.p0) : Signed c s := fun n g v p k hp hp1 hg hd hin hk hk1 hy' => by
  have hy : Y ≤ EQ p fun I x => |zq p v I x| := hY.trans hy'
  have hp20 : p ≤ 1 / 20 := hp1.trans p20
  have hdp := sqrt_pos.2 hp
  have hv := hd.unit
  have hMv : ∀ i, v i ^ 2 ≤ c.mb * c.p0 := fun i => (hd.small i).trans (by gcongr)
  obtain ⟨t0, a1, a2, a3, a4, a5, a6⟩ := cutoff hv hd.pos hMv (by linarith : 0 < st) hst
  set b := B4 v / p with hbdef
  have hBb : B4 v = p * b := by rw [hbdef]; field_simp
  have hb0 : 0 < b := div_pos a5 hp
  have hBB : B4 v ≤ Bm := by
    rw [hBb]
    calc p * b ≤ c.p0 * s.b1 := mul_le_mul hp1 hin.2 hb0.le (hp.le.trans hp1)
      _ ≤ _ := by linarith
  have hB9 : B4 v ≤ 0.09 := a6.trans hBm
  have ht5 : 5 ≤ t0 := h5.trans a1
  have dn : 0 ≤ del p v := by
    obtain ⟨_, e⟩ := del_eq (p := p) v
    rw [e]; exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg (hchar n v p t hp hp1 hd).1 (sq_nonneg _))
  have x1 := hsp n v p hp hp1 hd
  have x2 := hsm n v p hp hp1 hd
  have x3 := htail n v p k hp hp1 hd hin hk hk1
  have x4 := hhigh n g v p t0 hp hp1 hv a5 hg.le a3 a1 a4 hBB
  obtain ⟨i5, x5⟩ := htents n v p t0 hp hp1 hd dn a2
  obtain ⟨i6, x6⟩ := saving hp hp20 hv hd.pos hB9 ht5 a2 hM (by linarith [hin.2] : 3 + B4 v / p ≤ M ^ 2) hy hy0
    (by refine le_trans ?_ hr; gcongr) hγ
    (by rcases le_total 0 (M / 6 - Y / 2) with h | h
        · exact (mul_le_mul_of_nonneg_right hp1 h).trans hγ'
        · exact (mul_nonpos_of_nonneg_of_nonpos hp.le h).trans hγ) hβ (by refine le_trans ?_ hβ'; gcongr)
  have x7 := ext_tail (v := v) hp hp20 ht5 a4
  have x8 := low_part hp hp20 hv hd.pos hB9 ht5 a2 hg.le
  have x9 := capQ_nonneg (v := v) hp.le (by linarith) hg.le
  -- (6.6) under the integral
  have y1 : ∫ t in (0 : ℝ)..t0, S1 p v t ≤ (∫ t in Set.Ioc (0 : ℝ) t0, Rr p v t * S0 p v t / t) + ∫ t in Set.Ioc (0 : ℝ) t0, (∑ i, Ed p t v i) / t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_add i6 i5]
    refine setIntegral_mono_on ((continuous_S1 v).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (i6.add i5) measurableSet_Ioc fun t ht => ?_
    have h1 := eight hp hp20 hd.pos ht.1.le fun i => by
      have h2 : 0 ≤ t * v i := mul_nonneg ht.1.le (hd.pos i)
      have h3 : t * v i ≤ 1.5 := (mul_le_mul_of_nonneg_right ht.2 (hd.pos i)).trans (a2 i)
      have h4 := ang_cos hd.pos a2 (Set.Ioc_subset_Icc_self ht) i
      nlinarith
    have h2 : S1 p v t = (EI p fun I => (∏ i ∈ univ \ I, cos (t * v i)) * Ex fun x => sin (t * |lin (restr v I) x|)) / t := by
      rw [← EI_div]; unfold S1 EQ; refine EI_congr fun I => ?_
      rw [mul_div_assoc, ← Ex_div, ← Ex_mul_left]
      exact Ex_congr fun x => by
        change wI v I t * sc |lin (restr v I) x| t = _
        rw [sc_eq _ ht.1, wI]
    rw [h2, ← add_div]
    exact div_le_div_of_nonneg_right h1 ht.1.le
  have y2 : (EQ p fun I x => g I x * sL (LB v) (lin v x)) / √p = 2 / π / √p * (∫ t in (0 : ℝ)..t0, Sg p g v t) + 2 / π / √p * ∫ t in t0..LB v, Sg p g v t := by
    rw [sL_mean hg.dep (by linarith), ← intervalIntegral.integral_add_adjacent_intervals ((continuous_Sg g v).intervalIntegrable 0 t0) ((continuous_Sg g v).intervalIntegrable t0 (LB v))]; ring
  have y3 : (EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)) / √p = k0 / √(1 - p) * EQ p fun I x => |hn p (zq p v I x)| := by
    rw [div_eq_inv_mul (EQ p fun I x => Q1 (√p / √(1 - p) * |zq p v I x|)), ← EQ_mul_left, ← EQ_mul_left]
    exact EQ_congr fun I x => by rw [hn_eq hp (by linarith)]; ring
  have y4 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ 2 / π / √p)
  rw [mul_add] at y4
  have y5 : 0.7978 * del p v ≤ k0 / √(1 - p) * del p v := by
    refine mul_le_mul_of_nonneg_right (k0_num.1.le.trans ?_) dn
    rw [le_div_iff₀ (sqrt_pos.2 (by linarith))]
    exact mul_le_of_le_one_right k0_pos.le (sqrt_le_one.2 (by linarith))
  -- the saving in numbers
  have y6 : sv * B4 v ≤ B4 v / 12 * (k0 * (3 * Y - 15 * γ - 105 * (β + Y * B4 v / 24)) - 2 / π * Y * TI 4 (1 / 2) 4) := by
    have hK : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
    have h1 : TI 4 (1 / 2) 4 ≤ 0.0261 := by
      refine (TI4_tail (r := 0.00034) (by norm_num) (by norm_num) (exp_up 8 1 (x := 0) (by norm_num) le_rfl (by norm_num) (by norm_num))).trans ?_
      norm_num
    have h0 : 0 ≤ TI 4 (1 / 2) 4 := TI_nonneg 4 (by norm_num)
    have h2 : 2 / π * Y * TI 4 (1 / 2) 4 ≤ 0.01662 * Y := by
      calc _ ≤ 0.63662 * Y * 0.0261 := by gcongr
        _ ≤ _ := by linarith
    have h3 : 3 * Y - 15 * γ - 105 * (β + Y * Bm / 24) ≤ 3 * Y - 15 * γ - 105 * (β + Y * B4 v / 24) := by
      have : Y * B4 v ≤ Y * Bm := by gcongr
      linarith
    have h4 : 0.7978 * (3 * Y - 15 * γ - 105 * (β + Y * Bm / 24)) ≤ k0 * (3 * Y - 15 * γ - 105 * (β + Y * B4 v / 24)) := mul_le_mul k0_num.1.le h3 hsv0 k0_pos.le
    have := mul_le_mul_of_nonneg_left (by linarith : 12 * sv ≤ k0 * (3 * Y - 15 * γ - 105 * (β + Y * B4 v / 24)) - 2 / π * Y * TI 4 (1 / 2) 4) (by positivity : 0 ≤ B4 v / 12)
    linarith
  have y7 : (cB - sv) * B4 v ≤ (cB - sv) * c.p0 * b := by
    rw [hBb, ← mul_assoc]; gcongr
  have y8 : c.lD * (del p v - c.cs * b) ≤ (0.7978 - cd - s.td) * (del p v - c.cs * b) := mul_le_mul_of_nonneg_right n2 (by linarith)
  have y9 : c.lD * capQ p g v ≤ 0.6 * capQ p g v := mul_le_mul_of_nonneg_right n1 x9
  have y10 := mul_le_mul_of_nonneg_right n3 hb0.le
  rw [y2, Dw]
  rw [y3] at x6
  linarith

theorem signedO1 (h : Tail rowO O1) : Signed rowO O1 := by
  refine signed_of (Y := 0.745) (st := 5) (M := 2.1909) (γ := 0) (β := 0.000457) (sv := 0.1248) (cB := 0.175) (cd := 0.053) (hb := 0.001) (Bm := 0.09) charO sparseO smoothO h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun n v p t0 hp hp1 hd hδ h2 => tentsO hp hp1 hd.unit hd.pos hδ hd.small h2)
    (fun n g v p t0 hp hp1 hv hB hg hL h5 hm _ => highO1 hp hv hB hg hL hp1 h5 hm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [rowO, O1]

theorem signedO2 (h : Tail rowO O2) : Signed rowO O2 := by
  refine signed_of (Y := 0.773) (st := 5) (M := 2) (γ := 0) (β := 0.000457) (sv := 0.1454) (cB := 0.175) (cd := 0.053) (hb := 0.00011) (Bm := 0.02) charO sparseO smoothO h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun n v p t0 hp hp1 hd hδ h2 => tentsO hp hp1 hd.unit hd.pos hδ hd.small h2)
    (fun n g v p t0 hp hp1 hv hB hg hL h5 hm hBm => highO2 hp hv hB hg hL hp1 h5 hm hBm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [rowO, O2]

theorem signedO3 (h : Tail rowO O3) : Signed rowO O3 := by
  refine signed_of (Y := 0.773) (st := 5) (M := 2) (γ := 0) (β := 0.000457) (sv := 0.1454) (cB := 0.175) (cd := 0.053) (hb := 0.00011) (Bm := 0.02) charO sparseO smoothO h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun n v p t0 hp hp1 hd hδ h2 => tentsO hp hp1 hd.unit hd.pos hδ hd.small h2)
    (fun n g v p t0 hp hp1 hv hB hg hL h5 hm hBm => highO2 hp hv hB hg hL hp1 h5 hm hBm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [rowO, O3]

/-- Mean zero: one proof for every range with `b ≤ 2` and `y1 = .71`. -/
theorem signedB {s : Stage} (h : Tail rowB s) (h1 : 0.71 ≤ s.y1) (h3 : s.b1 ≤ 2) (h4 : s.td = 0.23) (h5 : s.lb + s.tb ≤ 0.0195) : Signed rowB s := by
  refine signed_of (Y := 0.71) (st := 7.5) (M := 2.2361) (γ := 0.00036) (β := 0.000075) (sv := 0.1314) (cB := 0.172) (cd := 0.02) (hb := 0.00005) (Bm := 0.04) charB sparseB smoothB h h1 ?_ ?_ ?_ ?_ ?_ ?_
    (fun n v p t0 hp hp1 hd hδ h2 => tentsB hp hp1 hd.unit hd.pos hδ hd.small h2)
    (fun n g v p t0 hp hp1 hv hB hg hL h5 hm hBm => highB hp hv hB hg hL hp1 h5 hm hBm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [rowB, h4]
  all_goals linarith

theorem signedB0 (h : Tail rowB B0) : Signed rowB B0 := by
  refine signedB h ?_ ?_ rfl ?_ <;> norm_num [B0]
theorem signedB1 (h : Tail rowB B1) : Signed rowB B1 := by
  refine signedB h ?_ ?_ rfl ?_ <;> norm_num [B1]
theorem signedB2 (h : Tail rowB B2) : Signed rowB B2 := by
  refine signedB h ?_ ?_ rfl ?_ <;> norm_num [B2]
theorem signedB3 (h : Tail rowB B3) : Signed rowB B3 := by
  refine signedB h ?_ ?_ rfl ?_ <;> norm_num [B3]
theorem signedB4 (h : Tail rowB B4') : Signed rowB B4' := by
  refine signedB h ?_ ?_ rfl ?_ <;> norm_num [B4']

end
end Halfspace.Erasure.Wide

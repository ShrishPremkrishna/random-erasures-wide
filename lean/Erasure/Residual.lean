import Erasure.Star

/-! # The coefficients of the averaged predictor from degree two (Lemmas 5.5 and 5.6) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem Hc_zero (A : Finset (Fin n)) : Hc (0 : Fin n → ℝ) A = 0 := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst h; simp [Hc, gam]
  · obtain ⟨i, hi⟩ := h
    rw [Hc, prod_eq_zero hi rfl, mul_zero]

theorem Hc_dirn {v : Fin n → ℝ} {I A : Finset (Fin n)} (h : ¬ A ⊆ I) : Hc (dirn v I) A = 0 := by
  obtain ⟨i, hi, hI⟩ := not_subset.1 h
  rw [Hc, prod_eq_zero hi (by simp [dirn, restr, hI]), mul_zero]

/-- Where the mask is empty of `v`, `u = 0`. -/
theorem uu_eq_zero (p : ℝ) {v : Fin n → ℝ} {I : Finset (Fin n)} (h : msq v I = 0) : uu p v I = 0 := by rw [uu, h]; simp

namespace Setup
variable {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {lam : ℝ} (s : Setup p f g v lam)
include s

theorem sixth : ∑ i, v i ^ 6 ≤ 5 / 2 * p * B4 v := by
  rw [B4, mul_sum]; refine sum_le_sum fun i _ => ?_
  calc v i ^ 6 = v i ^ 2 * v i ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (s.small i) (by positivity)

/-- `u ^ |A| H(w_I)_A = H(v_I / d)_A`. -/
theorem u_Hc (I A : Finset (Fin n)) : uu p v I ^ A.card * Hc (dirn v I) A = (if A ⊆ I then Hc v A else 0) / √p ^ A.card := by
  have hd := sqrt_pos.2 s.hp
  rw [← Hc_restr, eq_div_iff (by positivity), restr_eq v I, Hc_mul, sqrt_msq s.hp, mul_pow]
  ring

/-- One level of Lemma 5.5. -/
theorem level_dev {j : ℕ} (hj : 2 ≤ j) :
    ∑ A ∈ lev n j, EI p (fun I => (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2) ≤
      aj j * ((j : ℝ) ^ 2 * (2 + 5 / 2 * (j : ℝ) ^ 2) / 4) * (B4 v / p) := by
  have hp := s.hp
  have hd := sqrt_pos.2 hp
  have hb := s.b_nonneg
  have hdev := EI_dev hp s.p_le_one s.unit
  have h1 : ∀ A ∈ lev n j, EI p (fun I => (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2) ≤
      (j : ℝ) ^ 2 / 4 * (EI p (fun I => (uu p v I ^ 2 - 1) ^ 2 * Hc (dirn v I) A ^ 2) + Hc v A ^ 2 * (B4 v / p + (msq v A / p) ^ 2)) := fun A hA => by
    have hAj := mem_lev.1 hA
    have h2 : ∀ I, (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2 ≤
        (j : ℝ) ^ 2 / 4 * ((uu p v I ^ 2 - 1) ^ 2 * Hc (dirn v I) A ^ 2 + Hc v A ^ 2 / p ^ A.card * (if A ⊆ I then (uu p v I ^ 2 - 1) ^ 2 else 0)) := fun I => by
      have h3 := pow_dev (uu_nonneg p v I) hj
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Hc (dirn v I) A))
      have h5 : (uu p v I ^ j * Hc (dirn v I) A) ^ 2 = if A ⊆ I then Hc v A ^ 2 / p ^ A.card else 0 := by
        rw [← hAj, s.u_Hc, div_pow, ← pow_mul, mul_comm A.card 2, pow_mul, sq_sqrt hp.le]
        split_ifs <;> simp
      have h6 : Hc v A ^ 2 / p ^ A.card * (if A ⊆ I then (uu p v I ^ 2 - 1) ^ 2 else 0) = (uu p v I ^ 2 - 1) ^ 2 * (uu p v I ^ j * Hc (dirn v I) A) ^ 2 := by
        rw [h5]; split_ifs <;> ring
      rw [h6, hAj]
      refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> ring
    refine (EI_mono hp.le s.p_le_one h2).trans ?_
    rw [EI_mul_left, EI_add, EI_mul_left, EI_subset]
    have h3 := EI_union_sq hp s.p_le_one s.unit A
    have h4 : Hc v A ^ 2 / p ^ A.card * (p ^ A.card * EI p fun I => (uu p v (I ∪ A) ^ 2 - 1) ^ 2) = Hc v A ^ 2 * EI p fun I => (uu p v (I ∪ A) ^ 2 - 1) ^ 2 := by
      field_simp
    rw [h4]; gcongr
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h2 : ∑ A ∈ lev n j, EI p (fun I => (uu p v I ^ 2 - 1) ^ 2 * Hc (dirn v I) A ^ 2) ≤ aj j * (B4 v / p) := by
    rw [← EI_sum]
    simp only [← mul_sum]
    calc _ ≤ EI p fun I => (uu p v I ^ 2 - 1) ^ 2 * aj j := EI_mono hp.le s.p_le_one fun I => mul_le_mul_of_nonneg_left (Hlev_le_aj (dirn_le v I) j) (sq_nonneg _)
      _ = EI p (fun I => (uu p v I ^ 2 - 1) ^ 2) * aj j := EI_mul_right _ _
      _ ≤ (B4 v / p) * aj j := mul_le_mul_of_nonneg_right hdev (aj_nonneg j)
      _ = _ := mul_comm _ _
  have h3 : ∑ A ∈ lev n j, Hc v A ^ 2 * (B4 v / p + (msq v A / p) ^ 2) ≤ aj j * (B4 v / p) + aj j * ((j : ℝ) ^ 2 * (5 / 2 * (B4 v / p))) := by
    have e : ∀ A, Hc v A ^ 2 * (B4 v / p + (msq v A / p) ^ 2) = Hc v A ^ 2 * (B4 v / p) + Hc v A ^ 2 * (∑ i ∈ A, v i ^ 2) ^ 2 / p ^ 2 := fun A => by
      rw [msq]; ring
    simp only [e]
    rw [sum_add_distrib, ← sum_mul, ← sum_div]
    have h4 := Hlev_le_aj s.unit.le j
    have h5 := Hlev_weighted s.unit.le j
    have h6 : aj j * ((j : ℝ) ^ 2 * ∑ i, v i ^ 6) ≤ aj j * ((j : ℝ) ^ 2 * (5 / 2 * p * B4 v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.sixth (by positivity)) (aj_nonneg j)
    refine add_le_add (mul_le_mul_of_nonneg_right h4 hb) ?_
    rw [div_le_iff₀ (by positivity)]
    refine (h5.trans h6).trans (le_of_eq ?_)
    field_simp
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2 / 4)
  refine h4.trans (le_of_eq ?_); ring

/-- Lemma 5.5. -/
theorem masks_dev : EI p (fun I => starSq fun A => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ≤ 25 * (B4 v / p) := by
  have hp := s.hp
  have hb := s.b_nonneg
  have hn : ∀ A, 0 ≤ EI p fun I => (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2 := fun A => EI_nonneg hp.le s.p_le_one fun I => sq_nonneg _
  set L : Finset (Fin n) → ℝ := fun A => √(EI p fun I => (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2) with hL
  have hL2 : ∀ A, L A ^ 2 = EI p fun I => (Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ^ 2 := fun A => sq_sqrt (hn A)
  have e : EI p (fun I => starSq fun A => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) = starSq L := by
    simp only [starSq]; rw [EI_sum]
    exact sum_congr rfl fun A _ => by rw [EI_mul_left, hL2]
  rw [e]
  refine (star_sum (c := fun i => cc i * (B4 v / p)) (fun A hA => ?_) fun i => ?_).trans ?_
  · rw [hL]; simp only [Hc_even _ hA, mul_zero, sub_zero, zero_pow two_ne_zero, EI_const, sqrt_zero]
  · simp only [hL2]; exact s.level_dev (by omega)
  · simp only [← mul_assoc]; rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sum_cc n) hb

/-- The mean squared error of the predictors against their own directions. -/
theorem masks_error {x : ℝ} (hx : 0 ≤ x) (h : Smoothed x) :
    √(EI p fun I => starSq fun A => coeff (g I) A - Hc (dirn v I) A) ≤ (2 * x + 13) * √(B4 v / p) + 6 * √2 * √(CC p g v) := by
  have hp := s.hp
  have hb := s.b_nonneg
  have hC := CC_nonneg (v := v) hp.le s.p_le_one s.hg
  have h1 : ∀ I, |star fun A => coeff (g I) A - Hc (dirn v I) A| ≤ |x * √(B4 (dirn v I)) + 6 * √(AI g v I)| + |if msq v I = 0 then (1 : ℝ) else 0| := fun I => by
    have hz : 0 ≤ x * √(B4 (dirn v I)) + 6 * √(AI g v I) := by positivity
    rw [abs_of_nonneg (show 0 ≤ star _ from sqrt_nonneg _), abs_of_nonneg hz]
    split_ifs with h0
    · rw [dirn_zero h0, abs_one]; simp only [Hc_zero, sub_zero]
      have : star (coeff (g I)) ≤ 1 := by
        rw [star, sqrt_le_one]; exact (starSq_le_sum _).trans (energy_le_one (s.hg I))
      rw [dirn_zero h0] at hz; linarith
    · have h2 := h n (g I) (dirn v I) (s.hg I) (dirn_unit ((msq_nonneg v I).lt_of_ne (Ne.symm h0)))
      have h3 := star_le_smooth (g I) (H (dirn v I))
      simp only [coeff_H] at h3
      rw [abs_zero, add_zero]; exact h3.trans h2
  have h2 := EI_mink hp.le s.p_le_one h1
  have e1 : ∀ I, (star fun A => coeff (g I) A - Hc (dirn v I) A) ^ 2 = starSq fun A => coeff (g I) A - Hc (dirn v I) A := fun I =>
    sq_sqrt (sum_nonneg fun A _ => by positivity)
  simp only [e1] at h2
  refine h2.trans ?_
  have h3 := EI_mink hp.le s.p_le_one (X := fun I => x * √(B4 (dirn v I)) + 6 * √(AI g v I)) (Y := fun I => x * √(B4 (dirn v I))) (Z := fun I => 6 * √(AI g v I)) fun I => abs_add_le _ _
  have h4 : √(EI p fun I => (x * √(B4 (dirn v I))) ^ 2) ≤ 2 * x * √(B4 v / p) := by
    simp only [mul_pow, sq_sqrt (B4_nn _)]
    rw [EI_mul_left, sqrt_mul (sq_nonneg x), sqrt_sq hx]
    have h5 := sqrt_le_sqrt (EI_B hp s.p_le_one s.unit)
    rw [sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two] at h5
    have := mul_le_mul_of_nonneg_left h5 hx; linarith
  have h5 : √(EI p fun I => (6 * √(AI g v I)) ^ 2) ≤ 6 * √2 * √(CC p g v) + 12 * √(B4 v / p) := by
    have h6 : ∀ I, (6 * √(AI g v I)) ^ 2 = 6 ^ 2 * AI g v I := fun I => by rw [mul_pow, sq_sqrt (show 0 ≤ AI g v I from cost_nonneg (s.hg I) _)]
    simp only [h6]
    rw [EI_mul_left, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    have h7 := sqrt_le_sqrt (EI_A hp s.p_le_one s.unit s.hg)
    have h8 : √(2 * CC p g v + 4 * (B4 v / p)) ≤ √(2 * CC p g v) + √(4 * (B4 v / p)) := by
      rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      have : 0 ≤ 2 * √(2 * CC p g v) * √(4 * (B4 v / p)) := by positivity
      linarith
    rw [sqrt_mul zero_le_two, sqrt_mul zero_le_four, show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]] at h8
    linarith
  have h6 : √(EI p fun I => (if msq v I = 0 then (1 : ℝ) else 0) ^ 2) ≤ √(B4 v / p) := by
    refine sqrt_le_sqrt ((EI_mono hp.le s.p_le_one fun I => ?_).trans (EI_dev hp s.p_le_one s.unit))
    split_ifs with h0
    · rw [uu_eq_zero p h0]; norm_num
    · rw [zero_pow two_ne_zero]; positivity
  linarith

/-- Lemma 5.6, the degrees from three on. -/
theorem residual {x : ℝ} (hx : 0 ≤ x) (h : Smoothed x) (h1 : AbsMean 1) (h2 : SparseMean) :
    star (fun A => qc p g A - lam * Hc v A) ≤ (2 * x + 20) * √(B4 v / p) + 10 * √(CC p g v) := by
  have hp := s.hp
  have hd := sqrt_pos.2 hp
  have hb := sqrt_nonneg (B4 v / p)
  have hC := sqrt_nonneg (CC p g v)
  have hX := star_contraction hp s.p_le_one (fun I A => coeff (g I) A - Hc (dirn v I) A) fun I A hA => by
    rw [coeff_dep (s.dep I) hA, Hc_dirn hA, sub_zero]
  have hY := star_contraction hp s.p_le_one (fun I A => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) fun I A hA => by
    rw [Hc_dirn hA, mul_zero, sub_zero]
  have hY2 : √(EI p fun I => starSq fun A => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) ≤ 5 * √(B4 v / p) := by
    refine (sqrt_le_sqrt s.masks_dev).trans (le_of_eq ?_)
    rw [sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e : ∀ A, qc p g A - lam * Hc v A = (EI p (fun I => coeff (g I) A - Hc (dirn v I) A) / √p ^ A.card
      + EI p (fun I => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) / √p ^ A.card) + (1 - lam) * Hc v A := fun A => by
    have h3 : EI p (fun I => uu p v I ^ A.card * Hc (dirn v I) A) = √p ^ A.card * Hc v A := by
      have h4 : ∀ I, uu p v I ^ A.card * Hc (dirn v I) A = Hc v A / √p ^ A.card * if A ⊆ I then 1 else 0 := fun I => by
        rw [s.u_Hc]; split_ifs <;> simp
      rw [EI_congr h4, EI_mul_left, EI_ind]
      have h5 : p ^ A.card = √p ^ A.card * √p ^ A.card := by rw [← mul_pow, mul_self_sqrt hp.le]
      rw [h5]; field_simp
    rw [← add_div, EI_sub, EI_sub, h3, qc]; field_simp; ring
  have hl := s.lam_le_one h2
  have t1 := star_triangle (fun A => EI p (fun I => coeff (g I) A - Hc (dirn v I) A) / √p ^ A.card
      + EI p (fun I => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) / √p ^ A.card) fun A => (1 - lam) * Hc v A
  have t2 := star_triangle (fun A => EI p (fun I => coeff (g I) A - Hc (dirn v I) A) / √p ^ A.card)
      fun A => EI p (fun I => Hc (dirn v I) A - uu p v I ^ A.card * Hc (dirn v I) A) / √p ^ A.card
  rw [star_smul (by linarith)] at t1
  have t3 : (1 - lam) * star (Hc v) ≤ (4 * √(B4 v / p) + 3 * √(CC p g v)) * 0.4 :=
    mul_le_mul (s.lam_ge h1) (H_star s.unit.le) (sqrt_nonneg _) (by positivity)
  have t4 := s.masks_error hx h
  have h6 : √2 ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h7 : 6 * √2 * √(CC p g v) ≤ 6 * 1.4143 * √(CC p g v) := by gcongr
  simp only [e]
  linarith

/-- Lemma 5.6, the degree two. -/
theorem residual_two (h : LevelTwo (17 / 5) (22 / 5)) : two (qc p g) ≤ 7.1 * √(B4 v / p) + 5.3 * √(CC p g v) := by
  have hp := s.hp
  have hb := s.b_nonneg
  have hC := CC_nonneg (v := v) hp.le s.p_le_one s.hg
  have h1 : two (qc p g) ≤ √(EI p fun I => two (coeff (g I)) ^ 2) := by
    refine sqrt_le_sqrt ?_
    have e : ∀ I, two (coeff (g I)) ^ 2 = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff (g I) A ^ 2 := fun I =>
      sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [e]; rw [EI_sum]
    exact sum_le_sum fun A _ => qc_sq_le hp s.p_le_one s.dep A
  have h2 : ∀ I, |two (coeff (g I))| ≤ |if 1 / 2 ≤ uu p v I ^ 2 then 17 / 5 * √(B4 (dirn v I)) else 1| + |if 1 / 2 ≤ uu p v I ^ 2 then 22 / 5 * √(AI g v I) else 0| := fun I => by
    rw [abs_of_nonneg (show 0 ≤ two _ from sqrt_nonneg _)]
    split_ifs with h0
    · have h3 : 0 < msq v I := by
        rw [uu_sq hp] at h0
        by_contra hc
        rw [(msq_nonneg v I).antisymm' (not_lt.1 hc), zero_div] at h0; norm_num at h0
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact h n (g I) (dirn v I) (s.hg I) (dirn_unit h3)
    · rw [abs_one, abs_zero, add_zero, two, sqrt_le_one]
      exact (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _).trans (energy_le_one (s.hg I))
  refine h1.trans ((EI_mink hp.le s.p_le_one h2).trans (add_le_add ?_ ?_))
  · have h3 : ∀ I, (if 1 / 2 ≤ uu p v I ^ 2 then 17 / 5 * √(B4 (dirn v I)) else 1) ^ 2 ≤ (17 / 5) ^ 2 * B4 (dirn v I) + 4 * (uu p v I ^ 2 - 1) ^ 2 := fun I => by
      have hB := B4_nn (dirn v I)
      split_ifs with h0
      · rw [mul_pow, sq_sqrt hB]; linarith [sq_nonneg (uu p v I ^ 2 - 1)]
      · push Not at h0; nlinarith
    have h4 := EI_le_of_pt hp.le s.p_le_one (by norm_num) zero_le_four h3 (EI_B hp s.p_le_one s.unit) (EI_dev hp s.p_le_one s.unit)
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hb]; linarith
  · have h3 : ∀ I, (if 1 / 2 ≤ uu p v I ^ 2 then 22 / 5 * √(AI g v I) else 0) ^ 2 ≤ (22 / 5) ^ 2 * 1.4143 * (uu p v I * AI g v I) := fun I => by
      have hA : 0 ≤ AI g v I := cost_nonneg (s.hg I) _
      have hu := uu_nonneg p v I
      split_ifs with h0
      · rw [mul_pow, sq_sqrt hA]
        have h5 : 1 ≤ 1.4143 * uu p v I := by
          by_contra hc; push Not at hc
          nlinarith
        have := mul_le_mul_of_nonneg_right h5 hA; linarith
      · rw [zero_pow two_ne_zero]; positivity
    have h4 := EI_mono hp.le s.p_le_one h3
    rw [EI_mul_left] at h4
    change _ ≤ _ * CC p g v at h4
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hC]; linarith

end Setup

end
end Halfspace.Erasure

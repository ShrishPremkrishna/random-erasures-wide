import Erasure.Tuples

/-! # Numerical consequences for `H v` (Lemma 3.2) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ}

theorem K_gt : 0.6366 < 2 / π := by rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d4]

theorem K_lt : 2 / π < 0.63664 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d4]

theorem G_one : G 1 = 1 := by rw [G, arcsin_one]; field_simp

/-- A sum with only odd terms. -/
theorem sum_odd {F : ℕ → ℝ} (hF : ∀ j, Even j → F j = 0) (M : ℕ) :
    ∑ j ∈ range (2 * (M + 1)), F j = ∑ i ∈ range (M + 1), F (2 * i + 1) := by
  have h : ∀ M, ∑ j ∈ range (2 * M), F j = ∑ i ∈ range M, F (2 * i + 1) := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hF (2 * M) (even_two_mul M), sum_range_succ]; ring
  exact h _

theorem aj_even {j : ℕ} (h : Even j) : aj j = 0 := by simp [aj, gam_even h]

theorem sum_aj (M : ℕ) (t : ℝ) : ∑ j ∈ range (2 * (M + 1)), aj j * t ^ j = ser M t := by
  rw [sum_odd (fun j hj => by rw [aj_even hj, zero_mul]), ser]

/-- A geometric majorant. -/
theorem sum_geo {u : ℕ → ℝ} {r : ℝ} (hu : ∀ i, 0 ≤ u i) (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ i, u (i + 1) ≤ r * u i) (m : ℕ) :
    ∑ i ∈ range m, u i ≤ u 0 / (1 - r) := by
  have h1 : ∀ m, ∑ i ∈ range m, u i + r ^ m * u 0 / (1 - r) ≤ u 0 / (1 - r) ∧ u m ≤ r ^ m * u 0 := fun m => by
    have hp : 0 < 1 - r := by linarith
    induction m with
    | zero => simp
    | succ m ih =>
      constructor
      · rw [sum_range_succ]
        have : r ^ m * u 0 / (1 - r) = r ^ m * u 0 + r ^ (m + 1) * u 0 / (1 - r) := by field_simp; ring
        linarith [ih.1, ih.2]
      · calc _ ≤ r * u m := h m
          _ ≤ r * (r ^ m * u 0) := by gcongr; exact ih.2
          _ = _ := by ring
  have h2 : 0 ≤ r ^ m * u 0 / (1 - r) := div_nonneg (mul_nonneg (by positivity) (hu 0)) (by linarith)
  linarith [(h1 m).1]

/-- Only the levels up to `n` occur. -/
theorem Hlev_big (v : Fin n → ℝ) {j : ℕ} (h : n < j) : Hlev v j = 0 := by
  rw [Hlev, lev, powersetCard_eq_empty.2 (by simpa using h), sum_empty]

theorem Hlev_even (v : Fin n → ℝ) {j : ℕ} (h : Even j) : Hlev v j = 0 :=
  sum_eq_zero fun A hA => by rw [Hc_even v (by rwa [mem_lev.1 hA]), sq, mul_zero]

theorem sum_Hc (v : Fin n → ℝ) (F : ℕ → ℝ) : ∑ A : Finset (Fin n), F A.card * Hc v A ^ 2 = ∑ j ∈ range (2 * (n + 1)), F j * Hlev v j := by
  rw [sum_levels]
  have : ∑ j ∈ range (n + 1), F j * Hlev v j = ∑ j ∈ range (2 * (n + 1)), F j * Hlev v j :=
    sum_subset (range_subset_range.2 (by omega)) fun j _ hj => by rw [Hlev_big v (by simpa using hj), mul_zero]
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [Hlev, mul_sum]; exact sum_congr rfl fun A hA => by rw [mem_lev.1 hA]

/-- Lemma 3.2: the function `H v` has norm at most one. -/
theorem H_norm {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) : ∑ A, Hc v A ^ 2 ≤ 1 := by
  have h := sum_Hc v fun _ => 1
  simp only [one_mul] at h
  rw [h]
  calc _ ≤ ∑ j ∈ range (2 * (n + 1)), aj j * 1 ^ j := sum_le_sum fun j _ => by rw [one_pow, mul_one]; exact Hlev_le_aj hv j
    _ = ser n 1 := sum_aj n 1
    _ ≤ G 1 := ser_le n zero_le_one le_rfl
    _ = 1 := G_one

/-- The star norm of a family on the odd levels. -/
theorem star_sum {L : Finset (Fin n) → ℝ} {c : ℕ → ℝ} (hL : ∀ A : Finset (Fin n), Even A.card → L A = 0)
    (hl : ∀ i, ∑ A ∈ lev n (2 * i + 3), L A ^ 2 ≤ c i) : starSq L ≤ ∑ i ∈ range n, ((3 / 4) ^ 4) ^ i * c i := by
  have e : starSq L = ∑ A : Finset (Fin n), if 3 ≤ A.card then (3 / 4 : ℝ) ^ (2 * (A.card - 3)) * L A ^ 2 else 0 := by rw [starSq, sum_filter]
  rw [e, sum_levels]
  set F : ℕ → ℝ := fun j => ∑ A ∈ lev n j, if 3 ≤ A.card then (3 / 4 : ℝ) ^ (2 * (A.card - 3)) * L A ^ 2 else 0 with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => sum_nonneg fun A _ => by split_ifs <;> positivity
  have hFe : ∀ j, Even j → F j = 0 := fun j hj => sum_eq_zero fun A hA => by rw [hL A (by rwa [mem_lev.1 hA])]; simp
  have hF1 : F 1 = 0 := sum_eq_zero fun A hA => by rw [mem_lev.1 hA]; simp
  have hFi : ∀ i, F (2 * i + 3) ≤ ((3 / 4) ^ 4) ^ i * c i := fun i => by
    have : F (2 * i + 3) = ((3 / 4) ^ 4) ^ i * ∑ A ∈ lev n (2 * i + 3), L A ^ 2 := by
      rw [hF, mul_sum]; refine sum_congr rfl fun A hA => ?_
      rw [mem_lev.1 hA, ite_eq_left (by omega), show 2 * (2 * i + 3 - 3) = 4 * i by omega, pow_mul]
    rw [this]; exact mul_le_mul_of_nonneg_left (hl i) (by positivity)
  calc ∑ j ∈ range (n + 1), F j ≤ ∑ j ∈ range (2 * (n + 1)), F j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => hF0 j
    _ = ∑ i ∈ range n, F (2 * i + 3) := by
        rw [sum_odd hFe, sum_range_succ', show 2 * 0 + 1 = 1 by rfl, hF1, add_zero]
        exact sum_congr rfl fun i _ => by rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]
    _ ≤ ∑ i ∈ range n, ((3 / 4) ^ 4) ^ i * c i := sum_le_sum fun i _ => hFi i

theorem star_le {L : Finset (Fin n) → ℝ} {c : ℕ → ℝ} {r Z : ℝ} (hc : ∀ i, 0 ≤ c i) (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ i, (3 / 4) ^ 4 * c (i + 1) ≤ r * c i) (h3 : c 0 / (1 - r) ≤ Z)
    (hL : ∀ A : Finset (Fin n), Even A.card → L A = 0) (hl : ∀ i, ∑ A ∈ lev n (2 * i + 3), L A ^ 2 ≤ c i) : starSq L ≤ Z :=
  (star_sum hL hl).trans <| calc
    _ ≤ ((3 / 4) ^ 4) ^ 0 * c 0 / (1 - r) := sum_geo (u := fun i => ((3 / 4) ^ 4) ^ i * c i) (fun i => mul_nonneg (by positivity) (hc i)) hr0 hr (fun i => by
        calc ((3 / 4 : ℝ) ^ 4) ^ (i + 1) * c (i + 1) = ((3 / 4) ^ 4) ^ i * ((3 / 4) ^ 4 * c (i + 1)) := by ring
          _ ≤ ((3 / 4) ^ 4) ^ i * (r * c i) := mul_le_mul_of_nonneg_left (h i) (by positivity)
          _ = _ := by ring) n
    _ ≤ Z := by rw [pow_zero, one_mul]; exact h3

theorem aj_three : aj 3 = 2 / π / 6 := by rw [show 3 = 1 + 2 by rfl, aj_step, aj_one]; norm_num

theorem aj_step_le (j : ℕ) : aj (j + 2) ≤ aj j := by
  rw [aj_step, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (aj_nonneg j)

/-- Lemma 3.2: the star norm of `H v` is less than `.4`. -/
theorem H_star {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) : star (Hc v) ≤ 0.4 := by
  rw [star, sqrt_le_left (by norm_num)]
  refine star_le (c := fun i => aj (2 * i + 3)) (r := (3 / 4) ^ 4) (fun i => aj_nonneg _) (by norm_num) (by norm_num) (fun i => ?_) ?_ (fun A hA => Hc_even v hA) fun i => Hlev_le_aj hv _
  · exact mul_le_mul_of_nonneg_left (aj_step_le _) (by norm_num)
  · simp only [mul_zero, zero_add]; rw [aj_three, div_le_iff₀ (by norm_num)]; linarith [K_lt]

theorem B4_pos {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : 1 ≤ n * B4 v := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => v i ^ 2)
  rw [hv, card_univ, Fintype.card_fin] at this
  rw [B4]; simpa only [← pow_mul, one_pow] using this

theorem B4_nonneg (v : Fin n → ℝ) : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity

/-- The scalar product `J(d)` of `H v` and `H (d v)`. -/
def J (v : Fin n → ℝ) (d : ℝ) : ℝ := ∑ A, d ^ A.card * Hc v A ^ 2

/-- Lemma 3.2, (3.2). -/
theorem le_J {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {d : ℝ} (h0 : 0 < d) (h1 : d ^ 2 ≤ 1 / 2000) : G d - d ^ 3 * B4 v ≤ J v d := by
  have hd1 : d < 1 := by nlinarith
  have hB := B4_nonneg v
  have hnB := B4_pos hv
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hv
    · exact h
  -- the collisions
  set u : ℕ → ℝ := fun i => aj (2 * i + 3) * (((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) - 1) / 2) * d ^ (2 * i + 3) with hu
  have hcol : ∑ i ∈ range n, u i ≤ 0.4 * d ^ 3 := by
    refine (sum_geo (r := 4 * d ^ 2) (fun i => ?_) (by positivity) (by linarith) (fun i => ?_) n).trans ?_
    · refine mul_nonneg (mul_nonneg (aj_nonneg _) ?_) (by positivity)
      push_cast; have : (0 : ℝ) ≤ i := by positivity
      nlinarith
    · have h2 : u (i + 1) = aj (2 * i + 3) * d ^ (2 * i + 3) * d ^ 2 * (((2 * i + 3 : ℕ) : ℝ) ^ 2 / 2) := by
        rw [hu]; simp only
        rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by ring, aj_step]; push_cast; field_simp; ring
      have h3 : 4 * d ^ 2 * u i = aj (2 * i + 3) * d ^ (2 * i + 3) * d ^ 2 * (2 * (((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) - 1))) := by
        rw [hu]; ring
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (aj_nonneg _) (by positivity)) (by positivity))
      push_cast; have : (0 : ℝ) ≤ i := by positivity
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      have : u 0 = 2 / π / 2 * d ^ 3 := by rw [hu]; simp only [mul_zero, zero_add]; rw [aj_three]; push_cast; ring
      rw [this]
      have hd3 : 0 < d ^ 3 := by positivity
      nlinarith [K_lt]
  -- the tail
  have htail : 2 / π * (d ^ (2 * n + 3) / (1 - d ^ 2)) ≤ 0.5 * d ^ 3 * B4 v := by
    have h2 : d ^ (2 * n) * (2 * n) ≤ 1 := by
      have h3 : (d ^ 2) ^ n ≤ (1 / 2000) ^ n := by gcongr
      have h4 : (2 * n : ℝ) ≤ 2000 ^ n := by
        have := one_add_mul_le_pow (a := (1999 : ℝ)) (by norm_num) n
        have hn' : (0 : ℝ) ≤ n := by positivity
        norm_num at this; nlinarith
      rw [pow_mul]
      calc _ ≤ (1 / 2000 : ℝ) ^ n * 2000 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have h5 : d ^ (2 * n) ≤ B4 v / 2 := by
      have h6 : d ^ (2 * n) * (2 * n) ≤ n * B4 v := h2.trans hnB
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith), pow_add]
    have hd3 : 0 < d ^ 3 := by positivity
    have hK := K_lt
    have h7 : 2 / π * (d ^ (2 * n) * d ^ 3) ≤ 0.63664 * (B4 v / 2 * d ^ 3) := by gcongr
    nlinarith [mul_nonneg hd3.le hB]
  have hJ : J v d = ∑ j ∈ range (2 * (n + 1)), d ^ j * Hlev v j := sum_Hc v fun j => d ^ j
  have hlow : ser n d - B4 v * ∑ i ∈ range n, u i ≤ J v d := by
    have e1 : ∑ i ∈ range n, u i = ∑ j ∈ range (2 * (n + 1)), aj j * ((j : ℝ) * (j - 1) / 2) * d ^ j := by
      rw [sum_odd (fun j hj => by rw [aj_even hj]; ring), sum_range_succ']; simp [hu]
      exact sum_congr rfl fun i _ => by rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]; ring
    rw [hJ, e1, ← sum_aj, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    calc _ = d ^ j * (aj j * (1 - (j : ℝ) * (j - 1) / 2 * B4 v)) := by ring
      _ ≤ _ := by gcongr; exact le_Hlev hv j
  have h8 := le_ser n h0.le hd1
  have h9 : B4 v * ∑ i ∈ range n, u i ≤ B4 v * (0.4 * d ^ 3) := by gcongr
  have h10 : 0 ≤ d ^ 3 * B4 v := by positivity
  linarith

end
end Halfspace.Erasure

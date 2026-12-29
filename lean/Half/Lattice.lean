import Half.Dist

/-! # Changing a sequence with one resonance: subsequences, and a bounded number of places -/

namespace Halfspace

open Real Filter Finset

variable {n : ℕ → ℕ}

/-- A subsequence. -/
def Lat.comp (L : Lat n) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Lat (fun m => n (φ m)) where
  k m := L.k (φ m)
  p := L.p
  B := L.B
  par m := L.par (φ m)
  top := L.top.comp hφ.tendsto_atTop
  four := hφ.tendsto_atTop.eventually L.four
  sep R := (L.sep R).imp fun _ h => hφ.tendsto_atTop.eventually h

theorem Lat.one_le_b4 (L : Lat n) : ∀ᶠ m in atTop, 1 ≤ L.b4 m := by
  filter_upwards [L.N_top.eventually_ge_atTop 1] with m hm
  rw [Lat.b4, one_le_div (by linarith)]
  refine sum_le_sum fun i _ => ?_
  have : L.k m i ^ 2 ≤ L.k m i ^ 4 := by
    rcases eq_or_ne (L.k m i) 0 with h | h
    · simp [h]
    · have := Int.one_le_abs h
      have h2 : 1 ≤ L.k m i ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ this
      nlinarith
  unfold Lat.kr; exact_mod_cast this

theorem Lat.b4_le (L : Lat n) : ∀ᶠ m in atTop, L.b4 m ≤ L.B := by
  filter_upwards [L.N_top.eventually_ge_atTop 1, L.four] with m hm h4
  rw [Lat.b4, div_le_iff₀ (by linarith)]; exact h4

/-- The largest entry is of lower order than `√N`. -/
theorem Lat.entry_small (L : Lat n) : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |L.kr m i| ≤ ε * √(L.N m) := by
  intro ε hε
  filter_upwards [L.N_top.eventually_ge_atTop 1, L.N_top.eventually_ge_atTop (L.B / ε ^ 4), L.four] with m h1 h2 h4 i
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have h3 : L.kr m i ^ 4 ≤ ∑ i, L.kr m i ^ 4 := single_le_sum (f := fun i => L.kr m i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  have h5 : √(L.N m) ^ 4 = L.N m ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by linarith)]
  rw [mul_pow, h5, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h2
  calc _ ≤ L.B * L.N m := h3.trans h4
    _ ≤ L.N m * ε ^ 4 * L.N m := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = _ := by ring

/-- A sum over the places where two vectors differ. -/
theorem sum_changed {n : ℕ} (k k' : Fin n → ℤ) (M : ℕ) (hc : #{i | k' i ≠ k i} ≤ M) (f : ℤ → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i, k' i ≠ k i → |f (k' i) - f (k i)| ≤ b) : |∑ i, f (k' i) - ∑ i, f (k i)| ≤ M * b := by
  rw [← sum_sub_distrib]
  have e : ∑ i, (f (k' i) - f (k i)) = ∑ i ∈ ({i | k' i ≠ k i} : Finset (Fin n)), (f (k' i) - f (k i)) := by
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    have : k' i = k i := by simpa using hi
    rw [this, sub_self]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun i hi => hb i (mem_filter.1 hi).2).trans ?_)
  rw [nsmul_eq_mul]; gcongr

theorem changed_N (L : Lat n) (k' : ∀ m, Fin (n m) → ℤ) (M : ℕ) (hc : ∀ m, #{i | k' m i ≠ L.k m i} ≤ M)
    (hb : ∀ m i, |k' m i| ≤ |L.k m i| + M) :
    ∀ ε > 0, ∀ᶠ m in atTop, |∑ i, (k' m i : ℝ) ^ 2 - L.N m| ≤ ε * L.N m := by
  intro ε hε
  have h0 : 0 < √(ε / (5 * (M + 1))) := sqrt_pos.2 (by positivity)
  filter_upwards [L.entry_small _ h0, L.N_top.eventually_ge_atTop (M ^ 2 / (ε / (5 * (M + 1))))] with m h1 h2
  set e := ε / (5 * (M + 1)) with he
  have e0 : 0 < e := by positivity
  have N0 := L.N_nonneg m
  have h3 : (M : ℝ) ≤ √e * √(L.N m) := by
    rw [← sqrt_mul e0.le]; refine le_sqrt_of_sq_le ?_
    rw [div_le_iff₀ e0] at h2; linarith
  have h6 : (√e * √(L.N m)) ^ 2 = e * L.N m := by rw [mul_pow, sq_sqrt e0.le, sq_sqrt N0]
  have := sum_changed (L.k m) (k' m) M (hc m) (fun z => (z : ℝ) ^ 2) (b := 5 * (e * L.N m)) (by positivity) fun i _ => by
    have h4 : |(k' m i : ℝ)| ≤ |(L.k m i : ℝ)| + M := by exact_mod_cast hb m i
    have h5 : |(L.k m i : ℝ)| ≤ √e * √(L.N m) := h1 i
    have h7 : (k' m i : ℝ) ^ 2 ≤ 4 * (e * L.N m) := by
      rw [← sq_abs, ← h6]
      calc _ ≤ (2 * (√e * √(L.N m))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = _ := by ring
    have h8 : (L.k m i : ℝ) ^ 2 ≤ e * L.N m := by rw [← sq_abs, ← h6]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k' m i : ℝ), sq_nonneg (L.k m i : ℝ)]
  refine this.trans ?_
  have h9 : (M : ℝ) * (5 * e) ≤ ε := by
    rw [he, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc _ = (M : ℝ) * (5 * e) * L.N m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h9 N0

/-- At most `M` entries may change; the new ones are at most `M` larger. (So entries may also be set to zero.) -/
theorem Lat.modify (L : Lat n) (k' : ∀ m, Fin (n m) → ℤ) (p' : Fin 2) (M : ℕ)
    (hc : ∀ m, #{i | k' m i ≠ L.k m i} ≤ M) (hb : ∀ m i, |k' m i| ≤ |L.k m i| + M)
    (hp : ∀ m, (∑ i, k' m i) % 2 = ((p' : ℕ) : ℤ)) :
    ∃ L' : Lat n, L'.k = k' ∧ L'.p = p' ∧ L'.B = 16 * L.B + 1 ∧ Tendsto (fun m => L'.N m / L.N m) atTop (nhds 1) := by
  have hN := changed_N L k' M hc hb
  have B0 : 1 ≤ L.B := by
    obtain ⟨m, h1, h2⟩ := (L.one_le_b4.and L.b4_le).exists
    exact h1.trans h2
  refine ⟨⟨k', p', 16 * L.B + 1, hp, ?_, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (L.N_top.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hN (1 / 2) (by norm_num)] with m hm
    linarith [(abs_le.1 hm).1]
  · filter_upwards [hN (1 / 4) (by norm_num), L.four, L.N_top.eventually_ge_atTop (16 * M ^ 5)] with m hm h4 h5
    have h1 := (abs_le.1 hm).1
    have h6 : ∀ i, (k' m i : ℝ) ^ 4 ≤ 8 * (L.k m i : ℝ) ^ 4 + if k' m i ≠ L.k m i then 8 * (M : ℝ) ^ 4 else 0 := fun i => by
      split_ifs with h
      · have h2 : |(k' m i : ℝ)| ≤ |(L.k m i : ℝ)| + M := by exact_mod_cast hb m i
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 4
        have e1 : |(k' m i : ℝ)| ^ 4 = (k' m i : ℝ) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        have e2 : |(L.k m i : ℝ)| ^ 4 = (L.k m i : ℝ) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [e1] at h3; rw [← e2]
        have h8 := add_pow_le (abs_nonneg (L.k m i : ℝ)) (Nat.cast_nonneg M : (0 : ℝ) ≤ M) 4
        norm_num at h8; linarith
      · rw [not_not.1 h]; nlinarith [sq_nonneg ((L.k m i : ℝ) ^ 2)]
    have h7 : ∑ i, (k' m i : ℝ) ^ 4 ≤ 8 * (L.B * L.N m) + M * (8 * (M : ℝ) ^ 4) := by
      refine (sum_le_sum fun i _ => h6 i).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num)) (mul_le_mul_of_nonneg_right (by exact_mod_cast hc m) (by positivity))
    have N0 := L.N_nonneg m
    have h9 : L.B * (3 / 4 * L.N m) ≤ L.B * ∑ i, (k' m i : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h10 : 0 ≤ L.B * L.N m := mul_nonneg (by linarith) N0
    have h11 : (M : ℝ) * (8 * (M : ℝ) ^ 4) = 8 * (M : ℝ) ^ 5 := by ring
    linarith
  · intro R
    obtain ⟨C, hC⟩ := L.sep (√(R ^ 2 + M * (π / 2) ^ 2))
    refine ⟨2 * C, ?_⟩
    filter_upwards [hC, hN 3 (by norm_num)] with m h1 h2 u hu hD
    have h3 : D (fun i => (L.k m i : ℝ)) u ≤ √(R ^ 2 + M * (π / 2) ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have h4 := pow_le_pow_left₀ (zero_le_D _ _) hD 2
      rw [D_sq_eq] at h4 ⊢
      have h5 := sum_changed (k' m) (L.k m) M (by simpa only [ne_comm] using hc m) (fun z => dpi (u * z) ^ 2)
        (b := (π / 2) ^ 2) (by positivity) fun i _ => by
          have a1 := pow_le_pow_left₀ (dpi_nonneg _) (dpi_le (u * L.k m i)) 2
          have a2 := pow_le_pow_left₀ (dpi_nonneg _) (dpi_le (u * k' m i)) 2
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dpi (u * L.k m i)), sq_nonneg (dpi (u * k' m i))]
      linarith [(abs_le.1 h5).2]
    have h6 := h1 u hu h3
    have h7 : √(∑ i, (k' m i : ℝ) ^ 2) ≤ 2 * √(L.N m) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt (by linarith [(abs_le.1 h2).2])
    have h8 : 0 ≤ min u (π - u) := le_min hu.1 (by linarith [hu.2])
    calc _ ≤ min u (π - u) * (2 * √(L.N m)) := mul_le_mul_of_nonneg_left h7 h8
      _ = 2 * (min u (π - u) * √(L.N m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hN (ε / 2) (by positivity), L.N_top.eventually_ge_atTop 1] with m h1 h2
    have N0 : 0 < L.N m := by linarith
    have e : (∑ i, (k' m i : ℝ) ^ 2) / L.N m - 1 = (∑ i, (k' m i : ℝ) ^ 2 - L.N m) / L.N m := by field_simp
    change dist ((∑ i, (k' m i : ℝ) ^ 2) / L.N m) 1 < ε
    rw [dist_eq, e, abs_div, abs_of_pos N0, div_lt_iff₀ N0]
    exact lt_of_le_of_lt h1 (by nlinarith)

end Halfspace

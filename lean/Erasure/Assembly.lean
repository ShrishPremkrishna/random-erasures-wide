import Erasure.Scalars

/-! # The conclusion from the interfaces (Section 2 and the proof of Theorem 1.1)

All numerical checks of the final step are in `final_numbers`. -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-! ## The exact identity -/

/-- Cauchy's inequality for the residual from level 3, `d ≤ s²`. -/
theorem residual_cauchy {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) (L M : Finset (Fin n) → ℝ) :
    ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), d ^ A.card * (L A * M A) ≤ d ^ 3 * (star L * star M) := by
  set t := univ.filter fun A : Finset (Fin n) => 3 ≤ A.card
  have h2 : ∑ A ∈ t, d ^ A.card * (L A * M A) ≤ d ^ 3 * ∑ A ∈ t, (3 / 4 : ℝ) ^ (2 * (A.card - 3)) * (|L A| * |M A|) := by
    rw [mul_sum]; refine sum_le_sum fun A hA => ?_
    have hA := (mem_filter.1 hA).2
    have h3 : d ^ A.card = d ^ 3 * d ^ (A.card - 3) := by rw [← pow_add]; congr 1; omega
    have h4 : d ^ (A.card - 3) ≤ (3 / 4 : ℝ) ^ (2 * (A.card - 3)) := by rw [pow_mul]; gcongr; linarith
    have h5 : L A * M A ≤ |L A| * |M A| := by rw [← abs_mul]; exact le_abs_self _
    calc _ ≤ d ^ A.card * (|L A| * |M A|) := by gcongr
      _ = d ^ 3 * (d ^ (A.card - 3) * (|L A| * |M A|)) := by rw [h3]; ring
      _ ≤ _ := by gcongr
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hP : 0 ≤ starSq L := sum_nonneg fun A _ => by positivity
  rw [star, star, ← sqrt_mul hP]
  refine le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun A _ => by positivity) (fun A _ => by positivity) fun A _ => ?_)
  rw [mul_pow, mul_pow, sq_abs, sq_abs]; exact le_of_eq (by ring)

theorem two_cauchy (L M : Finset (Fin n) → ℝ) : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), L A * M A ≤ two L * two M := by
  rw [two, two, ← sqrt_mul (sum_nonneg fun A _ => sq_nonneg _)]
  exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Split a sum over the sets by levels 0, 1, 2 and the rest. -/
theorem sum_split (F : Finset (Fin n) → ℝ) (h0 : F ∅ = 0) (h1 : ∀ i, F {i} = 0) :
    ∑ A, F A = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), F A + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), F A := by
  rw [sum_sets, h0, sum_eq_zero fun i _ => h1 i, zero_add, zero_add, ← sum_filter_add_sum_filter_not _ (fun A : Finset (Fin n) => A.card = 2), filter_filter, filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl <;> omega

namespace Setup
variable {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {lam : ℝ} (s : Setup p f g v lam)
include s

/-- The correlation bounded by the three main terms and the residuals. -/
theorem identity (h0 : coeff f ∅ = 0) :
    EI p (fun I => Ex fun x => f x * g I x) ≤ lam * (Ex fun x => f x * H (fun i => √p * v i) x) + EI p (fun I => Ex fun x => g I x * H (restr v I) x)
      - lam * J v √p + p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A
      + √p ^ 3 * (star (fun A => coeff f A - Hc v A) * star fun A => qc p g A - lam * Hc v A) := by
  have hp := s.hp
  have hd := sqrt_pos.2 hp
  have e1 : (Ex fun x => f x * H (fun i => √p * v i) x) = ∑ A, √p ^ A.card * (coeff f A * Hc v A) := by
    rw [parseval]; exact sum_congr rfl fun A _ => by rw [coeff_H, Hc_mul]; ring
  have e2 : EI p (fun I => Ex fun x => g I x * H (restr v I) x) = ∑ A, √p ^ A.card * (Hc v A * qc p g A) := by
    simp only [parseval, coeff_H]; rw [EI_sum]
    refine sum_congr rfl fun A _ => ?_
    have h1 : ∀ I, coeff (g I) A * Hc (restr v I) A = Hc v A * coeff (g I) A := fun I => by
      rw [Hc_restr]; split_ifs with h
      · ring
      · rw [coeff_dep (s.dep I) h]; ring
    rw [EI_congr h1, EI_mul_left, ← qc_mul hp]; ring
  set R : Finset (Fin n) → ℝ := fun A => √p ^ A.card * ((coeff f A - Hc v A) * (qc p g A - lam * Hc v A)) with hR
  have e3 : EI p (fun I => Ex fun x => f x * g I x) = lam * (Ex fun x => f x * H (fun i => √p * v i) x) + EI p (fun I => Ex fun x => g I x * H (restr v I) x)
      - lam * J v √p + ∑ A, R A := by
    rw [corr_eq hp, e1, e2, J, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun A _ => by rw [hR]; ring
  have e4 := sum_split R (by simp [hR, h0, Hc, gam]) fun i => by
    rw [hR]; simp only; rw [s.lin, Hc_single, sub_self, mul_zero, mul_zero]
  have e5 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), R A = p * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 2), coeff f A * qc p g A := by
    rw [mul_sum]; refine sum_congr rfl fun A hA => ?_
    have hA := (mem_filter.1 hA).2
    rw [hR]; simp only; rw [Hc_even v (by rw [hA]; exact even_two), hA, sq_sqrt hp.le]; ring
  have e6 := residual_cauchy hd.le (by rw [sqrt_le_left (by norm_num)]; linarith [s.hp1]) (fun A => coeff f A - Hc v A) fun A => qc p g A - lam * Hc v A
  rw [e3, e4, e5]; linarith

end Setup

/-! ## The numerical step -/

/-- The five numbers of the final table: `α, β, γ` stand for `√b, √A, √C`, and `δ` is `√p` for functions of mean zero and `0` for odd functions. -/
theorem final_numbers {p d δ α β γ : ℝ} (hd : 0 < d) (hp : p = d ^ 2) (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : p ≤ 1 / 40000 ∧ δ = d ∨ p ≤ 1 / 5000 ∧ δ = 0) :
    -(0.019 * α ^ 2) - (0.6366 - p) * β ^ 2 - 0.7978 * γ ^ 2 + 0.798 * p * α ^ 2 + p * (16 * p * α ^ 2 + 3 * β ^ 2 + 42 * α ^ 2 + 12 * γ ^ 2)
      + p * ((25 * (d * α) + 6 * β) * (70 * α + 10 * γ)) + δ * ((3.4 * (d * α) + 4.4 * β) * (7.1 * α + 5.3 * γ)) < 0 := by
  have hαβ : 0 ≤ α * β := by positivity
  have hαγ : 0 ≤ α * γ := by positivity
  have hβγ : 0 ≤ β * γ := by positivity
  have ha2 : 0 < α ^ 2 := by positivity
  have hp0 : 0 < p := by rw [hp]; positivity
  have q1 := sq_nonneg (β - γ)
  -- the five coefficients
  suffices H : ∃ rb rA rC tA tC : ℝ, 0 ≤ tA ∧ 0 ≤ tC ∧ 0 < rA ∧ 0 < rC ∧ tA ^ 2 / (4 * rA) + tC ^ 2 / (4 * rC) < rb ∧
      p * (0.798 + 16 * p + 42 + 1750 * d) + 24.14 * (δ * d) ≤ 0.019 - rb ∧
      p * (1 + 3 + 30) + 11.66 * δ ≤ 0.6366 - rA ∧ p * (12 + 30) + 11.66 * δ ≤ 0.7978 - rC ∧
      420 * p + 31.24 * δ ≤ tA ∧ 250 * (d * p) + 18.02 * (δ * d) ≤ tC by
    obtain ⟨rb, rA, rC, tA, tC, h1, h2, h3, h4, h5, c1, c2, c3, c4, c5⟩ := H
    have hδ : 0 ≤ δ := by rcases h with h | h <;> rw [h.2]; exact hd.le
    have m1 := mul_le_mul_of_nonneg_right c1 ha2.le
    have m2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg β)
    have m3 := mul_le_mul_of_nonneg_right c3 (sq_nonneg γ)
    have m4 := mul_le_mul_of_nonneg_right c4 hαβ
    have m5 := mul_le_mul_of_nonneg_right c5 hαγ
    have m6 : 60 * p * (β * γ) ≤ 30 * p * (β ^ 2 + γ ^ 2) := by nlinarith
    have m7 : 23.32 * δ * (β * γ) ≤ 11.66 * δ * (β ^ 2 + γ ^ 2) := by nlinarith
    have m8 : tA * (α * β) ≤ rA * β ^ 2 + tA ^ 2 / (4 * rA) * α ^ 2 := by
      have e : rA * β ^ 2 + tA ^ 2 / (4 * rA) * α ^ 2 - tA * (α * β) = (2 * rA * β - tA * α) ^ 2 / (4 * rA) := by field_simp; ring
      have : 0 ≤ (2 * rA * β - tA * α) ^ 2 / (4 * rA) := by positivity
      linarith
    have m9 : tC * (α * γ) ≤ rC * γ ^ 2 + tC ^ 2 / (4 * rC) * α ^ 2 := by
      have e : rC * γ ^ 2 + tC ^ 2 / (4 * rC) * α ^ 2 - tC * (α * γ) = (2 * rC * γ - tC * α) ^ 2 / (4 * rC) := by field_simp; ring
      have : 0 ≤ (2 * rC * γ - tC * α) ^ 2 / (4 * rC) := by positivity
      linarith
    have m10 := mul_lt_mul_of_pos_right h5 ha2
    linarith
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hd1 : d ≤ 0.005 := by
      by_contra hc; push Not at hc; rw [hp] at h; nlinarith
    have hdp : d * p ≤ 0.005 * (1 / 40000) := by gcongr
    have hdd : d * d ≤ 1 / 40000 := by rw [← sq, ← hp]; exact h
    have hpp : p * p ≤ 1 / 40000 * (1 / 40000) := by gcongr
    refine ⟨0.017, 0.57, 0.73, 0.167, 0.0005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h'] <;> linarith
  · have hd1 : d ≤ 0.01415 := by
      by_contra hc; push Not at hc; rw [hp] at h; nlinarith
    have hdp : d * p ≤ 0.01415 * (1 / 5000) := by gcongr
    have hpp : p * p ≤ 1 / 5000 * (1 / 5000) := by gcongr
    refine ⟨0.005, 0.62, 0.78, 0.108, 0.0009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h'] <;> linarith

/-- The inputs of the assembly, with the constants of Section 4. -/
structure Inputs : Prop extends Interfaces 1 15 3 25 where
  levelTwo : LevelTwo (17 / 5) (22 / 5)

/-- The two cases: mean zero with `p ≤ 1/40000`, or no coefficients on the levels 0 and 2 with `p ≤ 1/5000`. -/
def Case (p : ℝ) (f : Cube n → ℝ) : Prop :=
  p ≤ 1 / 40000 ∨ p ≤ 1 / 5000 ∧ ∀ A : Finset (Fin n), A.card = 2 → coeff f A = 0

/-- The proof of Theorem 1.1, for arbitrary predictions. -/
theorem Setup.contra {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {lam : ℝ} (s : Setup p f g v lam) (h : Inputs)
    (h0 : coeff f ∅ = 0) (hc : Case p f) : EI p (fun I => Ex fun x => f x * g I x) < G √p := by
  have hp := s.hp
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hb := s.b_pos
  have hC := CC_nonneg (v := v) hp.le s.p_le_one s.hg
  have hA := cost_nonneg s.hf v
  have hB := B4_nn v
  have hl0 := s.lam_nonneg
  have hl1 := s.lam_le_one h.sparseMean
  have hk := k0_pos
  have t1 := s.identity h0
  have t2 := h.scalarProduct n f v √p s.hf s.unit hd (by rw [sqrt_le_left (by norm_num)]; linarith [s.hp1])
  have t3 := s.scalar_masks (by norm_num) (by norm_num) h.scalarProduct
  have t4 := le_J s.unit hd (by rw [hd2]; exact s.hp1)
  have t5 := (abs_le.1 (h.absMean n v s.unit)).2
  have t6 := h.sparseMean n v p hp s.hp1 s.unit s.small
  have t7 := s.residual (by norm_num) h.smoothed h.absMean h.sparseMean
  have t8 : star (fun A => coeff f A - Hc v A) ≤ 25 * √(B4 v) + 6 * √(cost f v) := by
    have := star_le_smooth f (H v)
    simp only [coeff_H] at this
    exact this.trans (h.smoothed n f v s.hf s.unit)
  set d := √p with hdd
  set b := B4 v / p with hbd
  set C := CC p g v
  set A := cost f v
  have hBb : B4 v = d ^ 2 * b := by rw [hd2, hbd]; field_simp
  have hsB : √(B4 v) = d * √b := by rw [hBb, sqrt_mul (sq_nonneg d), sqrt_sq hd.le]
  have hbs := sq_sqrt hb.le
  have hCs := sq_sqrt hC
  have hAs := sq_sqrt hA
  have hα := sqrt_pos.2 hb
  have hβ := sqrt_nonneg A
  have hγ := sqrt_nonneg C
  rw [hsB] at t8
  set α := √b
  set β := √A
  set γ := √C
  -- the residual at level two
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ, (p ≤ 1 / 40000 ∧ δ = d ∨ p ≤ 1 / 5000 ∧ δ = 0) ∧
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2), coeff f S * qc p g S ≤ δ / d * ((3.4 * (d * α) + 4.4 * β) * (7.1 * α + 5.3 * γ)) := by
    rcases hc with hc | ⟨hc, hz⟩
    · refine ⟨d, Or.inl ⟨hc, rfl⟩, ?_⟩
      have u1 := h.levelTwo n f v s.hf s.unit
      rw [hsB] at u1
      have u2 := s.residual_two h.levelTwo
      rw [div_self hd.ne', one_mul]
      refine (two_cauchy _ _).trans (mul_le_mul (u1.trans (le_of_eq (by ring))) u2 (sqrt_nonneg _) (by positivity))
    · refine ⟨0, Or.inr ⟨hc, rfl⟩, le_of_eq ?_⟩
      rw [sum_eq_zero fun S hS => by rw [hz S (mem_filter.1 hS).2, zero_mul]]; simp
  have hfin := final_numbers hd hd2.symm hα hβ hγ hδ
  -- the residual from level three
  have r3 : star (fun S => coeff f S - Hc v S) * star (fun S => qc p g S - lam * Hc v S) ≤ (25 * (d * α) + 6 * β) * (70 * α + 10 * γ) :=
    mul_le_mul t8 (t7.trans (le_of_eq (by ring))) (sqrt_nonneg _) (by positivity)
  -- the scalar product on the full cube
  have r1 : lam * (Ex fun x => f x * H (fun i => d * v i) x) - lam * J v d ≤ k0 * d * (d ^ 2 * b) - (2 / π - p) * (d * A) + d ^ 3 * (16 * (d ^ 2 * b) + 3 * A) := by
    have w1 : lam * ((Ex fun x => f x * H (fun i => d * v i) x) - J v d) ≤
        lam * (k0 * d * (d ^ 2 * b) - k0 * d * A + d ^ 3 * (16 * (d ^ 2 * b) + 3 * A)) := by
      refine mul_le_mul_of_nonneg_left ?_ hl0
      have w2 : k0 * d * ((Ex fun x => |Halfspace.lin v x|) - k0) ≤ k0 * d * (d ^ 2 * b) := by gcongr; rw [← hBb]; linarith
      rw [hBb] at t2 t4; linarith
    have w3 : lam * (k0 * d * (d ^ 2 * b)) ≤ 1 * (k0 * d * (d ^ 2 * b)) := by gcongr
    have w4 : lam * (d ^ 3 * (16 * (d ^ 2 * b) + 3 * A)) ≤ 1 * (d ^ 3 * (16 * (d ^ 2 * b) + 3 * A)) := by gcongr
    have w5 : (2 / π - p) * (d * A) ≤ k0 * lam * (d * A) := by gcongr; exact s.low
    linarith
  -- the scalar product on the masks
  have r2 : EI p (fun I => Ex fun x => g I x * H (restr v I) x) ≤ G d - d * (0.019 * b) - k0 * (d * C) + d ^ 3 * (42 * b + 12 * C) := by
    have hd1 : d ≤ 0.0142 := by
      rw [hdd, sqrt_le_left (by norm_num)]
      rcases hc with hc | hc
      · linarith
      · linarith [hc.1]
    have w1 : k0 * s.EV - 2 / π * d ≤ -(d * (0.019 * b)) := by
      have e : k0 * s.EV - 2 / π * d = -(d * (k0 * (k0 - s.EV / d))) := by
        rw [← k0_sq]; field_simp; ring
      rw [e, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ hd.le
      refine le_trans (le_of_eq ?_) t6.le; norm_num
    have w2 : d ^ 3 * ((1 + 23 / 10 * 15 + 2 * 3 + 34 * d) * b + 4 * 3 * C) ≤ d ^ 3 * (42 * b + 12 * C) := by
      gcongr <;> linarith
    linarith
  have r4 := mul_le_mul_of_nonneg_left hδ2 hp.le
  have r5 := mul_le_mul_of_nonneg_left r3 (by positivity : 0 ≤ d ^ 3)
  have r6 := mul_neg_of_pos_of_neg hd hfin
  set P := (25 * (d * α) + 6 * β) * (70 * α + 10 * γ)
  set Q := (3.4 * (d * α) + 4.4 * β) * (7.1 * α + 5.3 * γ)
  have e1 : p * (δ / d * Q) = d * (δ * Q) := by rw [← hd2]; field_simp
  rw [e1] at r4
  rw [hbs, hAs, hCs, ← hd2] at r6
  rw [← hd2] at r1
  have c1 : k0 * d * (d ^ 2 * b) ≤ 0.798 * (d * (d ^ 2 * b)) := by
    have := mul_le_mul_of_nonneg_right k0_lt.le (by positivity : 0 ≤ d * (d ^ 2 * b)); linarith
  have c2 : 0.6366 * (d * A) ≤ 2 / π * (d * A) := mul_le_mul_of_nonneg_right K_gt.le (by positivity)
  have c3 : 0.7978 * (d * C) ≤ k0 * (d * C) := mul_le_mul_of_nonneg_right k0_gt.le (by positivity)
  linarith

end
end Halfspace.Erasure

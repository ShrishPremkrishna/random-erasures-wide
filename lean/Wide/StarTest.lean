import Wide.StarMult
import Common.Err

/-! # The weights `τ = 2/25` on the levels from 3: tests, duality, sums (copies of Common/Coef and Sums, there with 1/10) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The square of the error at one frequency, in the star norm. -/
def ErA (p : ℝ) (v : Fin n → ℝ) (T t : ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (2 / 25 : ℝ) ^ (S.card - 3) * (km (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)) ^ 2

/-- The test polynomials: supported on the levels from 3, dual to the star norm. -/
structure TestA (c : Finset (Fin n) → ℝ) : Prop where
  low : ∀ S, S.card < 3 → c S = 0
  le : ∑ S, (25 / 2 : ℝ) ^ (S.card - 3) * c S ^ 2 ≤ 1

theorem TestA.sq {c : Finset (Fin n) → ℝ} (h : TestA c) : ∑ S, c S ^ 2 ≤ 1 :=
  (sum_le_sum fun S _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))).trans h.le

theorem TestA.cauchy {c : Finset (Fin n) → ℝ} (h : TestA c) (L : Finset (Fin n) → ℝ) :
    ∑ S, |c S| * |L S| ≤ √(∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  have h1 : ∑ S, |c S| * |L S| = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), |c S| * |L S| := by
    refine (sum_filter_of_ne fun S _ hS => ?_).symm
    by_contra hc; push Not at hc
    exact hS (by rw [h.low S hc]; simp)
  rw [h1]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (f := fun S => (25 / 2 : ℝ) ^ (S.card - 3) * c S ^ 2) (g := fun S => (2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2) _ (fun S _ => by positivity) (fun S _ => by positivity) fun S _ => ?_).trans ?_
  · have : (25 / 2 : ℝ) ^ (S.card - 3) * (2 / 25) ^ (S.card - 3) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow, sq_abs, sq_abs]
    calc _ = 1 * (c S ^ 2 * L S ^ 2) := by ring
      _ = (25 / 2 : ℝ) ^ (S.card - 3) * (2 / 25) ^ (S.card - 3) * (c S ^ 2 * L S ^ 2) := by rw [this]
      _ ≤ _ := le_of_eq (by ring)
  · have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (25 / 2 : ℝ) ^ (S.card - 3) * c S ^ 2 ≤ 1 := (sum_le_univ_sum_of_nonneg fun S => by positivity).trans h.le
    exact mul_le_of_le_one_left (sum_nonneg fun S _ => by positivity) h2

/-- Duality. -/
theorem starT_le (L : Finset (Fin n) → ℝ) {X : ℝ} (hX : 0 ≤ X) (h : ∀ c, TestA c → ∑ S, c S * L S ≤ X) : √(∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), (2 / 25 : ℝ) ^ (A.card - 3) * L A ^ 2) ≤ X := by
  set Q := ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), (2 / 25 : ℝ) ^ (A.card - 3) * L A ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun A _ => by positivity
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [← h0, sqrt_zero]; exact hX
  have hs := sqrt_pos.2 h0
  have hs2 := sq_sqrt h0.le
  set c : Finset (Fin n) → ℝ := fun S => if 3 ≤ S.card then (2 / 25 : ℝ) ^ (S.card - 3) * L S / √Q else 0 with hc
  have ht : TestA c := by
    refine ⟨fun S hS => by rw [hc]; simp only; rw [ite_eq_right (by omega)], le_of_eq ?_⟩
    have : ∀ S : Finset (Fin n), (25 / 2 : ℝ) ^ (S.card - 3) * c S ^ 2 = if 3 ≤ S.card then (2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2 / Q else 0 := fun S => by
      rw [hc]; simp only; split_ifs
      · have : (25 / 2 : ℝ) ^ (S.card - 3) * (2 / 25) ^ (S.card - 3) = 1 := by rw [← mul_pow]; norm_num
        rw [div_pow (_ * _) √Q, hs2, mul_pow]
        calc _ = (25 / 2 : ℝ) ^ (S.card - 3) * (2 / 25 : ℝ) ^ (S.card - 3) * ((2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2 / Q) := by ring
          _ = _ := by rw [this, one_mul]
      · simp
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_self h0.ne']
  have h1 := h c ht
  have h2 : ∑ S, c S * L S = √Q := by
    have : ∀ S : Finset (Fin n), c S * L S = if 3 ≤ S.card then (2 / 25 : ℝ) ^ (S.card - 3) * L S ^ 2 / √Q else 0 := fun S => by
      rw [hc]; simp only; split_ifs <;> ring
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_sqrt]
  rw [h2] at h1; exact h1

/-- The first-order term against the coefficients of `H`. -/
theorem LA_sub (hp : 0 < p) (v : Fin n → ℝ) {T : ℝ} (hT : 0 < T) {c : Finset (Fin n) → ℝ} (hc : TestA c) {B : ℝ → ℝ} (hB : IntegrableOn B (Set.Ioi 0))
    (h : ∀ t, 0 < t → √(ErA p v T t) ≤ t * B t) : LA km p v T c - ∑ S, c S * Hc v S ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), B t := by
  have i1 : ∀ S : Finset (Fin n), S.card ≠ 0 → IntegrableOn (fun t : ℝ => t ^ S.card / t * exp (-t ^ 2 / 2)) (Set.Ioi 0) := fun S hS => by
    refine (pow_gauss_integrable (S.card - 1)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht : (0 : ℝ) < t := ht
    simp only; congr 1
    rw [eq_div_iff ht.ne', ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hS)]
  have i1' : ∀ S : Finset (Fin n), IntegrableOn (fun t : ℝ => c S * ((∏ i ∈ S, v i) * (Complex.I ^ S.card).im) * (t ^ S.card / t * exp (-t ^ 2 / 2))) (Set.Ioi 0) := fun S => by
    by_cases hS : S.card = 0
    · simp [hS]
    · exact (i1 S hS).const_mul _
  have e1 : ∑ S, c S * Hc v S = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ∑ S, c S * ((∏ i ∈ S, v i) * (Complex.I ^ S.card).im) * (t ^ S.card / t * exp (-t ^ 2 / 2)) := by
    rw [integral_finsetSum _ fun S _ => i1' S, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Hc, ← Scalar.level_val, integral_const_mul]; ring
  have i2 := first_integrableA (p := p) kmult hT v c
  have i3 := integrable_finsetSum univ fun S _ => i1' S
  rw [LA, e1, ← mul_sub, ← integral_sub i2 i3]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (i2.sub i3) hB measurableSet_Ioi fun t ht => ?_) (by positivity)
  have ht : (0 : ℝ) < t := ht
  have h1 : t * (km (t / T) * (Sn p v c t / t) - ∑ S, c S * ((∏ i ∈ S, v i) * (Complex.I ^ S.card).im) * (t ^ S.card / t * exp (-t ^ 2 / 2))) =
      ∑ S, c S * ((Complex.I ^ S.card).im * (km (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2))) := by
    rw [mul_sub, show t * (km (t / T) * (Sn p v c t / t)) = km (t / T) * Sn p v c t by field_simp, Sn_eq hp, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    field_simp
  have h2 := hc.cauchy fun S => km (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)
  have h3 : ∑ S, c S * ((Complex.I ^ S.card).im * (km (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2))) ≤
      ∑ S, |c S| * |km (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)| := by
    refine sum_le_sum fun S _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (im_I_pow _)) (abs_nonneg _)
  refine le_of_mul_le_mul_left ?_ ht
  rw [h1]; exact h3.trans (h2.trans (h t ht))

/-- The weighted norm at one frequency. -/
def NA (v : Fin n → ℝ) (t : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  √(∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), ((2 / 25 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2) * F S ^ 2)

theorem NA_mono (v : Fin n → ℝ) (t : ℝ) {F G : Finset (Fin n) → ℝ} (h : ∀ S : Finset (Fin n), 3 ≤ S.card → |F S| ≤ G S) : NA v t F ≤ NA v t G := by
  refine sqrt_le_sqrt (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h S (mem_filter.1 hS).2) 2

theorem NA_add (v : Fin n → ℝ) (t : ℝ) (F G : Finset (Fin n) → ℝ) : NA v t (fun S => F S + G S) ≤ NA v t F + NA v t G := by
  set s := univ.filter fun S : Finset (Fin n) => 3 ≤ S.card
  set w : Finset (Fin n) → ℝ := fun S => (2 / 25 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2
  have hw : ∀ S, 0 ≤ w S := fun S => by positivity
  have a0 : 0 ≤ ∑ S ∈ s, w S * F S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have b0 : 0 ≤ ∑ S ∈ s, w S * G S ^ 2 := sum_nonneg fun S _ => mul_nonneg (hw S) (sq_nonneg _)
  have h1 : ∑ S ∈ s, w S * (F S * G S) ≤ √(∑ S ∈ s, w S * F S ^ 2) * √(∑ S ∈ s, w S * G S ^ 2) := by
    rw [← sqrt_mul a0]
    exact le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) fun S _ => le_of_eq (by ring))
  refine sqrt_le_iff.2 ⟨by unfold NA; positivity, ?_⟩
  have e : ∑ S ∈ s, w S * (F S + G S) ^ 2 = ∑ S ∈ s, w S * F S ^ 2 + 2 * ∑ S ∈ s, w S * (F S * G S) + ∑ S ∈ s, w S * G S ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring
  have s1 := sq_sqrt a0
  have s2 := sq_sqrt b0
  change ∑ S ∈ s, w S * (F S + G S) ^ 2 ≤ (√(∑ S ∈ s, w S * F S ^ 2) + √(∑ S ∈ s, w S * G S ^ 2)) ^ 2
  rw [e, add_sq, s1, s2]; linarith

/-- The norm of a family with a bound that is geometric in the level. -/
theorem NA_le (v : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) {F G : Finset (Fin n) → ℝ} {D ρ K : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (h : ∀ S : Finset (Fin n), 3 ≤ S.card → F S ^ 2 ≤ D * ρ ^ S.card * G S) (hG : ∀ m : ℕ, ∑ S ∈ lev n (m + 3), (∏ i ∈ S, v i ^ 2) * G S ≤ K / m.factorial) :
    NA v t F ≤ √(D * K * ρ ^ 3) * (t ^ 3 * exp (ρ * t ^ 2 / 25)) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := level_sum hK (by positivity : 0 ≤ ρ * (2 / 25)) (sq_nonneg t) hG
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D * ρ ^ 3)
  rw [mul_pow, sq_sqrt (by positivity), mul_pow, ← exp_natCast_mul]
  refine le_trans ?_ (h2.trans (le_of_eq ?_))
  · rw [mul_sum]; refine sum_le_sum fun S hS => ?_
    have hS := (mem_filter.1 hS).2
    have e : ρ ^ S.card = ρ ^ 3 * ρ ^ (S.card - 3) := by rw [← pow_add]; congr 1; omega
    calc _ ≤ ((2 / 25 : ℝ) ^ (S.card - 3) * (t ^ S.card * ∏ i ∈ S, v i) ^ 2) * (D * ρ ^ S.card * G S) := by gcongr; exact h S hS
      _ = _ := by rw [e, mul_pow ρ, mul_pow (t ^ S.card), prod_pow, ← pow_mul, ← pow_mul, mul_comm 2 S.card]; ring
  · rw [show ρ * (2 / 25) * t ^ 2 = (2 : ℕ) * (ρ * t ^ 2 / 25) by push_cast; ring]; ring


theorem NA_abs (v : Fin n → ℝ) (t : ℝ) (F : Finset (Fin n) → ℝ) : (NA v t fun S => |F S|) = NA v t F := by simp only [NA, sq_abs]

end
end Halfspace.Erasure.Wide

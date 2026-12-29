import Common.Lemma1
import Erasure.Scalar.Poly

/-! # The coefficients of the first-order term, and the test by duality -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The odd factor of one coordinate. -/
def hh (p : ℝ) (u : ℝ) : ℝ := √p * sin (u / √p)

theorem EQ_coordY (hp : 0 < p) (i : Fin n) (u : ℝ) (k k' : ℝ → ℝ → ℝ) (hk : ∀ β s w, k (β + s) w - k (β - s) w = 2 * sin s * k' β w)
    {β W : Finset (Fin n) → Cube n → ℝ} (hβ : Free i β) (hW : Free i W) :
    (EQ p fun I x => Yv p I x i * k (β I x + u * Yv p I x i) (W I x)) = hh p u * EQ p fun I x => k' (β I x) (W I x) := by
  have hd := sqrt_pos.2 hp
  have h1 : ∀ I, (Ex fun x => Yv p I x i * k (β I x + u * Yv p I x i) (W I x)) = (if i ∈ I then sin (u / √p) / √p else 0) * Ex fun x => k' (β I x) (W I x) := fun I => by
    have h2 := Ex_equiv (fl i) fun x => Yv p I x i * k (β I x + u * Yv p I x i) (W I x)
    have h3 : 2 * (Ex fun x => Yv p I x i * k (β I x + u * Yv p I x i) (W I x)) = 2 * ((if i ∈ I then sin (u / √p) / √p else 0) * Ex fun x => k' (β I x) (W I x)) := by
      rw [two_mul]; nth_rw 1 [← h2]
      rw [← Ex_add, ← mul_assoc, ← Ex_mul_left]
      refine Ex_congr fun x => ?_
      rw [hβ.2, hW.2, Yv_fl_self, mul_neg, ← sub_eq_add_neg]
      have h4 := hk (β I x) (u * Yv p I x i) (W I x)
      have h5 : -Yv p I x i * k (β I x - u * Yv p I x i) (W I x) + Yv p I x i * k (β I x + u * Yv p I x i) (W I x) = Yv p I x i * (2 * sin (u * Yv p I x i) * k' (β I x) (W I x)) := by rw [← h4]; ring
      rw [h5, ← mul_assoc]; congr 1
      rw [Yv]; split_ifs with h
      · rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp only [sg, h, ite_true, Bool.false_eq_true, ite_false]
        · rw [show u * (1 / √p) = u / √p by ring]; ring
        · rw [show u * (-1 / √p) = -(u / √p) by ring, sin_neg]; ring
      · simp
    linarith
  rw [EQ, EI_congr h1, EI_free p i _ _ _ fun I => Ex_congr fun x => by rw [hβ.1, hW.1], hh, EQ]
  have : p * (sin (u / √p) / √p) = √p * sin (u / √p) := by
    nth_rw 1 [← mul_self_sqrt hp.le]; field_simp
  rw [this]; ring

/-- The means of `Y_S` against the sine and the cosine of the part of `Z` on `S`. -/
theorem EQ_sincos (hp : 0 < p) (c : Fin n → ℝ) (S : Finset (Fin n)) :
    (EQ p fun I x => YS p S I x * cos (∑ j ∈ S, c j * Yv p I x j)) = (Complex.I ^ S.card).re * ∏ i ∈ S, hh p (c i) ∧
    (EQ p fun I x => YS p S I x * sin (∑ j ∈ S, c j * Yv p I x j)) = (Complex.I ^ S.card).im * ∏ i ∈ S, hh p (c i) := by
  induction S using Finset.induction_on with
  | empty => simp [YS, EQ_const]
  | insert i S hi ih =>
    have fβ : Free i fun I x => ∑ j ∈ S, c j * Yv p I x j :=
      ⟨fun I x => sum_congr rfl fun j hj => by rw [Yv_insert (ne_of_mem_of_not_mem hj hi)], fun I x => sum_congr rfl fun j hj => by rw [Yv_fl (ne_of_mem_of_not_mem hj hi)]⟩
    have e1 := EQ_coordY hp i (c i) (fun β w => w * cos β) (fun β w => -(w * sin β)) (fun β s w => by simp only [cos_add, cos_sub]; ring) fβ (free_YS (p := p) hi)
    have e2 := EQ_coordY hp i (c i) (fun β w => w * sin β) (fun β w => w * cos β) (fun β s w => by simp only [sin_add, sin_sub]; ring) fβ (free_YS (p := p) hi)
    have e3 : (EQ p fun I x => -(YS p S I x * sin (∑ j ∈ S, c j * Yv p I x j))) = -EQ p fun I x => YS p S I x * sin (∑ j ∈ S, c j * Yv p I x j) := by
      rw [← neg_one_mul, ← EQ_mul_left]; exact EQ_congr fun I x => by ring
    rw [e3, ih.2] at e1
    rw [ih.1] at e2
    have hc : (Complex.I ^ (insert i S).card).re = -(Complex.I ^ S.card).im ∧ (Complex.I ^ (insert i S).card).im = (Complex.I ^ S.card).re := by
      rw [card_insert_of_notMem hi, pow_succ]; simp
    rw [hc.1, hc.2, prod_insert hi]
    constructor
    · rw [show -(Complex.I ^ S.card).im * (hh p (c i) * ∏ i ∈ S, hh p (c i)) = hh p (c i) * -((Complex.I ^ S.card).im * ∏ i ∈ S, hh p (c i)) by ring, ← e1]
      exact EQ_congr fun I x => by rw [YS, prod_insert hi, sum_insert hi, add_comm (c i * _)]; simp only [YS]; ring
    · rw [show (Complex.I ^ S.card).re * (hh p (c i) * ∏ i ∈ S, hh p (c i)) = hh p (c i) * ((Complex.I ^ S.card).re * ∏ i ∈ S, hh p (c i)) by ring, ← e2]
      exact EQ_congr fun I x => by rw [YS, prod_insert hi, sum_insert hi, add_comm (c i * _)]; simp only [YS]; ring

/-- The product of the factors, up to the sign of the level. -/
def pr (p : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) : ℝ := (∏ i ∈ S, hh p (t * v i)) * ∏ i ∈ univ \ S, ph p (t * v i)

theorem EQ_sin_one (hp : 0 < p) (v : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    (EQ p fun I x => YS p S I x * sin (∑ j, t * v j * Yv p I x j)) = (Complex.I ^ S.card).im * pr p v S t := by
  have h := EQ_coords (p := p) (fun j => t * v j) (fun β w => w * sin β) (fun β s w => by simp only [sin_add, sin_sub]; ring) (W := YS p S) (univ \ S)
    fun i hi => free_YS (mem_sdiff.1 hi).2
  have hS : univ \ (univ \ S) = S := by ext; simp
  simp only [hS] at h
  rw [h, (EQ_sincos hp _ S).2, pr]; ring

theorem Sn_eq (hp : 0 < p) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (t : ℝ) : Sn p v c t = ∑ S, c S * ((Complex.I ^ S.card).im * pr p v S t) := by
  have h1 : ∀ (I : Finset (Fin n)) (x : Cube n), Po p c I x * sin (t * zq p v I x) = ∑ S, c S * (YS p S I x * sin (∑ j, t * v j * Yv p I x j)) := fun I x => by
    have h2 : t * zq p v I x = ∑ j, t * v j * Yv p I x j := by rw [zq_eq, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [h2, Po, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [Sn, EQ_congr h1, EQ_sum]
  exact sum_congr rfl fun S _ => by rw [EQ_mul_left, EQ_sin_one hp]

theorem im_I_pow (k : ℕ) : |(Complex.I ^ k).im| ≤ 1 := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_pow, Complex.norm_I, one_pow]

/-- The square of the error at one frequency, in the star norm. -/
def Er (p : ℝ) (v : Fin n → ℝ) (T t : ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (1 / 10 : ℝ) ^ (S.card - 3) * (psi (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)) ^ 2

/-- The test polynomials: supported on the levels from 3, dual to the star norm. -/
structure Test (c : Finset (Fin n) → ℝ) : Prop where
  low : ∀ S, S.card < 3 → c S = 0
  le : ∑ S, 10 ^ (S.card - 3) * c S ^ 2 ≤ 1

theorem Test.sq {c : Finset (Fin n) → ℝ} (h : Test c) : ∑ S, c S ^ 2 ≤ 1 :=
  (sum_le_sum fun S _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))).trans h.le

theorem Test.cauchy {c : Finset (Fin n) → ℝ} (h : Test c) (L : Finset (Fin n) → ℝ) :
    ∑ S, |c S| * |L S| ≤ √(∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (1 / 10 : ℝ) ^ (S.card - 3) * L S ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  have h1 : ∑ S, |c S| * |L S| = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), |c S| * |L S| := by
    refine (sum_filter_of_ne fun S _ hS => ?_).symm
    by_contra hc; push Not at hc
    exact hS (by rw [h.low S hc]; simp)
  rw [h1]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (f := fun S => 10 ^ (S.card - 3) * c S ^ 2) (g := fun S => (1 / 10 : ℝ) ^ (S.card - 3) * L S ^ 2) _ (fun S _ => by positivity) (fun S _ => by positivity) fun S _ => ?_).trans ?_
  · have : (10 : ℝ) ^ (S.card - 3) * (1 / 10) ^ (S.card - 3) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow, sq_abs, sq_abs]
    calc _ = 1 * (c S ^ 2 * L S ^ 2) := by ring
      _ = 10 ^ (S.card - 3) * (1 / 10) ^ (S.card - 3) * (c S ^ 2 * L S ^ 2) := by rw [this]
      _ ≤ _ := le_of_eq (by ring)
  · have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 3 ≤ S.card), (10 : ℝ) ^ (S.card - 3) * c S ^ 2 ≤ 1 := (sum_le_univ_sum_of_nonneg fun S => by positivity).trans h.le
    exact mul_le_of_le_one_left (sum_nonneg fun S _ => by positivity) h2

/-- Duality. -/
theorem starA_le (L : Finset (Fin n) → ℝ) {X : ℝ} (hX : 0 ≤ X) (h : ∀ c, Test c → ∑ S, c S * L S ≤ X) : starA L ≤ X := by
  set Q := ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 3 ≤ A.card), (1 / 10 : ℝ) ^ (A.card - 3) * L A ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun A _ => by positivity
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [starA, ← hQ, ← h0, sqrt_zero]; exact hX
  have hs := sqrt_pos.2 h0
  have hs2 := sq_sqrt h0.le
  set c : Finset (Fin n) → ℝ := fun S => if 3 ≤ S.card then (1 / 10 : ℝ) ^ (S.card - 3) * L S / √Q else 0 with hc
  have ht : Test c := by
    refine ⟨fun S hS => by rw [hc]; simp only; rw [ite_eq_right (by omega)], le_of_eq ?_⟩
    have : ∀ S : Finset (Fin n), (10 : ℝ) ^ (S.card - 3) * c S ^ 2 = if 3 ≤ S.card then (1 / 10 : ℝ) ^ (S.card - 3) * L S ^ 2 / Q else 0 := fun S => by
      rw [hc]; simp only; split_ifs
      · have : (10 : ℝ) ^ (S.card - 3) * (1 / 10) ^ (S.card - 3) = 1 := by rw [← mul_pow]; norm_num
        rw [div_pow, hs2, mul_pow]
        calc _ = 10 ^ (S.card - 3) * (1 / 10 : ℝ) ^ (S.card - 3) * ((1 / 10 : ℝ) ^ (S.card - 3) * L S ^ 2 / Q) := by ring
          _ = _ := by rw [this, one_mul]
      · simp
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_self h0.ne']
  have h1 := h c ht
  have h2 : ∑ S, c S * L S = √Q := by
    have : ∀ S : Finset (Fin n), c S * L S = if 3 ≤ S.card then (1 / 10 : ℝ) ^ (S.card - 3) * L S ^ 2 / √Q else 0 := fun S => by
      rw [hc]; simp only; split_ifs <;> ring
    rw [sum_congr rfl fun S _ => this S, ← sum_filter, ← sum_div, ← hQ, div_sqrt]
  rw [h2] at h1; exact h1

/-- The first-order term against the coefficients of `H`. -/
theorem La_sub (hp : 0 < p) (v : Fin n → ℝ) {T : ℝ} (hT : 0 < T) {c : Finset (Fin n) → ℝ} (hc : Test c) {B : ℝ → ℝ} (hB : IntegrableOn B (Set.Ioi 0))
    (h : ∀ t, 0 < t → √(Er p v T t) ≤ t * B t) : La p v T c - ∑ S, c S * Hc v S ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), B t := by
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
  have i2 := first_integrable (p := p) hT v c
  have i3 := integrable_finsetSum univ fun S _ => i1' S
  rw [La, e1, ← mul_sub, ← integral_sub i2 i3]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (i2.sub i3) hB measurableSet_Ioi fun t ht => ?_) (by positivity)
  have ht : (0 : ℝ) < t := ht
  have h1 : t * (psi (t / T) * (Sn p v c t / t) - ∑ S, c S * ((∏ i ∈ S, v i) * (Complex.I ^ S.card).im) * (t ^ S.card / t * exp (-t ^ 2 / 2))) =
      ∑ S, c S * ((Complex.I ^ S.card).im * (psi (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2))) := by
    rw [mul_sub, show t * (psi (t / T) * (Sn p v c t / t)) = psi (t / T) * Sn p v c t by field_simp, Sn_eq hp, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    field_simp
  have h2 := hc.cauchy fun S => psi (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)
  have h3 : ∑ S, c S * ((Complex.I ^ S.card).im * (psi (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2))) ≤
      ∑ S, |c S| * |psi (t / T) * pr p v S t - t ^ S.card * (∏ i ∈ S, v i) * exp (-t ^ 2 / 2)| := by
    refine sum_le_sum fun S _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (im_I_pow _)) (abs_nonneg _)
  refine le_of_mul_le_mul_left ?_ ht
  rw [h1]; exact h3.trans (h2.trans (h t ht))

end
end Halfspace.Erasure.OP

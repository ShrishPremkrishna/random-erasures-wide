import Wide.StarK
import Wide.StarLemma

/-! # The multiplier `k` (`ψ` in the paper) gives a majorant of the absolute value

For `x > 0` the shifts `J (x - l)`, `l` in the half-integers, add up to 1; the sum with the signs of `l` is `N1 x`, and `x N1 x + (1 + cos 2πx) / π² ≥ x` since
the terms with `l < 0` are at most a telescoping sum. One integration by parts turns the left side into the integral with the multiplier `k`. -/
namespace Halfspace.Erasure.Wide
open Real Finset OP MeasureTheory Filter Topology
noncomputable section

/-- The multiplier on `(0, 1)`. -/
def km (s : ℝ) : ℝ := if 0 < s ∧ s < 1 then kk (π * s) else 0

/-! ## The Riemann-Lebesgue lemma for sine and cosine -/

theorem rl {h : ℝ → ℝ} (hi : IntegrableOn h (Set.Ioo 0 1)) :
    Tendsto (fun N : ℕ => ∫ s in Set.Ioo (0 : ℝ) 1, h s * cos (2 * π * N * s)) atTop (𝓝 0) ∧ Tendsto (fun N : ℕ => ∫ s in Set.Ioo (0 : ℝ) 1, h s * sin (2 * π * N * s)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_integral_exp_smul_cocompact fun s => (((Set.Ioo (0 : ℝ) 1).indicator h s : ℝ) : ℂ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact)
  have hc : ∀ N : ℕ, IntegrableOn (fun s => h s * cos (2 * π * N * s)) (Set.Ioo 0 1) := fun N =>
    hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun s => abs_cos_le_one _)
  have hs : ∀ N : ℕ, IntegrableOn (fun s => h s * sin (2 * π * N * s)) (Set.Ioo 0 1) := fun N =>
    hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun s => abs_sin_le_one _)
  have e : ∀ N : ℕ, (∫ v : ℝ, fourierChar (-(v * (N : ℝ))) • (((Set.Ioo (0 : ℝ) 1).indicator h v : ℝ) : ℂ)) =
      ((∫ s in Set.Ioo (0 : ℝ) 1, h s * cos (2 * π * N * s) : ℝ) : ℂ) - ((∫ s in Set.Ioo (0 : ℝ) 1, h s * sin (2 * π * N * s) : ℝ) : ℂ) * Complex.I := fun N => by
    have e1 : ∀ v : ℝ, fourierChar (-(v * (N : ℝ))) • (((Set.Ioo (0 : ℝ) 1).indicator h v : ℝ) : ℂ) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun s => ((h s * cos (2 * π * N * s) : ℝ) : ℂ) - ((h s * sin (2 * π * N * s) : ℝ) : ℂ) * Complex.I) v := fun v => by
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Circle.smul_def, fourierChar_apply, smul_eq_mul]
        rw [show ((2 * π * -(v * (N : ℝ)) : ℝ) : ℂ) * Complex.I = -(((2 * π * N * v : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have h2 : ((cos (2 * π * N * v) : ℝ) : ℂ) ^ 2 + ((sin (2 * π * N * v) : ℝ) : ℂ) ^ 2 = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, cos_sq_add_sin_sq, Complex.ofReal_one]
        rw [inv_eq_of_mul_eq_one_right (b := ((cos (2 * π * N * v) : ℝ) : ℂ) - ((sin (2 * π * N * v) : ℝ) : ℂ) * Complex.I)]
        · push_cast; ring
        · linear_combination h2 - ((sin (2 * π * N * v) : ℝ) : ℂ) ^ 2 * Complex.I_sq
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]; simp
    have i1 : IntegrableOn (fun s : ℝ => ((h s * cos (2 * π * N * s) : ℝ) : ℂ)) (Set.Ioo 0 1) := Integrable.ofReal (𝕜 := ℂ) (hc N)
    have i2 : IntegrableOn (fun s : ℝ => ((h s * sin (2 * π * N * s) : ℝ) : ℂ) * Complex.I) (Set.Ioo 0 1) := (Integrable.ofReal (𝕜 := ℂ) (hs N)).mul_const _
    have j1 : ∫ s in Set.Ioo (0 : ℝ) 1, ((h s * cos (2 * π * N * s) : ℝ) : ℂ) = ((∫ s in Set.Ioo (0 : ℝ) 1, h s * cos (2 * π * N * s) : ℝ) : ℂ) := integral_complex_ofReal
    have j2 : ∫ s in Set.Ioo (0 : ℝ) 1, ((h s * sin (2 * π * N * s) : ℝ) : ℂ) = ((∫ s in Set.Ioo (0 : ℝ) 1, h s * sin (2 * π * N * s) : ℝ) : ℂ) := integral_complex_ofReal
    refine (integral_congr_ae (Eventually.of_forall e1)).trans ?_
    rw [integral_indicator measurableSet_Ioo]
    refine (integral_sub i1 i2).trans ?_
    rw [j1, integral_mul_const, j2]
  have h2 := h1.congr e
  have r : ∀ C S : ℝ, ((C : ℂ) - (S : ℂ) * Complex.I).re = C ∧ ((C : ℂ) - (S : ℂ) * Complex.I).im = -S := fun C S => by
    constructor <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  constructor
  · have h3 := (Complex.continuous_re.tendsto 0).comp h2
    rw [Complex.zero_re] at h3
    exact h3.congr fun N => (r _ _).1
  · have h3 := (Complex.continuous_im.tendsto 0).comp h2
    rw [Complex.zero_im] at h3
    have h4 := h3.neg
    rw [neg_zero] at h4
    exact h4.congr fun N => by rw [Function.comp_apply, (r _ _).2, neg_neg]

/-! ## The squared cardinal sine and its half-integer shifts -/

def Jh (z : ℝ) : ℝ := ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (1 - s) * cos (2 * π * s * z)

theorem ioo_eq (f : ℝ → ℝ) : ∫ s in Set.Ioo (0 : ℝ) 1, f s = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem Jh_eq {z : ℝ} (hz : z ≠ 0) : Jh z = (1 - cos (2 * π * z)) / (2 * π ^ 2 * z ^ 2) := by
  have ha : 2 * π * z ≠ 0 := by have := pi_pos.ne'; positivity
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => 2 * ((1 - s) * sin (2 * π * s * z) / (2 * π * z) - cos (2 * π * s * z) / (2 * π * z) ^ 2)) (2 * (1 - s) * cos (2 * π * s * z)) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * π * s * z) (2 * π * z) s := (((hasDerivAt_id s).const_mul (2 * π)).mul_const z).congr_deriv (by ring)
    refine (((((hasDerivAt_id s).const_sub 1).mul h1.sin).div_const (2 * π * z)).sub (h1.cos.div_const ((2 * π * z) ^ 2)) |>.const_mul 2).congr_deriv ?_
    simp only [id]; field_simp; ring
  rw [Jh, ioo_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, zero_mul, sin_zero, cos_zero, sub_self, mul_one]
  field_simp; ring

theorem Jh_zero : Jh 0 = 1 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 2 * s - s ^ 2) (2 * (1 - s) * cos (2 * π * s * 0)) s := fun s _ => by
    refine (((hasDerivAt_id s).const_mul 2).sub (hasDerivAt_pow 2 s)).congr_deriv ?_
    simp; ring
  rw [Jh, ioo_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem sum_sin (N : ℕ) (s : ℝ) : (∑ j ∈ range N, 2 * sin (2 * π * s * (j + 1 / 2))) * sin (π * s) = 1 - cos (2 * π * N * s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih]
    have h1 := cos_sub_cos (2 * π * N * s) (2 * π * (N + 1 : ℕ) * s)
    push_cast at h1 ⊢
    rw [show (2 * π * N * s + 2 * π * (N + 1) * s) / 2 = 2 * π * s * (N + 1 / 2) by ring, show (2 * π * N * s - 2 * π * (N + 1) * s) / 2 = -(π * s) by ring, sin_neg] at h1
    linarith

theorem sum_cos (N : ℕ) (s : ℝ) : (∑ j ∈ range N, 2 * cos (2 * π * s * (j + 1 / 2))) * sin (π * s) = sin (2 * π * N * s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih]
    have h1 := sin_sub_sin (2 * π * (N + 1 : ℕ) * s) (2 * π * N * s)
    push_cast at h1 ⊢
    rw [show (2 * π * (N + 1) * s - 2 * π * N * s) / 2 = π * s by ring, show (2 * π * (N + 1) * s + 2 * π * N * s) / 2 = 2 * π * s * (N + 1 / 2) by ring] at h1
    linarith

theorem sin_pos' {s : ℝ} (h : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < sin (π * s) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h.1) (by have := mul_lt_mul_of_pos_left h.2 pi_pos; linarith)

/-- `s (1 - s) ≤ sin (π s) / 2`. -/
theorem sin_ge' {s : ℝ} (h : s ∈ Set.Ioo (0 : ℝ) 1) : 2 * (s * (1 - s)) ≤ sin (π * s) := by
  have h0 := h.1
  have h1 := h.2
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → 2 * r ≤ sin (π * r) := fun r r0 r1 => by
    have := mul_le_sin (x := π * r) (by positivity) (by nlinarith [pi_pos])
    refine le_trans (le_of_eq ?_) this; field_simp
  rcases le_total s (1 / 2) with h2 | h2
  · have := key s h0.le h2; nlinarith
  · have := key (1 - s) (by linarith) (by linarith)
    rw [show π * (1 - s) = π - π * s by ring, sin_pi_sub] at this; nlinarith

/-- Integrability of `2 (1 - s) c(s) / sin (π s)` when `|c s| ≤ C s`. -/
theorem div_sin_integrable {c : ℝ → ℝ} (hc : Continuous c) {C : ℝ} (h : ∀ s, 0 < s → |c s| ≤ C * s) : IntegrableOn (fun s => 2 * (1 - s) * c s / sin (π * s)) (Set.Ioo 0 1) := by
  refine Measure.integrableOn_of_bounded (M := |C|) (by simp) (Measurable.aestronglyMeasurable (by have := hc.measurable; fun_prop)) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_))
  have h1 := sin_pos' hs
  have h2 := sin_ge' hs
  have h3 := h s hs.1
  have h4 : 0 < 1 - s := by linarith [hs.2]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_iff₀ h1, abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 - s))]
  calc _ ≤ 2 * (1 - s) * (|C| * s) := by gcongr; exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hs.1.le)
    _ = |C| * (2 * (s * (1 - s))) := by ring
    _ ≤ _ := by gcongr

theorem Jh_int (z : ℝ) : IntegrableOn (fun s => 2 * (1 - s) * cos (2 * π * s * z)) (Set.Ioo 0 1) :=
  (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self

/-- The sum with signs. -/
def N1 (x : ℝ) : ℝ := ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (1 - s) * sin (2 * π * s * x) / sin (π * s)

theorem N1_int (x : ℝ) : IntegrableOn (fun s => 2 * (1 - s) * sin (2 * π * s * x) / sin (π * s)) (Set.Ioo 0 1) :=
  div_sin_integrable (c := fun s => sin (2 * π * s * x)) (by fun_prop) (C := 2 * π * |x|) fun s hs => by
    refine abs_sin_le_abs.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by positivity)]; ring

theorem cos_mul_sub (a x c : ℝ) : cos (a * (x - c)) = cos (a * x) * cos (a * c) + sin (a * x) * sin (a * c) := by rw [mul_sub, cos_sub]
theorem cos_mul_add (a x c : ℝ) : cos (a * (x + c)) = cos (a * x) * cos (a * c) - sin (a * x) * sin (a * c) := by rw [mul_add, cos_add]

theorem Jh_sum (N : ℕ) (a c : ℕ → ℝ) (r : ℝ) :
    IntegrableOn (fun s => ∑ j ∈ range N, (2 * (1 - s) * cos (2 * π * s * a j) + r * (2 * (1 - s) * cos (2 * π * s * c j)))) (Set.Ioo 0 1) ∧
    ∑ j ∈ range N, (Jh (a j) + r * Jh (c j)) = ∫ s in Set.Ioo (0 : ℝ) 1, ∑ j ∈ range N, (2 * (1 - s) * cos (2 * π * s * a j) + r * (2 * (1 - s) * cos (2 * π * s * c j))) := by
  have h : ∀ j, IntegrableOn (fun s => 2 * (1 - s) * cos (2 * π * s * a j) + r * (2 * (1 - s) * cos (2 * π * s * c j))) (Set.Ioo 0 1) := fun j => (Jh_int (a j)).add ((Jh_int (c j)).const_mul r)
  refine ⟨integrable_finsetSum _ fun j _ => h j, ?_⟩
  rw [integral_finsetSum _ fun j _ => h j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_add (Jh_int (a j)) ((Jh_int (c j)).const_mul r), integral_const_mul]; rfl

theorem signed_limit (x : ℝ) : Tendsto (fun N : ℕ => ∑ j ∈ range N, (Jh (x - (j + 1 / 2)) + -1 * Jh (x + (j + 1 / 2)))) atTop (𝓝 (N1 x)) := by
  have h1 := ((rl (N1_int x)).1).const_sub (N1 x)
  rw [sub_zero] at h1
  refine h1.congr fun N => ?_
  have hi : IntegrableOn (fun s => 2 * (1 - s) * sin (2 * π * s * x) / sin (π * s) * cos (2 * π * N * s)) (Set.Ioo 0 1) :=
    (N1_int x).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun s => abs_cos_le_one _)
  rw [(Jh_sum N (fun j => x - (j + 1 / 2)) (fun j => x + (j + 1 / 2)) (-1)).2, N1, ← integral_sub (N1_int x) hi]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h2 := (sin_pos' hs).ne'
  have h3 := sum_sin N s
  have h4 : ∀ j ∈ range N, 2 * (1 - s) * cos (2 * π * s * (x - (j + 1 / 2))) + -1 * (2 * (1 - s) * cos (2 * π * s * (x + (j + 1 / 2)))) = 2 * (1 - s) * sin (2 * π * s * x) * (2 * sin (2 * π * s * (j + 1 / 2))) := fun j _ => by
    rw [cos_mul_sub (2 * π * s) x (j + 1 / 2), cos_mul_add (2 * π * s) x (j + 1 / 2)]; ring
  rw [sum_congr rfl h4, ← mul_sum, eq_div_of_mul_eq h2 h3]; ring

theorem unit_half (N : ℕ) : ∑ j ∈ range (N + 1), (Jh (1 / 2 - (j + 1 / 2)) + Jh (1 / 2 + (j + 1 / 2))) = 1 := by
  have hz : ∀ j : ℕ, Jh (1 / 2 + (j + 1 / 2)) = 0 := fun j => by
    rw [Jh_eq (by positivity), show 2 * π * (1 / 2 + ((j : ℝ) + 1 / 2)) = ((j + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring, cos_nat_mul_two_pi]; simp
  rw [sum_range_succ', sum_eq_zero fun j _ => ?_]
  · rw [hz 0]; simp [Jh_zero]
  · rw [hz, Jh_eq (by push_cast; intro h; have : (0 : ℝ) ≤ j := by positivity
                      linarith), show 2 * π * (1 / 2 - (((j + 1 : ℕ) : ℝ) + 1 / 2)) = -(((j + 1 : ℕ) : ℝ) * (2 * π)) by ring, cos_neg, cos_nat_mul_two_pi]; simp

theorem unit_limit (x : ℝ) : Tendsto (fun N : ℕ => ∑ j ∈ range (N + 1), (Jh (x - (j + 1 / 2)) + 1 * Jh (x + (j + 1 / 2)))) atTop (𝓝 1) := by
  have hi : IntegrableOn (fun s => 2 * (1 - s) * (cos (2 * π * s * x) - cos (2 * π * s * (1 / 2))) / sin (π * s)) (Set.Ioo 0 1) :=
    div_sin_integrable (c := fun s => cos (2 * π * s * x) - cos (2 * π * s * (1 / 2))) (by fun_prop) (C := 2 * π * |x - 1 / 2|) fun s hs => by
      refine (abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]; ring
  have h1 := (((rl hi).2).comp (tendsto_add_atTop_nat 1)).add_const 1
  rw [zero_add] at h1
  refine h1.congr fun N => ?_
  have h5 : ∑ j ∈ range (N + 1), (Jh (1 / 2 - (j + 1 / 2)) + 1 * Jh (1 / 2 + (j + 1 / 2))) = 1 := by simpa only [one_mul] using unit_half N
  have g := Jh_sum (N + 1) (fun j => x - (j + 1 / 2)) (fun j => x + (j + 1 / 2)) 1
  have g' := Jh_sum (N + 1) (fun j => 1 / 2 - (j + 1 / 2)) (fun j => 1 / 2 + (j + 1 / 2)) 1
  rw [g'.2] at h5
  have h6 : (∫ s in Set.Ioo (0 : ℝ) 1, 2 * (1 - s) * (cos (2 * π * s * x) - cos (2 * π * s * (1 / 2))) / sin (π * s) * sin (2 * π * (N + 1 : ℕ) * s)) =
      ∑ j ∈ range (N + 1), (Jh (x - (j + 1 / 2)) + 1 * Jh (x + (j + 1 / 2))) - 1 := by
    have h7 : ∀ S : ℝ, S - 1 = S - _ := fun S => congrArg (S - ·) h5.symm
    rw [h7, g.2, ← integral_sub g.1 g'.1]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h2 := (sin_pos' hs).ne'
    have h3 := sum_cos (N + 1) s
    have h4 : ∀ y : ℝ, ∑ j ∈ range (N + 1), (2 * (1 - s) * cos (2 * π * s * (y - (j + 1 / 2))) + 1 * (2 * (1 - s) * cos (2 * π * s * (y + (j + 1 / 2))))) = 2 * (1 - s) * cos (2 * π * s * y) * ∑ j ∈ range (N + 1), (2 * cos (2 * π * s * (j + 1 / 2))) := fun y => by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [cos_mul_sub (2 * π * s) y (j + 1 / 2), cos_mul_add (2 * π * s) y (j + 1 / 2)]; ring
    rw [h4, h4, ← sub_mul, eq_div_of_mul_eq h2 h3]; ring
  simp only [Function.comp_apply]
  rw [h6]; ring

/-- The majorant in closed form. -/
theorem N1_ge {x : ℝ} (hx : 0 < x) : x ≤ x * N1 x + (1 + cos (2 * π * x)) / π ^ 2 := by
  set c := (1 + cos (2 * π * x)) / π ^ 2 with hc
  have c0 : 0 ≤ c := div_nonneg (by linarith [neg_one_le_cos (2 * π * x)]) (by positivity)
  have hJ : ∀ j : ℕ, Jh (x + (j + 1 / 2)) ≤ c / 2 * (1 / (x + j) - 1 / (x + (j + 1 : ℕ))) := fun j => by
    have hz : 0 < x + ((j : ℝ) + 1 / 2) := by positivity
    have h1 : cos (2 * π * (x + ((j : ℝ) + 1 / 2))) = -cos (2 * π * x) := by
      rw [show 2 * π * (x + ((j : ℝ) + 1 / 2)) = 2 * π * x + π + (j : ℝ) * (2 * π) by ring, cos_add_nat_mul_two_pi, cos_add_pi]
    rw [Jh_eq hz.ne', h1, sub_neg_eq_add, show (1 + cos (2 * π * x)) / (2 * π ^ 2 * (x + ((j : ℝ) + 1 / 2)) ^ 2) = c / 2 * (1 / (x + ((j : ℝ) + 1 / 2)) ^ 2) by rw [hc]; field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    have a1 : 0 < x + (j : ℝ) := by positivity
    have a2 : 0 < x + ((j : ℝ) + 1) := by positivity
    rw [div_sub_div _ _ a1.ne' a2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : ∀ N : ℕ, ∑ j ∈ range (N + 1), Jh (x + (j + 1 / 2)) ≤ c / 2 * (1 / x) := fun N => by
    refine (sum_le_sum fun j _ => hJ j).trans ?_
    rw [← mul_sum, sum_range_sub' (fun j : ℕ => 1 / (x + (j : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 1 / (x + ((N + 1 : ℕ) : ℝ)) := by positivity
    simp only [Nat.cast_zero, add_zero]; linarith
  have l1 := ((signed_limit x).comp (tendsto_add_atTop_nat 1)).const_mul x
  have l2 := ((unit_limit x).const_mul x).sub_const c
  have h := le_of_tendsto_of_tendsto' l2 l1 fun N => by
    have h1 := mul_le_mul_of_nonneg_left (hsum N) hx.le
    have h2 : x * (c / 2 * (1 / x)) = c / 2 := by field_simp
    simp only [Function.comp_apply]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  linarith

end
end Halfspace.Erasure.Wide

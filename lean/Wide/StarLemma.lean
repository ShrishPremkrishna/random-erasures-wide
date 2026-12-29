import Wide.StarPert
import Common.Lemma1

/-! # Lemma 7.3 for any multiplier and any deletion probability; the proofs are those of Common/Lemma1 -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p α : ℝ}

/-- A multiplier on `[0, 1]` whose integral formula gives a majorant of the absolute value. Only positive arguments matter. -/
structure Mult (m : ℝ → ℝ) : Prop where
  meas : Measurable m
  nn : ∀ s, 0 ≤ m s
  le : ∀ s, m s ≤ 1
  out : ∀ s, 1 ≤ s → m s = 0
  quad : ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → 1 - m s ≤ C * s ^ 2
  major : ∀ {T : ℝ}, 0 < T → ∀ y : ℝ, |y| ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * cos (t * y)) / t ^ 2

theorem Mult.scale_integrable {m : ℝ → ℝ} (hm : Mult m) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn (fun t => m (t / T) * g t) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t => |g t|) (Set.Ioc 0 T) := (hg.abs.continuousOn.integrableOn_Icc (a := 0) (b := T)).mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => m (t / T) * g t) (Set.Ioc 0 T) := by
    have hc := hm.meas
    refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by have := hg.measurable; fun_prop)) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.nn _)]; exact mul_le_of_le_one_left (abs_nonneg _) (hm.le _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le]
  refine h2.union ((integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi)
  rw [hm.out _ ((one_le_div hT).2 (le_of_lt ht)), zero_mul]

theorem mult_integrable {m : ℝ → ℝ} (hc : Measurable m) (nn : ∀ s, 0 ≤ m s) (le : ∀ s, m s ≤ 1) {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, 0 < s → 1 - m s ≤ C * s ^ 2)
    {T : ℝ} (hT : 0 < T) (y : ℝ) : IntegrableOn (fun t => (1 - m (t / T) * cos (t * y)) / t ^ 2) (Set.Ioi 0) := by
  set A := C / T ^ 2 + y ^ 2 / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (A + 2)).integrableOn) (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
  have ht : (0 : ℝ) < t := ht
  have t2 : 0 < t ^ 2 := by positivity
  have m0 := nn (t / T)
  have m1 := le (t / T)
  have c1 := cos_le_one (t * y)
  have c0 := neg_one_le_cos (t * y)
  have h1 := h (t / T) (by positivity)
  have h2 := one_sub_sq_div_two_le_cos (x := t * y)
  have h3 : m (t / T) * (1 - cos (t * y)) ≤ (t * y) ^ 2 / 2 := (mul_le_of_le_one_left (by linarith) m1).trans (by linarith)
  have h4 : 1 - m (t / T) * cos (t * y) ≤ A * t ^ 2 := by
    have : C * (t / T) ^ 2 + (t * y) ^ 2 / 2 = A * t ^ 2 := by rw [hA]; field_simp
    linarith
  have h5 : 0 ≤ 1 - m (t / T) * cos (t * y) := by nlinarith
  have h6 : 1 - m (t / T) * cos (t * y) ≤ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ t2, mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

theorem Mult.major_integrable {m : ℝ → ℝ} (hm : Mult m) {T : ℝ} (hT : 0 < T) (y : ℝ) : IntegrableOn (fun t => (1 - m (t / T) * cos (t * y)) / t ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hC, h⟩ := hm.quad
  exact mult_integrable hm.meas hm.nn hm.le hC h hT y

/-- The majorant mean. -/
def MA (m : ℝ → ℝ) (p : ℝ) (v : Fin n → ℝ) (T : ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * phi p v t) / t ^ 2

/-- The first order term `Λ`. -/
def LA (m : ℝ → ℝ) (p : ℝ) (v : Fin n → ℝ) (T : ℝ) (c : Finset (Fin n) → ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * (Sn p v c t / t)

theorem mean_integrableA {m : ℝ → ℝ} (hm : Mult m) {T : ℝ} (hT : 0 < T) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 - m (t / T) * phi p v t) / t ^ 2) (Set.Ioi 0) := by
  refine (EQ_integral (p := p) fun I x => hm.major_integrable hT (zq p v I x)).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), (1 - m (t / T) * cos (t * zq p v I x)) / t ^ 2 = 1 / t ^ 2 + -(m (t / T) / t ^ 2) * cos (t * zq p v I x) := fun I x => by ring
  rw [EQ_congr h, EQ_add, EQ_const, EQ_mul_left, ← phi_eq]; ring

theorem first_integrableA {m : ℝ → ℝ} (hm : Mult m) {T : ℝ} (hT : 0 < T) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) : IntegrableOn (fun t => m (t / T) * (Sn p v c t / t)) (Set.Ioi 0) := by
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), IntegrableOn (fun t => Po p c I x * (m (t / T) * (sin (t * zq p v I x) / t))) (Set.Ioi 0) := fun I x => by
    refine Integrable.const_mul ?_ _
    have hc := hm.meas
    refine (hm.scale_integrable hT (continuous_const (y := |zq p v I x|))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.nn _), abs_div, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_left ?_ (hm.nn _)
    rw [div_le_iff₀ ht]
    exact abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos ht, mul_comm])
  refine (EQ_integral (p := p) h).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), Po p c I x * (m (t / T) * (sin (t * zq p v I x) / t)) = m (t / T) / t * (Po p c I x * sin (t * zq p v I x)) := fun I x => by ring
  rw [EQ_congr h, EQ_mul_left, Sn]; ring

/-- Lemma 7.3, the mean of the perturbed absolute value from above. -/
theorem lemma1A {m : ℝ → ℝ} (hm : Mult m) (hα0 : 0 ≤ α) (hα : α < 1) (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g)
    (hJ : ∀ t, 0 < t → JA α p v c t ≤ g t) (δ : ℝ) :
    (EQ p fun I x => |zq p v I x + δ * Po p c I x|) ≤ MA m p v T + δ * LA m p v T c + δ ^ 2 * (1 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * g t) := by
  have hP : ∀ I x, Po p c I x = EI α fun R => Po p (keepA α c R) I x := fun I x => by
    simp only [Po]; rw [EI_sum]; exact sum_congr rfl fun S _ => by rw [EI_mul_right, EI_keepA hα]
  have s1 : ∀ I x, |zq p v I x + δ * Po p c I x| ≤ EI α fun R => |zq p v I x + δ * Po p (keepA α c R) I x| := fun I x => by
    have h1 : zq p v I x + δ * Po p c I x = EI α fun R => zq p v I x + δ * Po p (keepA α c R) I x := by
      rw [EI_add, EI_const, EI_mul_left, hP]
    rw [h1, abs_le]
    constructor
    · have := EI_mono (p := α) hα0 hα.le fun R => neg_abs_le (zq p v I x + δ * Po p (keepA α c R) I x)
      have h2 := EI_mul_left (p := α) (fun R => |zq p v I x + δ * Po p (keepA α c R) I x|) (-1)
      simp only [neg_mul, one_mul] at h2; linarith
    · exact EI_mono hα0 hα.le fun R => le_abs_self _
  refine (EQ_mono hp.le hp1 s1).trans ?_
  rw [EQ_EI_swap]
  have s2 : (EI α fun R => EQ p fun I x => |zq p v I x + δ * Po p (keepA α c R) I x|) ≤
      EI α fun R => EQ p fun I x => 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * cos (t * (zq p v I x + δ * Po p (keepA α c R) I x))) / t ^ 2 :=
    EI_mono hα0 hα.le fun R => EQ_mono hp.le hp1 fun I x => hm.major hT _
  refine s2.trans ?_
  have i1 := fun R : Finset (Fin n) => EQ_integral (p := p) fun I x => hm.major_integrable hT (zq p v I x + δ * Po p (keepA α c R) I x)
  have i2 := EI_integral (p := α) fun R => (i1 R).1
  rw [EI_congr fun R => (EQ_mul_left _ _).trans (by rw [(i1 R).2]), EI_mul_left, i2.2]
  have i3 := mean_integrableA (p := p) hm hT v
  have i4 := first_integrableA (p := p) hm hT v c
  have i5 : IntegrableOn (fun t => m (t / T) * g t) (Set.Ioi 0) := hm.scale_integrable hT hg
  have key := setIntegral_mono_on (μ := volume) i2.1 ((i3.add (i4.const_mul δ)).add (i5.const_mul (δ ^ 2 / 2))) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h1 := freqA hα0 hα hp hp1 v c δ t
    have h2 := hJ t ht
    set C := EI α fun R => EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keepA α c R) I x)) with hC
    have h3 : (EI α fun R => EQ p fun I x => (1 - m (t / T) * cos (t * (zq p v I x + δ * Po p (keepA α c R) I x))) / t ^ 2) = (1 - m (t / T) * C) / t ^ 2 := by
      have : ∀ R : Finset (Fin n), (EQ p fun I x => (1 - m (t / T) * cos (t * (zq p v I x + δ * Po p (keepA α c R) I x))) / t ^ 2) =
          1 / t ^ 2 - m (t / T) / t ^ 2 * EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keepA α c R) I x)) := fun R => by
        rw [← EQ_mul_left]; nth_rw 1 [← EQ_const (n := n) (p := p) (1 / t ^ 2)]; rw [← EQ_sub]; exact EQ_congr fun I x => by ring
      rw [EI_congr this, EI_sub, EI_const, EI_mul_left, ← hC]; ring
    rw [h3]
    simp only [Pi.add_apply]
    have h4 := hm.nn (t / T)
    have h5 : t ^ 2 * δ ^ 2 / 2 * JA α p v c t ≤ t ^ 2 * δ ^ 2 / 2 * g t := by gcongr
    have h6 := mul_le_mul_of_nonneg_left (show phi p v t - t * δ * Sn p v c t - t ^ 2 * δ ^ 2 / 2 * g t ≤ C by rw [Sn]; linarith) h4
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (by linarith : 1 - m (t / T) * C ≤ 1 - m (t / T) * (phi p v t - t * δ * Sn p v c t - t ^ 2 * δ ^ 2 / 2 * g t)) (le_of_eq ?_)
    field_simp; ring
  have e6 := integral_add (i3.add (i4.const_mul δ)) (i5.const_mul (δ ^ 2 / 2))
  have e7 := integral_add i3 (i4.const_mul δ)
  simp only [Pi.add_apply] at key e6 e7
  rw [e6, e7, integral_const_mul, integral_const_mul] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  refine h8.trans (le_of_eq ?_)
  rw [MA, LA]; ring

/-- Lemma 7.3. -/
theorem lemma2A {m : ℝ → ℝ} (hm : Mult m) (hα0 : 0 ≤ α) (hα : α < 1) (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ} (hG : Continuous G)
    (hJ : ∀ t, 0 < t → JA α p v c t ≤ G t) {J : ℝ} (hJ' : 1 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * G t ≤ J) (hc : ∑ S, c S ^ 2 ≤ 1)
    {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) {E0 : ℝ} (hE : 0 ≤ E0) (hJ0 : 0 ≤ J)
    (h0 : MA m p v T - (EQ p fun I x => |zq p v I x|) + capQ p g v ≤ E0) :
    ∑ S, c S * qc p g S - LA m p v T c ≤ 2 * √((J + 1 / 4) * E0) := by
  have e1 : (EQ p fun I x => g I x * Po p c I x) = ∑ S, c S * qc p g S := by
    rw [EQ_congr fun I x => by rw [Po, mul_sum], EQ_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [← EQ_YS dep, ← EQ_mul_left]; exact EQ_congr fun I x => by ring
  have main : ∀ δ, 0 < δ → δ * (∑ S, c S * qc p g S - LA m p v T c) ≤ E0 + δ ^ 2 * (J + 1 / 4) := fun δ hδ => by
    have h1 := EQ_mono hp.le hp1 fun I x => support (z := zq p v I x) (q := Po p c I x) (δ := δ) (hg I x)
    rw [EQ_mul_left, EQ_add, EQ_add, EQ_sub, EQ_mul_left, e1] at h1
    have h2 : (EQ p fun I x => Po p c I x ^ 2 / 4) = (∑ S, c S ^ 2) / 4 := by
      rw [← EQ_poly_sq hp, div_eq_mul_inv, mul_comm, ← EQ_mul_left]; exact EQ_congr fun I x => by simp only [Po]; ring
    rw [h2] at h1
    have h3 := lemma1A hm hα0 hα hp hp1 v c hT hG hJ δ
    have h4 : δ ^ 2 * (1 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * G t) ≤ δ ^ 2 * J := by gcongr
    have h5 : δ ^ 2 * ((∑ S, c S ^ 2) / 4) ≤ δ ^ 2 * (1 / 4) := by gcongr
    have h6 : capQ p g v = EQ p fun I x => (1 - g I x * Real.sign (zq p v I x)) * min |zq p v I x| 2 := rfl
    rw [h6] at h0
    linarith
  refine (le_two_sqrt (C := (J + 1 / 4) * E0) (by positivity) fun θ hθ => ?_)
  -- `δ = 1 / (θ (J + 1/4))`
  have hj : 0 < J + 1 / 4 := by linarith
  have h1 := main (1 / (θ * (J + 1 / 4))) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ * (J + 1 / 4))
  have e2 : θ * (J + 1 / 4) * (1 / (θ * (J + 1 / 4)) * (∑ S, c S * qc p g S - LA m p v T c)) = ∑ S, c S * qc p g S - LA m p v T c := by field_simp
  have e3 : θ * (J + 1 / 4) * (E0 + (1 / (θ * (J + 1 / 4))) ^ 2 * (J + 1 / 4)) = θ * ((J + 1 / 4) * E0) + 1 / θ := by field_simp
  rw [e2, e3] at h2; exact h2

end
end Halfspace.Erasure.Wide

import Common.Pert

/-! # The two perturbation lemmas -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem EI_integral {f : Finset (Fin n) → ℝ → ℝ} (h : ∀ I, IntegrableOn (f I) (Set.Ioi 0)) :
    IntegrableOn (fun t => EI p fun I => f I t) (Set.Ioi 0) ∧ (EI p fun I => ∫ t in Set.Ioi (0 : ℝ), f I t) = ∫ t in Set.Ioi (0 : ℝ), EI p fun I => f I t := by
  constructor
  · exact integrable_finsetSum _ fun I _ => (h I).const_mul _
  · simp only [EI]; rw [integral_finsetSum _ fun I _ => (h I).const_mul _]
    exact sum_congr rfl fun I _ => (integral_const_mul _ _).symm

theorem Ex_integral {f : Cube n → ℝ → ℝ} (h : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) :
    IntegrableOn (fun t => Ex fun x => f x t) (Set.Ioi 0) ∧ (Ex fun x => ∫ t in Set.Ioi (0 : ℝ), f x t) = ∫ t in Set.Ioi (0 : ℝ), Ex fun x => f x t := by
  constructor
  · exact (integrable_finsetSum _ fun x _ => h x).div_const _
  · simp only [Ex]; rw [integral_div, integral_finsetSum _ fun x _ => h x]

theorem EQ_integral {f : Finset (Fin n) → Cube n → ℝ → ℝ} (h : ∀ I x, IntegrableOn (f I x) (Set.Ioi 0)) :
    IntegrableOn (fun t => EQ p fun I x => f I x t) (Set.Ioi 0) ∧ (EQ p fun I x => ∫ t in Set.Ioi (0 : ℝ), f I x t) = ∫ t in Set.Ioi (0 : ℝ), EQ p fun I x => f I x t := by
  have h1 : ∀ I, _ := fun I => Ex_integral (h I)
  have h2 := EI_integral (p := p) fun I => (h1 I).1
  exact ⟨h2.1, by simp only [EQ]; rw [← h2.2]; exact EI_congr fun I => (h1 I).2⟩

theorem EQ_EI_swap (q : ℝ) (F : Finset (Fin n) → Finset (Fin n) → Cube n → ℝ) : (EQ p fun I x => EI q fun R => F R I x) = EI q fun R => EQ p (F R) := by
  have h : ∀ U : Finset (Fin n) → ℝ, EI q U = ∑ R, mu q R * U R := fun _ => rfl
  simp only [h, EQ_sum, EQ_mul_left]

/-- The majorant mean. -/
def M0 (p : ℝ) (v : Fin n → ℝ) (T : ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - psi (t / T) * phi p v t) / t ^ 2

/-- The mean of `P sin (t Z)`. -/
def Sn (p : ℝ) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (t : ℝ) : ℝ := EQ p fun I x => Po p c I x * sin (t * zq p v I x)

/-- The first order term `Λ`. -/
def La (p : ℝ) (v : Fin n → ℝ) (T : ℝ) (c : Finset (Fin n) → ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), psi (t / T) * (Sn p v c t / t)

theorem phi_eq (v : Fin n → ℝ) (t : ℝ) : phi p v t = EQ p fun I x => cos (t * zq p v I x) := by
  have h := EQ_coords (p := p) (fun j => t * v j) (fun β _ => cos β) (fun β s w => by simp only [cos_add, cos_sub]; ring) (W := fun _ _ => 0) univ fun i _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [sdiff_self, sum_empty, cos_zero, EQ_const, mul_one, bot_eq_empty] at h
  rw [phi, ← h]; exact EQ_congr fun I x => by
    rw [zq_eq, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring

theorem psi_scale_integrable {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun t => psi (t / T) * g t := by
  have hc := continuous_psi
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => ?_)
  rw [psi_out, zero_mul]
  by_contra h; push Not at h
  rw [abs_div, abs_of_pos hT, div_lt_one hT, abs_lt] at h
  exact ht ⟨h.1.le, h.2.le⟩

theorem mean_integrable {T : ℝ} (hT : 0 < T) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 - psi (t / T) * phi p v t) / t ^ 2) (Set.Ioi 0) := by
  refine (EQ_integral (p := p) fun I x => major_integrable hT (zq p v I x)).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), (1 - psi (t / T) * cos (t * zq p v I x)) / t ^ 2 = 1 / t ^ 2 + -(psi (t / T) / t ^ 2) * cos (t * zq p v I x) := fun I x => by ring
  rw [EQ_congr h, EQ_add, EQ_const, EQ_mul_left, ← phi_eq]; ring

theorem first_integrable {T : ℝ} (hT : 0 < T) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) : IntegrableOn (fun t => psi (t / T) * (Sn p v c t / t)) (Set.Ioi 0) := by
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), IntegrableOn (fun t => Po p c I x * (psi (t / T) * (sin (t * zq p v I x) / t))) (Set.Ioi 0) := fun I x => by
    refine Integrable.const_mul ?_ _
    have hc := continuous_psi
    refine (psi_scale_integrable hT (continuous_const (y := |zq p v I x|))).integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psi_nonneg _), abs_div, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_left ?_ (psi_nonneg _)
    rw [div_le_iff₀ ht]
    exact abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos ht, mul_comm])
  refine (EQ_integral (p := p) h).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  have h : ∀ (I : Finset (Fin n)) (x : Cube n), Po p c I x * (psi (t / T) * (sin (t * zq p v I x) / t)) = psi (t / T) / t * (Po p c I x * sin (t * zq p v I x)) := fun I x => by ring
  rw [EQ_congr h, EQ_mul_left, Sn]; ring

/-- The mean of the perturbed absolute value from above. -/
theorem lemma1 (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g)
    (hJ : ∀ t, 0 < t → Jc p v c t ≤ g t) (δ : ℝ) :
    (EQ p fun I x => |zq p v I x + δ * Po p c I x|) ≤ M0 p v T + δ * La p v T c + δ ^ 2 * (1 / π * ∫ t in Set.Ioi (0 : ℝ), psi (t / T) * g t) := by
  have hP : ∀ I x, Po p c I x = EI (1 / 4) fun R => Po p (keep c R) I x := fun I x => by
    simp only [Po]; rw [EI_sum]; exact sum_congr rfl fun S _ => by rw [EI_mul_right, EI_keep]
  have s1 : ∀ I x, |zq p v I x + δ * Po p c I x| ≤ EI (1 / 4) fun R => |zq p v I x + δ * Po p (keep c R) I x| := fun I x => by
    have h1 : zq p v I x + δ * Po p c I x = EI (1 / 4) fun R => zq p v I x + δ * Po p (keep c R) I x := by
      rw [EI_add, EI_const, EI_mul_left, hP]
    rw [h1, abs_le]
    constructor
    · have := EI_mono (p := 1 / 4) (by norm_num) (by norm_num) fun R => neg_abs_le (zq p v I x + δ * Po p (keep c R) I x)
      have h2 := EI_mul_left (p := 1 / 4) (fun R => |zq p v I x + δ * Po p (keep c R) I x|) (-1)
      simp only [neg_mul, one_mul] at h2; linarith
    · exact EI_mono (by norm_num) (by norm_num) fun R => le_abs_self _
  refine (EQ_mono hp.le hp1 s1).trans ?_
  rw [EQ_EI_swap]
  have s2 : (EI (1 / 4) fun R => EQ p fun I x => |zq p v I x + δ * Po p (keep c R) I x|) ≤
      EI (1 / 4) fun R => EQ p fun I x => 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - psi (t / T) * cos (t * (zq p v I x + δ * Po p (keep c R) I x))) / t ^ 2 :=
    EI_mono (by norm_num) (by norm_num) fun R => EQ_mono hp.le hp1 fun I x => major hT _
  refine s2.trans ?_
  have i1 := fun R : Finset (Fin n) => EQ_integral (p := p) fun I x => major_integrable hT (zq p v I x + δ * Po p (keep c R) I x)
  have i2 := EI_integral (p := 1 / 4) fun R => (i1 R).1
  rw [EI_congr fun R => (EQ_mul_left _ _).trans (by rw [(i1 R).2]), EI_mul_left, i2.2]
  have i3 := mean_integrable (p := p) hT v
  have i4 := first_integrable (p := p) hT v c
  have i5 : IntegrableOn (fun t => psi (t / T) * g t) (Set.Ioi 0) := (psi_scale_integrable hT hg).integrableOn
  have key := setIntegral_mono_on (μ := volume) i2.1 ((i3.add (i4.const_mul δ)).add (i5.const_mul (δ ^ 2 / 2))) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h1 := freq hp hp1 v c δ t
    have h2 := hJ t ht
    set C := EI (1 / 4) fun R => EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keep c R) I x)) with hC
    have h3 : (EI (1 / 4) fun R => EQ p fun I x => (1 - psi (t / T) * cos (t * (zq p v I x + δ * Po p (keep c R) I x))) / t ^ 2) = (1 - psi (t / T) * C) / t ^ 2 := by
      have : ∀ R : Finset (Fin n), (EQ p fun I x => (1 - psi (t / T) * cos (t * (zq p v I x + δ * Po p (keep c R) I x))) / t ^ 2) =
          1 / t ^ 2 - psi (t / T) / t ^ 2 * EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keep c R) I x)) := fun R => by
        rw [← EQ_mul_left]; nth_rw 1 [← EQ_const (n := n) (p := p) (1 / t ^ 2)]; rw [← EQ_sub]; exact EQ_congr fun I x => by ring
      rw [EI_congr this, EI_sub, EI_const, EI_mul_left, ← hC]; ring
    rw [h3]
    simp only [Pi.add_apply]
    have h4 := psi_nonneg (t / T)
    have h5 : t ^ 2 * δ ^ 2 / 2 * Jc p v c t ≤ t ^ 2 * δ ^ 2 / 2 * g t := by gcongr
    have h6 := mul_le_mul_of_nonneg_left (show phi p v t - t * δ * Sn p v c t - t ^ 2 * δ ^ 2 / 2 * g t ≤ C by rw [Sn]; linarith) h4
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (by linarith : 1 - psi (t / T) * C ≤ 1 - psi (t / T) * (phi p v t - t * δ * Sn p v c t - t ^ 2 * δ ^ 2 / 2 * g t)) (le_of_eq ?_)
    field_simp; ring
  have e6 := integral_add (i3.add (i4.const_mul δ)) (i5.const_mul (δ ^ 2 / 2))
  have e7 := integral_add i3 (i4.const_mul δ)
  simp only [Pi.add_apply] at key e6 e7
  rw [e6, e7, integral_const_mul, integral_const_mul] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  refine h8.trans (le_of_eq ?_)
  rw [M0, La]; ring

/-- The support line. -/
theorem support {g z q δ : ℝ} (hg : |g| ≤ 1) : δ * (g * q) ≤ |z + δ * q| - |z| + (1 - g * Real.sign z) * min |z| 2 + δ ^ 2 * (q ^ 2 / 4) := by
  have h := abs_le.1 hg
  have h1 : g * (z + δ * q) ≤ |z + δ * q| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hg)
  have hq : 0 ≤ (δ * q) ^ 2 := sq_nonneg _
  rcases le_total |z| 2 with hz | hz
  · rw [min_eq_left hz]
    have : (1 - g * Real.sign z) * |z| = |z| - g * z := by
      rcases lt_trichotomy z 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [h]; simp
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [this]; linarith
  · rw [min_eq_right hz]
    have a1 := neg_abs_le (z + δ * q)
    have a2 := le_abs_self (z + δ * q)
    have sq1 := sq_nonneg (δ * q - 4)
    have sq2 := sq_nonneg (δ * q + 4)
    -- `(1 - g) (δ q)` against `2 (1 - g)` and the square
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hz ⊢
      rw [Real.sign_of_pos (by linarith)]
      have k : (1 - g) * (-(δ * q) - 2) ≤ (δ * q) ^ 2 / 4 := by
        rcases le_total (-(δ * q) - 2) 0 with h' | h'
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h').trans (by positivity)
        · exact (mul_le_mul_of_nonneg_right (by linarith : 1 - g ≤ 2) h').trans (by linarith)
      linarith
    · rw [abs_of_nonpos h0] at hz ⊢
      rw [Real.sign_of_neg (by linarith)]
      have k : (1 + g) * (δ * q - 2) ≤ (δ * q) ^ 2 / 4 := by
        rcases le_total (δ * q - 2) 0 with h' | h'
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h').trans (by positivity)
        · exact (mul_le_mul_of_nonneg_right (by linarith : 1 + g ≤ 2) h').trans (by linarith)
      linarith

/-- The test: the two bounds together. -/
theorem lemma2 (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ} (hG : Continuous G)
    (hJ : ∀ t, 0 < t → Jc p v c t ≤ G t) {J : ℝ} (hJ' : 1 / π * ∫ t in Set.Ioi (0 : ℝ), psi (t / T) * G t ≤ J) (hc : ∑ S, c S ^ 2 ≤ 1)
    {g : Finset (Fin n) → Cube n → ℝ} (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) {E0 : ℝ} (hE : 0 ≤ E0) (hJ0 : 0 ≤ J)
    (h0 : M0 p v T - (EQ p fun I x => |zq p v I x|) + capQ p g v ≤ E0) :
    ∑ S, c S * qc p g S - La p v T c ≤ 2 * √((J + 1 / 4) * E0) := by
  have e1 : (EQ p fun I x => g I x * Po p c I x) = ∑ S, c S * qc p g S := by
    rw [EQ_congr fun I x => by rw [Po, mul_sum], EQ_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [← EQ_YS dep, ← EQ_mul_left]; exact EQ_congr fun I x => by ring
  have main : ∀ δ, 0 < δ → δ * (∑ S, c S * qc p g S - La p v T c) ≤ E0 + δ ^ 2 * (J + 1 / 4) := fun δ hδ => by
    have h1 := EQ_mono hp.le hp1 fun I x => support (z := zq p v I x) (q := Po p c I x) (δ := δ) (hg I x)
    rw [EQ_mul_left, EQ_add, EQ_add, EQ_sub, EQ_mul_left, e1] at h1
    have h2 : (EQ p fun I x => Po p c I x ^ 2 / 4) = (∑ S, c S ^ 2) / 4 := by
      rw [← EQ_poly_sq hp, div_eq_mul_inv, mul_comm, ← EQ_mul_left]; exact EQ_congr fun I x => by simp only [Po]; ring
    rw [h2] at h1
    have h3 := lemma1 hp hp1 v c hT hG hJ δ
    have h4 : δ ^ 2 * (1 / π * ∫ t in Set.Ioi (0 : ℝ), psi (t / T) * G t) ≤ δ ^ 2 * J := by gcongr
    have h5 : δ ^ 2 * ((∑ S, c S ^ 2) / 4) ≤ δ ^ 2 * (1 / 4) := by gcongr
    have h6 : capQ p g v = EQ p fun I x => (1 - g I x * Real.sign (zq p v I x)) * min |zq p v I x| 2 := rfl
    rw [h6] at h0
    linarith
  refine (le_two_sqrt (C := (J + 1 / 4) * E0) (by positivity) fun θ hθ => ?_)
  -- `δ = 1 / (θ (J + 1/4))`
  have hj : 0 < J + 1 / 4 := by linarith
  have h1 := main (1 / (θ * (J + 1 / 4))) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ * (J + 1 / 4))
  have e2 : θ * (J + 1 / 4) * (1 / (θ * (J + 1 / 4)) * (∑ S, c S * qc p g S - La p v T c)) = ∑ S, c S * qc p g S - La p v T c := by field_simp
  have e3 : θ * (J + 1 / 4) * (E0 + (1 / (θ * (J + 1 / 4))) ^ 2 * (J + 1 / 4)) = θ * ((J + 1 / 4) * E0) + 1 / θ := by field_simp
  rw [e2, e3] at h2; exact h2

end
end Halfspace.Erasure.OP

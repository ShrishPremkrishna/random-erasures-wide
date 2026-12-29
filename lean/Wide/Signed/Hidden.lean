import Wide.Signed.Replace
import Wide.Interfaces
import Common.Assembly

/-! # Averaging the hidden signs, and the sign in place of the predictor (Section 6) -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- The factor of the hidden signs. -/
def wI (v : Fin n → ℝ) (I : Finset (Fin n)) (t : ℝ) : ℝ := ∏ i ∈ univ \ I, cos (t * v i)

/-- `sin (t V) / t`, continuous at zero. -/
def sc (V t : ℝ) : ℝ := V * sinc (t * V)

theorem continuous_sc (V : ℝ) : Continuous (sc V) := by have := continuous_sinc; unfold sc; fun_prop

theorem sc_eq (V : ℝ) {t : ℝ} (ht : 0 < t) : sc V t = sin (t * V) / t := by
  rcases eq_or_ne V 0 with h | h
  · simp [sc, h]
  · rw [sc, sinc_of_ne_zero (mul_ne_zero ht.ne' h)]; field_simp

theorem continuous_wI (v : Fin n → ℝ) (I : Finset (Fin n)) : Continuous (wI v I) := by unfold wI; fun_prop

theorem hidden_sin {F : Cube n → ℝ} (R : Finset (Fin n)) (hF : ∀ i ∈ R, ∀ x, F (fl i x) = F x) (c : Fin n → ℝ) :
    (Ex fun x => F x * sin (lin c x)) = (∏ i ∈ R, cos (c i)) * Ex fun x => F x * sin (lin (restr c (univ \ R)) x) := by
  induction R using Finset.induction_on with
  | empty =>
    have : restr c univ = c := by funext i; simp [restr]
    simp [this]
  | insert i R hi ih =>
    rw [ih fun j hj => hF j (mem_insert_of_mem hj), prod_insert hi, mul_comm (cos (c i)), mul_assoc]
    congr 1
    set y : Cube n → ℝ := fun x => lin (restr c (univ \ insert i R)) x with hy
    have e : ∀ x, lin (restr c (univ \ R)) x = c i * sg (x i) + y x := fun x => by
      simp only [hy, lin]
      rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => restr c (univ \ insert i R) j * sg (x j)) (mem_univ i)]
      have h1 : restr c (univ \ R) i = c i := by simp [restr, hi]
      have h2 : restr c (univ \ insert i R) i = 0 := by simp [restr]
      rw [h1, h2, zero_mul, zero_add]; congr 1
      refine sum_congr rfl fun j hj => ?_
      have := (mem_erase.1 hj).1
      simp [restr, this]
    have hy1 : ∀ x, y (fl i x) = y x := fun x => by simp only [hy]; rw [lin_fl]; simp [restr]
    have h2 := Ex_equiv (fl i) fun x => F x * sin (lin (restr c (univ \ R)) x)
    have h3 : 2 * (Ex fun x => F x * sin (lin (restr c (univ \ R)) x)) = 2 * (cos (c i) * Ex fun x => F x * sin (y x)) := by
      rw [two_mul]; nth_rw 1 [← h2]
      rw [← Ex_add, ← mul_assoc, ← Ex_mul_left]
      refine Ex_congr fun x => ?_
      rw [hF i (mem_insert_self i R), e, e, hy1, sg_fl, ite_eq_left rfl, mul_neg, sin_add, sin_add, sin_neg, cos_neg]
      have : cos (c i * sg (x i)) = cos (c i) := by rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [sg, h]
      rw [this]; ring
    linarith

theorem dep_fl {I : Finset (Fin n)} {f : Cube n → ℝ} (h : Dep I f) {i : Fin n} (hi : i ∉ I) (x : Cube n) : f (fl i x) = f x :=
  h _ _ fun j hj => by have : j ≠ i := ne_of_mem_of_not_mem hj hi; simp [fl, this]

/-- One mask: the hidden signs average to the product of cosines. -/
theorem hidden {I : Finset (Fin n)} {f : Cube n → ℝ} (h : Dep I f) (t : ℝ) :
    (Ex fun x => f x * sin (t * lin v x)) = wI v I t * Ex fun x => f x * sin (t * lin (restr v I) x) := by
  have h1 := hidden_sin (univ \ I) (fun i hi x => dep_fl h (mem_sdiff.1 hi).2 x) (fun i => t * v i)
  have e1 : ∀ x, lin (fun i => t * v i) x = t * lin v x := fun x => by rw [lin, lin, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, lin (restr (fun i => t * v i) (univ \ (univ \ I))) x = t * lin (restr v I) x := fun x => by
    rw [lin, lin, mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [restr, mem_sdiff, mem_univ, true_and, not_not]; split_ifs <;> ring
  simp only [e1, e2] at h1; exact h1

theorem EI_ii {U : Finset (Fin n) → ℝ → ℝ} (h : ∀ I, Continuous (U I)) (a b : ℝ) :
    (Continuous fun t => EI p fun I => U I t) ∧ (EI p fun I => ∫ t in a..b, U I t) = ∫ t in a..b, EI p fun I => U I t := by
  have hc : ∀ I, Continuous fun t => mu p I * U I t := fun I => by have := h I; fun_prop
  constructor
  · unfold EI; exact continuous_finsetSum univ fun I _ => hc I
  · have h1 := intervalIntegral.integral_finsetSum (μ := volume) (s := univ) (a := a) (b := b) (f := fun I t => mu p I * U I t) fun I _ => (hc I).intervalIntegrable a b
    unfold EI
    rw [h1]; exact sum_congr rfl fun I _ => (intervalIntegral.integral_const_mul _ _).symm

theorem Ex_ii {f : Cube n → ℝ → ℝ} (h : ∀ x, Continuous (f x)) (a b : ℝ) :
    (Continuous fun t => Ex fun x => f x t) ∧ (Ex fun x => ∫ t in a..b, f x t) = ∫ t in a..b, Ex fun x => f x t := by
  constructor
  · unfold Ex; exact (continuous_finsetSum univ fun x _ => h x).div_const _
  · have h1 := intervalIntegral.integral_finsetSum (μ := volume) (s := univ) (a := a) (b := b) (f := f) fun x _ => (h x).intervalIntegrable a b
    unfold Ex
    rw [intervalIntegral.integral_div, h1]

theorem EQ_continuous {f : Finset (Fin n) → Cube n → ℝ → ℝ} (h : ∀ I x, Continuous (f I x)) : Continuous fun t => EQ p fun I x => f I x t :=
  (EI_ii (p := p) (U := fun I t => Ex fun x => f I x t) (fun I => (Ex_ii (h I) 0 0).1) 0 0).1

/-- Finite means and integrals. -/
theorem EQ_ii {f : Finset (Fin n) → Cube n → ℝ → ℝ} {a b : ℝ} (h : ∀ I x, Continuous (f I x)) :
    (EQ p fun I x => ∫ t in a..b, f I x t) = ∫ t in a..b, EQ p fun I x => f I x t := by
  have h1 := (EI_ii (p := p) (U := fun I t => Ex fun x => f I x t) (fun I => (Ex_ii (h I) 0 0).1) a b).2
  exact (EI_congr fun I => (Ex_ii (h I) a b).2).trans h1

/-- The signed integrand after averaging the hidden signs. -/
def Sg (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := EQ p fun I x => g I x * (wI v I t * sc (lin (restr v I) x) t)

theorem continuous_sc_comp (v : Fin n → ℝ) (I : Finset (Fin n)) (c V : ℝ) : Continuous fun t => c * (wI v I t * sc V t) := by
  have h1 := continuous_wI v I; have h2 := continuous_sc V; fun_prop

theorem continuous_Sg (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) : Continuous (Sg p g v) :=
  EQ_continuous (f := fun I x t => g I x * (wI v I t * sc (lin (restr v I) x) t)) fun I x => continuous_sc_comp v I (g I x) _

theorem sL_mean {g : Finset (Fin n) → Cube n → ℝ} (dep : ∀ I, Dep I (g I)) {L : ℝ} (hL : 0 ≤ L) :
    (EQ p fun I x => g I x * sL L (lin v x)) = 2 / π * ∫ t in (0 : ℝ)..L, Sg p g v t := by
  have e1 : ∀ u : ℝ, ∫ t in (0 : ℝ)..L, sin (t * u) / t = ∫ t in (0 : ℝ)..L, sc u t := fun u =>
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by rw [Set.uIoc_of_le hL] at ht; exact (sc_eq u ht.1).symm)
  have e2 : (EQ p fun I x => g I x * sL L (lin v x)) = 2 / π * EQ p fun I x => ∫ t in (0 : ℝ)..L, g I x * sc (lin v x) t := by
    rw [← EQ_mul_left]; refine EQ_congr fun I x => ?_
    rw [sL, e1, intervalIntegral.integral_const_mul]; ring
  rw [e2, EQ_ii (f := fun I x t => g I x * sc (lin v x) t) fun I x => by have := continuous_sc (lin v x); fun_prop]
  refine congrArg (fun J => 2 / π * J) ?_
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le hL] at ht
  unfold Sg EQ
  refine EI_congr fun I => ?_
  have h := hidden (v := v) (dep I) t
  have e3 : (Ex fun x => g I x * sc (lin v x) t) = (Ex fun x => g I x * sin (t * lin v x)) / t := by
    rw [← Ex_div]; exact Ex_congr fun x => by rw [sc_eq _ ht.1]; ring
  have e4 : (Ex fun x => g I x * (wI v I t * sc (lin (restr v I) x) t)) = wI v I t * (Ex fun x => g I x * sin (t * lin (restr v I) x)) / t := by
    rw [← Ex_mul_left, ← Ex_div]; exact Ex_congr fun x => by rw [sc_eq _ ht.1]; ring
  rw [e3, e4, h]

/-! ## The weight -/

section weight
variable {t0 : ℝ} (h0 : ∀ i, 0 ≤ v i) (ht0 : ∀ i, t0 * v i ≤ 1.5)
include h0 ht0

theorem ang {t : ℝ} (ht : t ∈ Set.Icc 0 t0) (i : Fin n) : 0 ≤ t * v i ∧ t * v i ≤ 1.5 := ⟨mul_nonneg ht.1 (h0 i), (mul_le_mul_of_nonneg_right ht.2 (h0 i)).trans (ht0 i)⟩

theorem ang_cos {t : ℝ} (ht : t ∈ Set.Icc 0 t0) (i : Fin n) : 0.07 ≤ cos (t * v i) := by
  obtain ⟨a, b⟩ := ang h0 ht0 ht i
  have h1 := cos_low6 1.5
  have h2 := cos_le_cos_of_nonneg_of_le_pi a (by linarith [pi_gt_three]) b
  norm_num at h1 ⊢; linarith

theorem wI_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 t0) (I : Finset (Fin n)) : 0 ≤ wI v I t := prod_nonneg fun i _ => by linarith [ang_cos h0 ht0 ht i]

theorem wI_deriv (I : Finset (Fin n)) : ∃ w' : ℝ → ℝ, Continuous w' ∧ (∀ t, HasDerivAt (wI v I) (w' t) t) ∧ ∀ t ∈ Set.Icc 0 t0, w' t ≤ 0 := by
  refine ⟨fun t => ∑ i ∈ univ \ I, (∏ j ∈ (univ \ I).erase i, cos (t * v j)) * (-sin (t * v i) * v i), by fun_prop, fun t => ?_, fun t ht => ?_⟩
  · have h := HasDerivAt.fun_finsetProd (u := univ \ I) (f := fun i t => cos (t * v i)) (f' := fun i => -sin (t * v i) * v i) (x := t) fun i _ => by
      simpa using ((hasDerivAt_id t).mul_const (v i)).cos
    simp only [smul_eq_mul] at h
    exact h
  · refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun j _ => by linarith [ang_cos h0 ht0 ht j]) ?_
    obtain ⟨a, b⟩ := ang h0 ht0 ht i
    have := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi a (by linarith [pi_gt_three])) (h0 i)
    linarith

/-- The weight up to 2.5. -/
theorem wI_mass (hv : ∑ i, v i ^ 2 = 1) (h5 : 5 ≤ t0) (hB : B4 v ≤ 0.09) (I : Finset (Fin n)) : 1.1 ≤ ∫ t in (0 : ℝ)..2.5, wI v I t := by
  have low : ∀ t ∈ Set.Icc (0 : ℝ) 2.5, 1 * Mo 0 t - 0.015 * Mo 4 t ≤ wI v I t := fun t ht => by
    have ht' : t ∈ Set.Icc 0 t0 := ⟨ht.1, by linarith [ht.2]⟩
    have h1 : ∏ i, cos (t * v i) ≤ wI v I t := by
      rw [wI, ← prod_sdiff (subset_univ I) (f := fun i => cos (t * v i))]
      refine mul_le_of_le_one_right (prod_nonneg fun i _ => by linarith [ang_cos h0 ht0 ht' i]) ?_
      exact (prod_le_prod₀ (fun i _ => by linarith [ang_cos h0 ht0 ht' i]) fun i _ => cos_le_one _).trans_eq prod_const_one
    refine le_trans ?_ h1
    have h2 : ∏ i, exp (-(t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 6) ≤ ∏ i, cos (t * v i) := prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => cos_ge_quartic (by
      obtain ⟨a, b⟩ := ang h0 ht0 ht' i
      rw [abs_of_nonneg a]
      have : t0 * v i * t ≤ 1.5 * 2.5 := mul_le_mul (ht0 i) ht.2 ht.1 (by norm_num)
      nlinarith)
    refine le_trans ?_ h2
    have e : ∏ i, exp (-(t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 6) = exp (-t ^ 2 / 2) * exp (-(B4 v * t ^ 4 / 6)) := by
      rw [← exp_sum, ← exp_add]; congr 1
      rw [sum_sub_distrib, sub_eq_add_neg]; congr 1
      · rw [show -t ^ 2 / 2 = -t ^ 2 / 2 * ∑ i, v i ^ 2 by rw [hv, mul_one], mul_sum]; exact sum_congr rfl fun i _ => by ring
      · rw [B4, sum_mul, sum_div]; congr 1; exact sum_congr rfl fun i _ => by ring
    rw [e]
    have h3 := add_one_le_exp (-(B4 v * t ^ 4 / 6))
    have h4 : B4 v * t ^ 4 ≤ 0.09 * t ^ 4 := by gcongr
    have h5 : 1 - 0.015 * t ^ 4 ≤ exp (-(B4 v * t ^ 4 / 6)) := by linarith
    have := mul_le_mul_of_nonneg_left h5 (exp_pos (-t ^ 2 / 2)).le
    refine le_trans (le_of_eq ?_) this; simp only [Mo]; ring
  have cM : Continuous fun t => 1 * Mo 0 t - 0.015 * Mo 4 t := by unfold Mo; fun_prop
  refine le_trans ?_ (intervalIntegral.integral_mono_on (by norm_num) (cM.intervalIntegrable _ _) ((continuous_wI v I).intervalIntegrable _ _) low)
  have hI := (Mo0.mul 1).sub (Mo4.mul 0.015)
  have h7 : ∫ t in Set.Ioi (0 : ℝ), (1 * Mo 0 t - 0.015 * Mo 4 t) = (∫ t in (0 : ℝ)..2.5, (1 * Mo 0 t - 0.015 * Mo 4 t)) + ∫ t in Set.Ioi (2.5 : ℝ), (1 * Mo 0 t - 0.015 * Mo 4 t) :=
    (intervalIntegral.integral_interval_add_Ioi hI.1 (hI.1.mono_set (Set.Ioi_subset_Ioi (by norm_num)))).symm
  have h8 : ∫ t in Set.Ioi (2.5 : ℝ), (1 * Mo 0 t - 0.015 * Mo 4 t) ≤ TI 0 (1 / 2) 2.5 := by
    refine setIntegral_mono_on (hI.1.mono_set (Set.Ioi_subset_Ioi (by norm_num))) (TI_integrable 0 (by norm_num)) measurableSet_Ioi fun t _ => ?_
    have : 0 ≤ Mo 4 t := by unfold Mo; positivity
    have e : Mo 0 t = t ^ 0 * exp (-(1 / 2 * t ^ 2)) := by rw [Mo]; congr 2; ring
    rw [← e]; linarith
  have h9 : TI 0 (1 / 2) 2.5 ≤ 0.03 := by
    have h10 := TI_succ 0 (c := 1 / 2) (L := 2.5) (by norm_num) (by norm_num)
    rw [TI_one (by norm_num)] at h10
    have h11 : exp (-(1 / 2 * (2.5 : ℝ) ^ 2)) ≤ 0.06 := exp_neg_le 16 (x := 3.125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h10.trans ?_
    rw [div_div, div_le_iff₀ (by norm_num)]; norm_num at h11 ⊢; linarith
  have h12 : 1.2533 ≤ √(π / 2) := le_sqrt_of_sq_le (by have := pi_gt_d6; norm_num at this ⊢; linarith)
  rw [hI.2] at h7
  norm_num at h7 h8 h9 h12 ⊢; linarith

end weight
end
end Halfspace.Erasure.Wide

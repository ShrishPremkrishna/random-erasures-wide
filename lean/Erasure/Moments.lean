import Erasure.Mask
import Erasure.Walsh

/-! # The masked vectors and their moments (Lemma 5.1) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- `M ^ 2`, the squared length of `v_I`. -/
def msq (v : Fin n → ℝ) (I : Finset (Fin n)) : ℝ := ∑ i ∈ I, v i ^ 2

/-- `u = M / √p`. -/
def uu (p : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) : ℝ := √(msq v I / p)

/-- `w_I = v_I / M`, zero when `M = 0`. -/
def dirn (v : Fin n → ℝ) (I : Finset (Fin n)) : Fin n → ℝ := fun i => restr v I i / √(msq v I)

theorem msq_nonneg (v : Fin n → ℝ) (I : Finset (Fin n)) : 0 ≤ msq v I := sum_nonneg fun _ _ => sq_nonneg _

theorem uu_nonneg (p : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) : 0 ≤ uu p v I := sqrt_nonneg _

theorem uu_sq (hp : 0 < p) (v : Fin n → ℝ) (I : Finset (Fin n)) : uu p v I ^ 2 = msq v I / p :=
  sq_sqrt (div_nonneg (msq_nonneg v I) hp.le)

theorem msq_le (hv : ∑ i, v i ^ 2 = 1) (I : Finset (Fin n)) : msq v I ≤ 1 := by
  rw [← hv]; exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

theorem sqrt_msq (hp : 0 < p) (v : Fin n → ℝ) (I : Finset (Fin n)) : √(msq v I) = √p * uu p v I := by
  rw [uu, ← sqrt_mul hp.le, mul_div_cancel₀ _ hp.ne']

theorem sum_restr (v : Fin n → ℝ) (I : Finset (Fin n)) {k : ℕ} (hk : k ≠ 0) : ∑ i, restr v I i ^ k = ∑ i ∈ I, v i ^ k := by
  simp [restr, ite_pow, zero_pow hk]

theorem dirn_unit {I : Finset (Fin n)} (h : 0 < msq v I) : ∑ i, dirn v I i ^ 2 = 1 := by
  simp only [dirn, div_pow, ← sum_div, sq_sqrt h.le]
  rw [sum_restr v I two_ne_zero]; exact div_self h.ne'

theorem dirn_zero {I : Finset (Fin n)} (h : msq v I = 0) : dirn v I = 0 := by
  funext i; simp [dirn, h]

theorem dirn_le (v : Fin n → ℝ) (I : Finset (Fin n)) : ∑ i, dirn v I i ^ 2 ≤ 1 := by
  rcases (msq_nonneg v I).eq_or_lt with h | h
  · rw [dirn_zero h.symm]; simp
  · exact (dirn_unit h).le

theorem restr_eq (v : Fin n → ℝ) (I : Finset (Fin n)) : restr v I = fun i => √(msq v I) * dirn v I i := by
  funext i
  rcases (msq_nonneg v I).eq_or_lt with h | h
  · rw [← h, sqrt_zero, zero_mul, restr]
    split_ifs with hi
    · have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 h.symm i hi
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · rfl
  · rw [dirn, mul_div_cancel₀ _ (sqrt_pos.2 h).ne']

theorem lin_mul (t : ℝ) (v : Fin n → ℝ) (x : Cube n) : lin (fun i => t * v i) x = t * lin v x := by
  simp only [lin, mul_sum, mul_assoc]

theorem lin_restr (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : lin (restr v I) x = √(msq v I) * lin (dirn v I) x := by
  rw [restr_eq, lin_mul]

theorem B4_le {w : Fin n → ℝ} (h : ∑ i, w i ^ 2 ≤ 1) : B4 w ≤ 1 := by
  refine le_trans (sum_le_sum fun i _ => ?_) h
  have : w i ^ 2 ≤ 1 := (single_le_sum (fun i _ => sq_nonneg (w i)) (mem_univ i)).trans h
  nlinarith [sq_nonneg (w i)]

theorem B4_nn (w : Fin n → ℝ) : 0 ≤ B4 w := sum_nonneg fun i _ => by positivity

theorem uu_B (hp : 0 < p) (v : Fin n → ℝ) (I : Finset (Fin n)) : (uu p v I ^ 2) ^ 2 * B4 (dirn v I) = (∑ i ∈ I, v i ^ 4) / p ^ 2 := by
  rw [uu_sq hp]
  have h : ∑ i ∈ I, v i ^ 4 = msq v I ^ 2 * B4 (dirn v I) := by
    rw [← sum_restr v I four_ne_zero, restr_eq, B4, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : √(msq v I) ^ 4 = msq v I ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (msq_nonneg v I)]
    rw [mul_pow, this]
  rw [h]; ring

/-- The mean of a sum over the mask. -/
theorem EI_sum_mem (p : ℝ) (c : Fin n → ℝ) : EI p (fun I => ∑ i ∈ I, c i) = p * ∑ i, c i := by
  have e : ∀ I : Finset (Fin n), ∑ i ∈ I, c i = ∑ i, c i * ctr p i I + p * ∑ i, c i := fun I => by
    simp only [ctr, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, ← sum_mul]; ring
  rw [EI_congr e, EI_add, EI_sum, EI_const]
  simp only [EI_mul_left, EI_ctr, mul_zero, sum_const_zero, zero_add]

theorem EI_uu_sq (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => uu p v I ^ 2) = 1 := by
  simp only [uu_sq hp, msq]; rw [EI_div, EI_sum_mem, hv]; field_simp

theorem EI_uu_B (hp : 0 < p) (v : Fin n → ℝ) : EI p (fun I => (uu p v I ^ 2) ^ 2 * B4 (dirn v I)) = B4 v / p := by
  simp only [uu_B hp]; rw [EI_div, EI_sum_mem, B4]; field_simp

/-- The second moment of `u ^ 2 - 1` after the coordinates in `S` have been added to the mask. -/
theorem EI_union_sq (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (S : Finset (Fin n)) :
    EI p (fun I => (uu p v (I ∪ S) ^ 2 - 1) ^ 2) ≤ B4 v / p + (msq v S / p) ^ 2 := by
  set c : Fin n → ℝ := fun i => if i ∈ S then 0 else v i ^ 2 / p with hc
  have e : ∀ I : Finset (Fin n), (uu p v (I ∪ S) ^ 2 - 1) ^ 2 = ((1 - p) * (msq v S / p) + ∑ i, c i * ctr p i I) ^ 2 := fun I => by
    congr 1
    have h1 : msq v (I ∪ S) = ∑ i, if i ∈ I ∪ S then v i ^ 2 else 0 := by rw [msq, sum_ite_mem, univ_inter]
    have h2 : msq v S = ∑ i, if i ∈ S then v i ^ 2 else 0 := by rw [msq, sum_ite_mem, univ_inter]
    rw [uu_sq hp, h1, h2]
    conv_lhs => rw [← hv]
    rw [sum_div, sum_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hI : i ∈ I <;> simp [hc, ctr, hS, hI] <;> field_simp
  rw [EI_congr e, EI_affine_sq]
  have h1 : p * (1 - p) * ∑ i, c i ^ 2 ≤ B4 v / p := by
    have h2 : ∑ i, c i ^ 2 ≤ B4 v / p ^ 2 := by
      rw [B4, sum_div]; refine sum_le_sum fun i _ => ?_
      rw [hc]; simp only
      split_ifs
      · rw [zero_pow two_ne_zero]; positivity
      · rw [div_pow]; ring_nf; rfl
    calc _ ≤ p * 1 * (B4 v / p ^ 2) := by
          have : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
          gcongr; linarith
      _ = _ := by field_simp
  have h3 : ((1 - p) * (msq v S / p)) ^ 2 ≤ (msq v S / p) ^ 2 := by
    have := div_nonneg (msq_nonneg v S) hp.le
    gcongr; exact mul_le_of_le_one_left this (by linarith)
  linarith

/-- The variance of `u ^ 2`. -/
theorem EI_dev (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => (uu p v I ^ 2 - 1) ^ 2) ≤ B4 v / p := by
  have := EI_union_sq hp hp1 hv ∅
  simpa [msq] using this

/-! ## Bounds at one mask, `u ≥ 0`, `0 ≤ B ≤ 1`, `0 ≤ A ≤ 2` -/

section pointwise
variable {u B A : ℝ}

theorem pt_B (hB : 0 ≤ B) (hB1 : B ≤ 1) : B ≤ 2 * ((u ^ 2) ^ 2 * B) + 2 * (u ^ 2 - 1) ^ 2 := by
  nlinarith [mul_nonneg hB (sq_nonneg (2 * u ^ 2 - 1)), mul_nonneg (sub_nonneg.2 hB1) (sq_nonneg (u ^ 2 - 1))]

theorem pt_dev (hu : 0 ≤ u) (h : u ≤ 1 / 2) : 9 / 16 ≤ (u ^ 2 - 1) ^ 2 := by
  have : u ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith

theorem pt_A (hu : 0 ≤ u) (hA : 0 ≤ A) (hA2 : A ≤ 2) : A ≤ 2 * (u * A) + 4 * (u ^ 2 - 1) ^ 2 := by
  rcases le_total u (1 / 2) with h | h
  · nlinarith [pt_dev hu h, mul_nonneg hu hA]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hA, sq_nonneg (u ^ 2 - 1)]

theorem pt_u3B (hu : 0 ≤ u) (hB : 0 ≤ B) (hB1 : B ≤ 1) : u ^ 3 * B ≤ 2 * ((u ^ 2) ^ 2 * B) + 3 / 10 * (u ^ 2 - 1) ^ 2 := by
  have h3 : 0 ≤ u ^ 3 * B := by positivity
  rcases le_total u (1 / 2) with h | h
  · have h1 : u ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
    have h2 : u ^ 3 * B ≤ (1 / 2) ^ 3 * 1 := by gcongr
    have h4 : 0 ≤ (u ^ 2) ^ 2 * B := by positivity
    linarith [pt_dev hu h]
  · have : (u ^ 2) ^ 2 * B = u * (u ^ 3 * B) := by ring
    rw [this]; nlinarith [sq_nonneg (u ^ 2 - 1)]

theorem pt_u3A (hu : 0 ≤ u) (hA : 0 ≤ A) (hA2 : A ≤ 2) : u ^ 3 * A ≤ 4 * (u * A) + 2 * (u ^ 2 - 1) ^ 2 := by
  have h3 : 0 ≤ u * A := by positivity
  rcases le_total u 2 with h | h
  · have : u ^ 2 ≤ 4 := by nlinarith
    have e : u ^ 3 * A = u ^ 2 * (u * A) := by ring
    rw [e]; nlinarith [sq_nonneg (u ^ 2 - 1)]
  · have h4 : 3 / 4 * u ^ 2 ≤ u ^ 2 - 1 := by nlinarith
    have h5 : (3 / 4 * u ^ 2) ^ 2 ≤ (u ^ 2 - 1) ^ 2 := by gcongr
    have h6 : u ^ 3 * A ≤ u ^ 3 * 2 := by gcongr
    have h7 : u ^ 3 * 2 ≤ u ^ 3 * u := by gcongr
    nlinarith

end pointwise

/-- Averages of a bound by three terms. -/
theorem EI_le_of_pt (hp : 0 ≤ p) (hp1 : p ≤ 1) {X Y Z : Finset (Fin n) → ℝ} {a c y z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ I, X I ≤ a * Y I + c * Z I) (hY : EI p Y ≤ y) (hZ : EI p Z ≤ z) : EI p X ≤ a * y + c * z := by
  refine (EI_mono hp hp1 h).trans ?_
  rw [EI_add, EI_mul_left, EI_mul_left]; gcongr

/-! ## The averages of Lemma 5.1 -/

theorem abs_mul_sign_le {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (w : Fin n → ℝ) (x : Cube n) : |F x * Real.sign (lin w x)| ≤ 1 := by
  have h1 : |Real.sign (lin w x)| ≤ 1 := by rcases Real.sign_apply_eq (lin w x) with h | h | h <;> rw [h] <;> simp
  rw [abs_mul]; exact (mul_le_mul (hF x) h1 (abs_nonneg _) zero_le_one).trans (one_mul 1).le

theorem cost_nonneg {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (w : Fin n → ℝ) : 0 ≤ cost F w := by
  refine Ex_nonneg fun x => mul_nonneg ?_ (le_min (abs_nonneg _) zero_le_one)
  have h1 := abs_mul_sign_le hF w x
  linarith [le_abs_self (F x * Real.sign (lin w x))]

theorem dis_le_two {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (w : Fin n → ℝ) (x : Cube n) : 1 - F x * Real.sign (lin w x) ≤ 2 := by
  have h1 := abs_mul_sign_le hF w x
  linarith [neg_abs_le (F x * Real.sign (lin w x))]

theorem cost_le_abs {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (w : Fin n → ℝ) : cost F w ≤ 2 * Ex fun x => |lin w x| := by
  rw [← Ex_mul_left]; exact Ex_mono fun x => mul_le_mul (dis_le_two hF w x) (min_le_left _ _) (le_min (abs_nonneg _) zero_le_one) zero_le_two

theorem cost_le_two {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (w : Fin n → ℝ) : cost F w ≤ 2 := by
  refine (Ex_mono (G := fun _ => (2 : ℝ)) fun x => ?_).trans (Ex_const 2).le
  calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (dis_le_two hF w x) (min_le_right _ _) (le_min (abs_nonneg _) zero_le_one) zero_le_two
    _ = 2 := mul_one _

/-- The cost on the mask, `A_I`. -/
def AI (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) : ℝ := cost (g I) (dirn v I)

/-- `C = E u A_I`. -/
def CC (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) : ℝ := EI p fun I => uu p v I * AI g v I

section averages
variable {g : Finset (Fin n) → Cube n → ℝ}

theorem CC_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : ∀ I x, |g I x| ≤ 1) : 0 ≤ CC p g v :=
  EI_nonneg hp hp1 fun I => mul_nonneg (uu_nonneg _ _ _) (cost_nonneg (hg I) _)

theorem EI_B (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => B4 (dirn v I)) ≤ 4 * (B4 v / p) := by
  have := EI_le_of_pt hp.le hp1 zero_le_two zero_le_two (fun I => pt_B (u := uu p v I) (B4_nn _) (B4_le (dirn_le v I))) (EI_uu_B hp v).le (EI_dev hp hp1 hv)
  linarith

theorem EI_A (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (hg : ∀ I x, |g I x| ≤ 1) :
    EI p (AI g v) ≤ 2 * CC p g v + 4 * (B4 v / p) :=
  EI_le_of_pt hp.le hp1 zero_le_two zero_le_four (fun I => pt_A (uu_nonneg p v I) (cost_nonneg (hg I) _) (cost_le_two (hg I) _)) le_rfl (EI_dev hp hp1 hv)

theorem EI_u3B (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => uu p v I ^ 3 * B4 (dirn v I)) ≤ 23 / 10 * (B4 v / p) := by
  have := EI_le_of_pt hp.le hp1 zero_le_two (by norm_num) (fun I => pt_u3B (uu_nonneg p v I) (B4_nn _) (B4_le (dirn_le v I))) (EI_uu_B hp v).le (EI_dev hp hp1 hv)
  linarith

theorem EI_u3A (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (hg : ∀ I x, |g I x| ≤ 1) :
    EI p (fun I => uu p v I ^ 3 * AI g v I) ≤ 4 * CC p g v + 2 * (B4 v / p) :=
  EI_le_of_pt hp.le hp1 zero_le_four zero_le_two (fun I => pt_u3A (uu_nonneg p v I) (cost_nonneg (hg I) _) (cost_le_two (hg I) _)) le_rfl (EI_dev hp hp1 hv)

end averages

end
end Halfspace.Erasure

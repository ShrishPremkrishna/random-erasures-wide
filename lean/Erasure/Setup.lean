import Erasure.Moments
import Erasure.Interfaces

/-! # The averaged predictor and its direction (Lemmas 2.1 and 5.2) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- Lemma 2.1. -/
theorem contraction (hp : 0 < p) (hp1 : p ≤ 1) (A : Finset (Fin n)) (L : Finset (Fin n) → ℝ) (h : ∀ I, ¬ A ⊆ I → L I = 0) :
    (EI p L / √p ^ A.card) ^ 2 ≤ EI p fun I => L I ^ 2 := by
  have e : ∀ I, L I = (if A ⊆ I then 1 else 0) * L I := fun I => by
    split_ifs with hA
    · rw [one_mul]
    · rw [h I hA, mul_zero]
  have h1 := EI_cs hp.le hp1 (fun I => if A ⊆ I then 1 else 0) L
  rw [← EI_congr e] at h1
  have h2 : EI p (fun I : Finset (Fin n) => (if A ⊆ I then (1 : ℝ) else 0) ^ 2) = p ^ A.card := by
    rw [← EI_ind]; exact EI_congr fun I => by split_ifs <;> norm_num
  rw [h2] at h1
  rw [div_pow, ← pow_mul, mul_comm A.card 2, pow_mul, sq_sqrt hp.le, div_le_iff₀ (by positivity)]
  linarith

/-- The rescaled coefficients of the averaged predictor. -/
def qc (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ) (A : Finset (Fin n)) : ℝ := EI p (fun I => coeff (g I) A) / √p ^ A.card

section
variable {g : Finset (Fin n) → Cube n → ℝ}

theorem qc_mul (hp : 0 < p) (A : Finset (Fin n)) : √p ^ A.card * qc p g A = EI p fun I => coeff (g I) A := by
  rw [qc, mul_div_cancel₀]; positivity

theorem qc_sq_le (hp : 0 < p) (hp1 : p ≤ 1) (dep : ∀ I, Dep I (g I)) (A : Finset (Fin n)) : qc p g A ^ 2 ≤ EI p fun I => coeff (g I) A ^ 2 :=
  contraction hp hp1 A _ fun I h => coeff_dep (dep I) h

theorem sum_qc_sq (hp : 0 < p) (hp1 : p ≤ 1) (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) : ∑ A, qc p g A ^ 2 ≤ 1 := by
  refine (sum_le_sum fun A _ => qc_sq_le hp hp1 dep A).trans ?_
  rw [← EI_sum]
  exact (EI_mono hp.le hp1 fun I => energy_le_one (hg I)).trans (EI_const 1).le

/-- The correlation in terms of the coefficients. -/
theorem corr_eq (hp : 0 < p) (f : Cube n → ℝ) : EI p (fun I => Ex fun x => f x * g I x) = ∑ A, √p ^ A.card * (coeff f A * qc p g A) := by
  simp only [parseval]; rw [EI_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [EI_mul_left, ← qc_mul hp]; ring

theorem qc_single_le (hp : 0 < p) (hp1 : p ≤ 1) (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) (i : Fin n) : qc p g {i} ^ 2 ≤ p := by
  have h1 : (√p * qc p g {i}) = EI p fun I => coeff (g I) {i} := by have := qc_mul (g := g) hp {i}; rwa [card_singleton, pow_one] at this
  have h2 : |EI p fun I => coeff (g I) {i}| ≤ p := by
    have h3 := EI_ind p ({i} : Finset (Fin n))
    rw [card_singleton, pow_one] at h3
    have h4 : ∀ I, |coeff (g I) {i}| ≤ if {i} ⊆ I then 1 else 0 := fun I => by
      split_ifs with h
      · exact abs_coeff_le (hg I) _
      · rw [coeff_dep (dep I) h, abs_zero]
    have up := (EI_mono hp.le hp1 fun I => (le_abs_self _).trans (h4 I)).trans h3.le
    have lo := (EI_mono (U := fun I => -1 * coeff (g I) {i}) hp.le hp1 fun I => (by linarith [neg_abs_le (coeff (g I) {i})] : -1 * coeff (g I) {i} ≤ |coeff (g I) {i}|).trans (h4 I)).trans h3.le
    rw [EI_mul_left] at lo
    exact abs_le.2 ⟨by linarith, up⟩
  rw [← h1, abs_mul, abs_of_pos (sqrt_pos.2 hp)] at h2
  have h5 : |qc p g {i}| ≤ √p := by
    rw [← mul_le_mul_iff_right₀ (sqrt_pos.2 hp), ← sq, sq_sqrt hp.le]; exact h2
  calc qc p g {i} ^ 2 = |qc p g {i}| ^ 2 := (sq_abs _).symm
    _ ≤ √p ^ 2 := by gcongr
    _ = p := sq_sqrt hp.le

end

/-- The situation of the assembly: `v` is the direction of the level-one part of the averaged predictor and `κ λ` its length. -/
structure Setup (p : ℝ) (f : Cube n → ℝ) (g : Finset (Fin n) → Cube n → ℝ) (v : Fin n → ℝ) (lam : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1 / 2000
  hf : ∀ x, |f x| ≤ 1
  hg : ∀ I x, |g I x| ≤ 1
  dep : ∀ I, Dep I (g I)
  unit : ∑ i, v i ^ 2 = 1
  lin : ∀ i, qc p g {i} = lam * (k0 * v i)
  small : ∀ i, v i ^ 2 ≤ 5 / 2 * p
  low : 2 / π - p ≤ k0 * lam

theorem k0_gt : 0.7978 < k0 := by
  refine lt_sqrt_of_sq_lt ?_
  rw [lt_div_iff₀ pi_pos]; nlinarith [pi_lt_d4]

theorem k0_lt : k0 < 0.798 := by
  rw [k0, sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]; nlinarith [pi_gt_d4]

/-- A bound by every member of a family. -/
theorem le_two_sqrt {X C : ℝ} (hC : 0 ≤ C) (h : ∀ θ > 0, X ≤ θ * C + 1 / θ) : X ≤ 2 * √C := by
  rcases hC.eq_or_lt with h0 | h0
  · subst h0; simp only [sqrt_zero, mul_zero]
    by_contra hc; push Not at hc
    have := h (2 / X) (by positivity)
    rw [mul_zero, zero_add, one_div_div] at this; linarith
  · have hs := sqrt_pos.2 h0
    have := h (1 / √C) (by positivity)
    have e : 1 / √C * C = √C := by rw [one_div_mul_eq_div, div_sqrt]
    rw [e, one_div_one_div] at this; linarith

namespace Setup
variable {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {lam : ℝ} (s : Setup p f g v lam)
include s

theorem p_le_one : p ≤ 1 := by linarith [s.hp1]

theorem b_nonneg : 0 ≤ B4 v / p := div_nonneg (B4_nn v) s.hp.le

theorem b_pos : 0 < B4 v / p := by
  refine div_pos ((B4_nn v).lt_of_ne fun h => ?_) s.hp
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h.symm
  have : ∑ i, v i ^ 2 = 0 := sum_eq_zero fun i hi => by rw [pow_eq_zero_iff four_ne_zero |>.1 (h1 i hi)]; simp
  linarith [s.unit]

theorem lam_nonneg : 0 ≤ lam := by
  have h1 := s.low
  have h2 : 0 < 2 / π := by positivity
  have h3 : (1 : ℝ) / 2 < 2 / π := by rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_four]
  by_contra hc; push Not at hc
  have := mul_neg_of_pos_of_neg k0_pos hc
  linarith [s.hp1]

/-- The mean of `|v_I · X|`. -/
def EV (_ : Setup p f g v lam) : ℝ := EI p fun I => Ex fun x => |Halfspace.lin (restr v I) x|

theorem first_moment : EI p (fun I => Ex fun x => g I x * Halfspace.lin (restr v I) x) = √p * (k0 * lam) := by
  have e : ∀ I, (Ex fun x => g I x * Halfspace.lin (restr v I) x) = ∑ i, v i * coeff (g I) {i} := fun I => by
    rw [Ex_mul_lin, dot]; refine sum_congr rfl fun i _ => ?_
    rw [← coeff_single, restr]
    split_ifs with h
    · rfl
    · rw [coeff_dep (s.dep I) (by simpa using h), zero_mul, mul_zero]
  rw [EI_congr e, EI_sum]
  have h1 : ∀ i, EI p (fun I => v i * coeff (g I) {i}) = √p * (k0 * lam) * v i ^ 2 := fun i => by
    have := qc_mul (g := g) s.hp {i}
    rw [card_singleton, pow_one] at this
    rw [EI_mul_left, ← this, s.lin]; ring
  simp only [h1]; rw [← mul_sum, s.unit, mul_one]

theorem first_le_EV : √p * (k0 * lam) ≤ s.EV := by
  rw [← s.first_moment]
  refine EI_mono s.hp.le s.p_le_one fun I => Ex_mono fun x => (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (s.hg I x)

/-- In terms of the normalized masks. -/
theorem EV_eq : s.EV = √p * EI p fun I => uu p v I * Ex fun x => |Halfspace.lin (dirn v I) x| := by
  rw [EV, ← EI_mul_left]; refine EI_congr fun I => ?_
  rw [← mul_assoc, ← sqrt_msq s.hp, ← Ex_mul_left]
  exact Ex_congr fun x => by rw [lin_restr, abs_mul, abs_of_nonneg (sqrt_nonneg _)]

theorem lam_le_one (h : SparseMean) : lam ≤ 1 := by
  have h1 := h n v p s.hp s.hp1 s.unit s.small
  have h2 : 0 ≤ 19 / 1000 * (B4 v / p) := by have := s.b_nonneg; positivity
  have h3 := s.first_le_EV
  have hk := k0_pos
  have hd := sqrt_pos.2 s.hp
  have h4 : 0 < k0 - s.EV / √p := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hk.le hc
    rw [EV] at this; linarith
  have h5 : k0 * lam ≤ s.EV / √p := by rw [le_div_iff₀ hd]; linarith
  by_contra hc; push Not at hc
  nlinarith

theorem EI_abs_dev : EI p (fun I => |uu p v I ^ 2 - 1|) ≤ √(B4 v / p) := by
  refine le_sqrt_of_sq_le ?_
  have h := EI_cs s.hp.le s.p_le_one (fun _ => 1) fun I => |uu p v I ^ 2 - 1|
  simp only [one_mul, one_pow, EI_const, sq_abs] at h
  exact h.trans (EI_dev s.hp s.p_le_one s.unit)

theorem EI_u_B : EI p (fun I => uu p v I * B4 (dirn v I)) ≤ 2 * √(B4 v / p) := by
  have h := EI_cs s.hp.le s.p_le_one (fun I => uu p v I) fun I => B4 (dirn v I)
  rw [EI_uu_sq s.hp s.unit, one_mul] at h
  have h1 : EI p (fun I => B4 (dirn v I) ^ 2) ≤ EI p fun I => B4 (dirn v I) := EI_mono s.hp.le s.p_le_one fun I => by
    have := B4_nn (dirn v I); have := B4_le (dirn_le v I); nlinarith
  have h2 := EI_B s.hp s.p_le_one s.unit
  have e : 2 * √(B4 v / p) = √(4 * (B4 v / p)) := by
    rw [sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [e]; exact le_sqrt_of_sq_le (by linarith)

theorem EI_u : EI p (uu p v) ≤ 1 := by
  have h : EI p (uu p v) ≤ EI p fun I => 1 / 2 * uu p v I ^ 2 + 1 / 2 := EI_mono s.hp.le s.p_le_one fun I => by nlinarith [sq_nonneg (uu p v I - 1)]
  rw [EI_add, EI_mul_left, EI_uu_sq s.hp s.unit, EI_const] at h; linarith

theorem EV_ge (h : AbsMean 1) : k0 - s.EV / √p ≤ (k0 + 2) * √(B4 v / p) := by
  have hd := sqrt_pos.2 s.hp
  have e : k0 - s.EV / √p = EI p fun I => k0 - uu p v I * Ex fun x => |Halfspace.lin (dirn v I) x| := by
    rw [EI_sub, EI_const, s.EV_eq, mul_div_cancel_left₀ _ hd.ne']
  rw [e]
  have h1 : ∀ I, (k0 - uu p v I * Ex fun x => |Halfspace.lin (dirn v I) x|) ≤ k0 * |uu p v I ^ 2 - 1| + 1 * (uu p v I * B4 (dirn v I)) := fun I => by
    have hu := uu_nonneg p v I
    have hu2 := uu_sq s.hp v I
    have h2 : 1 - uu p v I ≤ |uu p v I ^ 2 - 1| := by
      rcases le_total (uu p v I) 1 with h | h
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · linarith [abs_nonneg (uu p v I ^ 2 - 1)]
    have h3 : uu p v I * (k0 - Ex fun x => |Halfspace.lin (dirn v I) x|) ≤ uu p v I * B4 (dirn v I) := by
      rcases (msq_nonneg v I).eq_or_lt with h0 | h0
      · have : uu p v I = 0 := by rw [uu, ← h0]; simp
        rw [this]; simp
      · refine mul_le_mul_of_nonneg_left ?_ hu
        have := (abs_le.1 (h n (dirn v I) (dirn_unit h0))).1; linarith
    have h4 := mul_le_mul_of_nonneg_left h2 k0_pos.le
    linarith
  have := EI_le_of_pt s.hp.le s.p_le_one k0_pos.le zero_le_one h1 s.EI_abs_dev s.EI_u_B
  linarith

theorem EV_loss : s.EV / √p - k0 * lam ≤ 2 * √(CC p g v) := by
  have hd := sqrt_pos.2 s.hp
  refine le_two_sqrt (CC_nonneg s.hp.le s.p_le_one s.hg) fun θ hθ => ?_
  have e : s.EV / √p - k0 * lam = EI p fun I => uu p v I * Ex fun x => |Halfspace.lin (dirn v I) x| - g I x * Halfspace.lin (dirn v I) x := by
    have h1 := s.first_moment
    have h2 : EI p (fun I => Ex fun x => g I x * Halfspace.lin (restr v I) x) = √p * EI p fun I => uu p v I * Ex fun x => g I x * Halfspace.lin (dirn v I) x := by
      rw [← EI_mul_left]; refine EI_congr fun I => ?_
      rw [← mul_assoc, ← sqrt_msq s.hp, ← Ex_mul_left]
      exact Ex_congr fun x => by rw [lin_restr]; ring
    rw [h2] at h1
    rw [← mul_left_cancel₀ hd.ne' h1, s.EV_eq, mul_div_cancel_left₀ _ hd.ne', ← EI_sub]
    exact EI_congr fun I => by rw [Ex_sub]; ring
  rw [e]
  have h1 : ∀ I, (uu p v I * Ex fun x => |Halfspace.lin (dirn v I) x| - g I x * Halfspace.lin (dirn v I) x)
      ≤ θ * (uu p v I * AI g v I) + 1 / θ * uu p v I := fun I => by
    have h2 : (Ex fun x => |Halfspace.lin (dirn v I) x| - g I x * Halfspace.lin (dirn v I) x) ≤ θ * AI g v I + 1 / θ := by
      have h3 : ∀ x, |Halfspace.lin (dirn v I) x| - g I x * Halfspace.lin (dirn v I) x ≤
          θ * ((1 - g I x * Real.sign (Halfspace.lin (dirn v I) x)) * min |Halfspace.lin (dirn v I) x| 1) + 1 / (2 * θ) * (1 + Halfspace.lin (dirn v I) x ^ 2) := fun x => by
        set t := Halfspace.lin (dirn v I) x
        set δ := 1 - g I x * Real.sign t with hδ
        have hδ0 : 0 ≤ δ := by linarith [le_abs_self (g I x * Real.sign t), abs_mul_sign_le (s.hg I) (dirn v I) x]
        have hδ2 : δ ≤ 2 := dis_le_two (s.hg I) (dirn v I) x
        have e1 : |t| - g I x * t = δ * |t| := by
          have : Real.sign t * |t| = t := by
            rcases lt_trichotomy t 0 with h | h | h
            · rw [Real.sign_of_neg h, abs_of_neg h]; ring
            · rw [h]; simp
            · rw [Real.sign_of_pos h, abs_of_pos h]; ring
          rw [hδ, sub_mul, mul_assoc, this, one_mul]
        have e2 : |t| ≤ θ * min |t| 1 + 1 / (4 * θ) * (1 + t ^ 2) := by
          have h4 : 0 ≤ min |t| 1 := le_min (abs_nonneg _) zero_le_one
          have h5 : |t| ^ 2 ≤ min |t| 1 * (1 + t ^ 2) := by
            rcases le_total |t| 1 with h | h
            · rw [min_eq_left h, ← sq_abs t]; nlinarith [abs_nonneg t, sq_nonneg (|t| - 1)]
            · rw [min_eq_right h, sq_abs]; linarith
          have h6 : 4 * |t| ^ 2 ≤ (θ * min |t| 1 + 1 / (4 * θ) * (1 + t ^ 2)) ^ 2 * 4 := by
            have : min |t| 1 * (1 + t ^ 2) = 4 * ((θ * min |t| 1) * (1 / (4 * θ) * (1 + t ^ 2))) := by field_simp
            nlinarith [sq_nonneg (θ * min |t| 1 - 1 / (4 * θ) * (1 + t ^ 2))]
          exact le_of_sq_le_sq (by linarith) (by positivity)
        rw [e1]
        have h7 : δ * (1 / (4 * θ) * (1 + t ^ 2)) ≤ 2 * (1 / (4 * θ) * (1 + t ^ 2)) := by gcongr
        have h8 := mul_le_mul_of_nonneg_left e2 hδ0
        have h9 : 2 * (1 / (4 * θ) * (1 + t ^ 2)) = 1 / (2 * θ) * (1 + t ^ 2) := by field_simp; ring
        rw [← h9]; linarith
      refine (Ex_mono h3).trans ?_
      rw [Ex_add, Ex_mul_left, Ex_mul_left, Ex_add, Ex_const, Ex_sq, dot_self_eq]
      have h4 := dirn_le v I
      have h5 : 1 / (2 * θ) * (1 + ∑ i, dirn v I i ^ 2) ≤ 1 / (2 * θ) * 2 := by gcongr; linarith
      have h6 : 1 / (2 * θ) * 2 = 1 / θ := by field_simp
      rw [AI, cost]; linarith
    have := mul_le_mul_of_nonneg_left h2 (uu_nonneg p v I)
    linarith
  have := EI_le_of_pt s.hp.le s.p_le_one hθ.le (by positivity) h1 (le_refl (CC p g v)) s.EI_u
  linarith

/-- Lemma 5.2. -/
theorem lam_ge (h : AbsMean 1) : 1 - lam ≤ 4 * √(B4 v / p) + 3 * √(CC p g v) := by
  have h1 := s.EV_ge h
  have h2 := s.EV_loss
  have hk := k0_gt
  have hb := sqrt_nonneg (B4 v / p)
  have hc := sqrt_nonneg (CC p g v)
  have h3 : k0 * (1 - lam) ≤ k0 * (4 * √(B4 v / p) + 3 * √(CC p g v)) := by nlinarith
  exact le_of_mul_le_mul_left h3 k0_pos

end Setup

end
end Halfspace.Erasure

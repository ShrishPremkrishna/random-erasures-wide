import Erasure.Residual
import Erasure.Tangent

/-! # The scalar product on the masks (Lemma 5.4) -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

theorem H_zero : H (0 : Fin n → ℝ) = 0 := by funext x; simp [H, synth, Hc_zero]

theorem Ex_abs_le {w : Fin n → ℝ} (hw : ∑ i, w i ^ 2 ≤ 1) : (Ex fun x => |lin w x|) ≤ 1 := by
  have h := Ex_cs (fun _ : Cube n => 1) fun x => |lin w x|
  simp only [one_mul, one_pow, Ex_const, sq_abs] at h
  rw [Ex_sq, dot_self_eq] at h
  exact (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) |> le_of_abs_le)

theorem Ex_mul_le_one {F K : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) (hK : ∑ A, coeff K A ^ 2 ≤ 1) : (Ex fun x => F x * K x) ≤ 1 := by
  have h := Ex_cs F K
  rw [Ex_sq_eq, Ex_sq_eq] at h
  have h1 := energy_le_one hF
  have h2 : (∑ A, coeff F A ^ 2) * ∑ A, coeff K A ^ 2 ≤ 1 * 1 := mul_le_mul h1 hK (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  exact le_of_abs_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

/-- The tangent at `M ^ 2`, with its remainder. -/
def tan2 (p m2 : ℝ) : ℝ := G √p - 2 / π * √p + slope √p * (m2 - p) + (m2 - p) ^ 2 / √p

/-- One mask, for `F` bounded by one and the vector `M w`, `w` a unit vector. -/
theorem scalar_mask {l k : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k) (hS : ScalarProduct l k) (hp : 0 < p) (hp1 : p ≤ 1 / 2000)
    {F : Cube n → ℝ} (hF : ∀ x, |F x| ≤ 1) {w : Fin n → ℝ} (hw : ∑ i, w i ^ 2 = 1) {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) :
    (Ex fun x => F x * H (fun i => M * w i) x) ≤
      k0 * (M * Ex fun x => |lin w x|) - k0 * (M * cost F w) + tan2 p (M ^ 2) + M ^ 3 * (l * B4 w + k * cost F w) + if 1 / 4 < M ^ 2 then 2 else 0 := by
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hd1 : √p ≤ 1 / 2 := by rw [sqrt_le_left (by norm_num)]; linarith
  have hA := cost_nonneg hF w
  have hB := B4_nn w
  split_ifs with h
  · have h1 : (Ex fun x => F x * H (fun i => M * w i) x) ≤ 1 := by
      refine Ex_mul_le_one hF ?_
      simp only [coeff_H]; refine H_norm ?_
      simp only [mul_pow, ← mul_sum, hw, mul_one]; exact pow_le_one₀ hM.le hM1
    have h2 := Ex_abs_le hw.le
    have h3 := cost_le_abs hF w
    have h4 : 0 ≤ Ex fun x => |lin w x| := Ex_nonneg fun x => abs_nonneg _
    have h5 : -1 ≤ k0 * (M * Ex fun x => |lin w x|) - k0 * (M * cost F w) := by
      have e : k0 * (M * Ex fun x => |lin w x|) - k0 * (M * cost F w) = -(k0 * (M * (cost F w - Ex fun x => |lin w x|))) := by ring
      rw [e, neg_le_neg_iff]
      have h6 : M * (cost F w - Ex fun x => |lin w x|) ≤ 1 := by nlinarith
      nlinarith [k0_pos, k0_lt]
    have h7 : 0 ≤ tan2 p (M ^ 2) := by
      have h8 := G_ge hd.le (by linarith)
      have h9 := slope_nonneg hd.le
      have h10 : 0 ≤ M ^ 2 - p := by linarith
      have : 0 ≤ slope √p * (M ^ 2 - p) := by positivity
      have : 0 ≤ (M ^ 2 - p) ^ 2 / √p := by positivity
      unfold tan2; linarith
    have h8 : 0 ≤ M ^ 3 * (l * B4 w + k * cost F w) := by positivity
    linarith
  · have hMh : M ≤ 1 / 2 := by nlinarith
    have h1 := hS n F w M hF hw hM hMh
    have h2 := tangent hd hd1 hM.le hMh
    rw [hd2] at h2
    have h3 : k0 * k0 = 2 / π := by rw [← sq, k0_sq]
    have e : k0 * M * ((Ex fun x => |lin w x|) - k0) = k0 * (M * Ex fun x => |lin w x|) - 2 / π * M := by rw [← h3]; ring
    rw [e] at h1
    unfold tan2; linarith

namespace Setup
variable {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {v : Fin n → ℝ} {lam : ℝ} (s : Setup p f g v lam)
include s

/-- Masks with `M > 1 / 2` are rare. -/
theorem big_masks : EI p (fun I => if 1 / 4 < msq v I then (2 : ℝ) else 0) ≤ 34 * (p ^ 2 * (B4 v / p)) := by
  have h1 : ∀ I, (if 1 / 4 < msq v I then (2 : ℝ) else 0) ≤ 34 * p ^ 2 * (uu p v I ^ 2 - 1) ^ 2 := fun I => by
    have hp := s.hp
    split_ifs with h
    · have h2 : p * (uu p v I ^ 2 - 1) = msq v I - p := by rw [uu_sq hp]; field_simp
      have h3 : 34 * p ^ 2 * (uu p v I ^ 2 - 1) ^ 2 = 34 * (p * (uu p v I ^ 2 - 1)) ^ 2 := by ring
      have h4 := s.hp1
      rw [h3, h2]; nlinarith
    · positivity
  refine (EI_mono s.hp.le s.p_le_one h1).trans ?_
  rw [EI_mul_left, mul_assoc]
  have := EI_dev s.hp s.p_le_one s.unit
  gcongr

/-- Lemma 5.4. -/
theorem scalar_masks {l k : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k) (hS : ScalarProduct l k) :
    EI p (fun I => Ex fun x => g I x * H (restr v I) x) ≤
      k0 * s.EV - k0 * (√p * CC p g v) + (G √p - 2 / π * √p) + √p ^ 3 * ((1 + 23 / 10 * l + 2 * k + 34 * √p) * (B4 v / p) + 4 * k * CC p g v) := by
  have hp := s.hp
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hM : ∀ I, √(msq v I) = √p * uu p v I := fun I => sqrt_msq hp v I
  have h1 : ∀ I, (Ex fun x => g I x * H (restr v I) x) ≤ k0 * (Ex fun x => |Halfspace.lin (restr v I) x|) - k0 * √p * (uu p v I * AI g v I)
      + (G √p - 2 / π * √p + slope √p * p * (uu p v I ^ 2 - 1) + √p ^ 3 * (uu p v I ^ 2 - 1) ^ 2)
      + √p ^ 3 * (l * (uu p v I ^ 3 * B4 (dirn v I)) + k * (uu p v I ^ 3 * AI g v I)) + if 1 / 4 < msq v I then (2 : ℝ) else 0 := fun I => by
    have hm : msq v I = p * uu p v I ^ 2 := by rw [uu_sq hp]; field_simp
    have et : tan2 p (msq v I) = G √p - 2 / π * √p + slope √p * p * (uu p v I ^ 2 - 1) + √p ^ 3 * (uu p v I ^ 2 - 1) ^ 2 := by
      have e1 : (msq v I - p) ^ 2 / √p = √p ^ 3 * (uu p v I ^ 2 - 1) ^ 2 := by
        rw [hm, div_eq_iff hd.ne']
        have : √p ^ 3 * √p = p ^ 2 := by rw [← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul, hd2]
        linear_combination (-(uu p v I ^ 2 - 1) ^ 2) * this
      rw [tan2, e1, hm]; ring
    rw [← et]
    rcases (msq_nonneg v I).eq_or_lt with h0 | h0
    · have hu : uu p v I = 0 := by rw [uu, ← h0]; simp
      have hr : restr v I = 0 := by rw [restr_eq, ← h0]; funext i; simp
      have h2 := tangent (m := 0) hd (by rw [sqrt_le_left (by norm_num)]; linarith [s.hp1]) le_rfl (by norm_num)
      have hG : G 0 = 0 := by simp [G]
      rw [hG, hd2] at h2
      rw [hr, H_zero, hu, ← h0, tan2]
      simp; norm_num at h2 ⊢; linarith
    · have h2 := scalar_mask hl hk hS hp s.hp1 (s.hg I) (dirn_unit h0) (sqrt_pos.2 h0) (sqrt_le_one.2 (msq_le s.unit I))
      rw [← restr_eq, sq_sqrt h0.le] at h2
      have e2 : √(msq v I) * Ex (fun x => |Halfspace.lin (dirn v I) x|) = Ex fun x => |Halfspace.lin (restr v I) x| := by
        rw [← Ex_mul_left]; exact Ex_congr fun x => by rw [lin_restr, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      rw [e2, hM] at h2
      refine h2.trans (le_of_eq ?_)
      rw [AI]; ring
  refine (EI_mono hp.le s.p_le_one h1).trans ?_
  simp only [EI_add, EI_sub, EI_mul_left, EI_const, EI_uu_sq hp s.unit, sub_self, mul_zero, add_zero]
  have h2 := EI_dev hp s.p_le_one s.unit
  have h3 := EI_u3B hp s.p_le_one s.unit
  have h4 := EI_u3A hp s.p_le_one s.unit s.hg
  have h5 := s.big_masks
  have hd3 : 0 < √p ^ 3 := by positivity
  have h6 : p ^ 2 * (B4 v / p) = √p ^ 3 * (√p * (B4 v / p)) := by
    have : √p ^ 3 * √p = p ^ 2 := by rw [← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul, hd2]
    rw [← mul_assoc, this]
  rw [h6] at h5
  have h7 : √p ^ 3 * (l * EI p (fun I => uu p v I ^ 3 * B4 (dirn v I)) + k * EI p fun I => uu p v I ^ 3 * AI g v I) ≤
      √p ^ 3 * (l * (23 / 10 * (B4 v / p)) + k * (4 * CC p g v + 2 * (B4 v / p))) := by gcongr
  have h8 := mul_le_mul_of_nonneg_left h2 hd3.le
  change k0 * s.EV - k0 * √p * CC p g v + _ + _ + _ ≤ _
  linarith

end Setup

end
end Halfspace.Erasure

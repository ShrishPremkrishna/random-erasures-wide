import Wide.Signed.Poly
import Wide.Interfaces

/-! # Bounds for the cosine and for one factor of the characteristic functions -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section

/-- The Taylor sums of the cosine and the sine. -/
def Cp (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i) / (2 * i).factorial
def Sp (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial

theorem mono_from {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (h0 : h 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ h' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ h x := by
  have hm : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; exact hp x (le_of_lt hx)
  have := hm (Set.mem_Ici.2 le_rfl) hx hx
  rwa [h0] at this

theorem hasDeriv_Sp (n : ℕ) (x : ℝ) : HasDerivAt (Sp n) (Cp n x) x := by
  unfold Sp Cp
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((hasDerivAt_pow (2 * i + 1) x).const_mul ((-1) ^ i)).div_const _).congr_deriv ?_
  have h : ((2 * i + 1).factorial : ℝ) = (2 * i + 1) * (2 * i).factorial := by rw [Nat.factorial_succ]; push_cast; ring
  have h2 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (2 * i + 1 : ℝ) ≠ 0 := by positivity
  rw [h, Nat.add_sub_cancel]; push_cast; field_simp

theorem hasDeriv_Cp (n : ℕ) (x : ℝ) : HasDerivAt (Cp (n + 1)) (-Sp n x) x := by
  have e : Cp (n + 1) = fun x => (∑ i ∈ range n, (-1 : ℝ) ^ (i + 1) * x ^ (2 * (i + 1)) / (2 * (i + 1)).factorial) + 1 := by
    funext x; rw [Cp, sum_range_succ']; simp
  rw [e, Sp, ← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun i _ => ?_).add_const 1
  refine (((hasDerivAt_pow (2 * (i + 1)) x).const_mul ((-1) ^ (i + 1))).div_const _).congr_deriv ?_
  have h : ((2 * (i + 1)).factorial : ℝ) = (2 * i + 2) * (2 * i + 1).factorial := by rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have h2 : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (2 * i + 2 : ℝ) ≠ 0 := by positivity
  rw [h, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; push_cast; field_simp; ring

/-- The Taylor sums alternate. -/
theorem taylor (n : ℕ) : (∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cos x - Cp (n + 1) x)) ∧ ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (sin x - Sp (n + 1) x) := by
  have sn : ∀ n, (∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cos x - Cp (n + 1) x)) → ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (sin x - Sp (n + 1) x) := fun n h x hx =>
    mono_from (h := fun x => (-1) ^ (n + 1) * (sin x - Sp (n + 1) x)) (fun x => ((hasDerivAt_sin x).sub (hasDeriv_Sp (n + 1) x)).const_mul _)
      (by simp [Sp]) h hx
  have cs : ∀ n, (∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cos x - Cp (n + 1) x)) := fun n => by
    induction n with
    | zero => intro x _; simp [Cp, cos_le_one]
    | succ n ih =>
      intro x hx
      refine mono_from (h := fun x => (-1) ^ (n + 1 + 1) * (cos x - Cp (n + 1 + 1) x)) (fun x => ((hasDerivAt_cos x).sub (hasDeriv_Cp (n + 1) x)).const_mul _) ?_ ?_ hx
      · rw [Cp, sum_range_succ']; simp
      · intro x hx; have := sn n ih x hx; rw [pow_succ]; linarith
  exact ⟨cs n, sn n (cs n)⟩

theorem Cp_abs (n : ℕ) (x : ℝ) : Cp n |x| = Cp n x := sum_congr rfl fun i _ => by rw [pow_mul, pow_mul, sq_abs]

theorem cos_taylor (n : ℕ) (x : ℝ) : 0 ≤ (-1) ^ (n + 1) * (cos x - Cp (n + 1) x) := by
  have := (taylor n).1 |x| (abs_nonneg x); rwa [cos_abs, Cp_abs] at this

theorem ver5 (z : ℝ) : 1 - cos z ≤ z ^ 2 / 2 - (z ^ 2) ^ 2 / 24 + (z ^ 2) ^ 3 / 720 - (z ^ 2) ^ 4 / 40320 + (z ^ 2) ^ 5 / 3628800 := by
  have h := cos_taylor 5 z
  simp only [Cp, sum_range_succ, range_zero, sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

theorem ver9 (z : ℝ) : 1 - cos z ≤ z ^ 2 / 2 - (z ^ 2) ^ 2 / 24 + (z ^ 2) ^ 3 / 720 - (z ^ 2) ^ 4 / 40320 + (z ^ 2) ^ 5 / 3628800 - (z ^ 2) ^ 6 / 479001600
    + (z ^ 2) ^ 7 / 87178291200 - (z ^ 2) ^ 8 / 20922789888000 + (z ^ 2) ^ 9 / 6402373705728000 := by
  have h := cos_taylor 9 z
  simp only [Cp, sum_range_succ, range_zero, sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

theorem cos_up4 (z : ℝ) : cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  have h := cos_taylor 2 z
  simp only [Cp, sum_range_succ, range_zero, sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

theorem cos_low6 (z : ℝ) : 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 ≤ cos z := by
  have h := cos_taylor 3 z
  simp only [Cp, sum_range_succ, range_zero, sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

theorem sin_low7 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 ≤ sin z := by
  have h := (taylor 3).2 z hz
  simp only [Sp, sum_range_succ, range_zero, sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The logarithm of `1 - w` from below on `[0, W]`. -/
theorem log_low {w W : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ W) (hW : W < 1) : exp (-(w + w ^ 2 / 2 + w ^ 3 / (3 * (1 - W)))) ≤ 1 - w := by
  have hW' : 0 < 1 - W := by linarith
  rw [← le_log_iff_exp_le (by linarith)]
  have hd : ∀ x ∈ Set.Icc 0 W, HasDerivAt (fun x => log (1 - x) + (x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - W)))) (x ^ 2 * (1 / (1 - W) - 1 / (1 - x))) x := fun x hx => by
    have h : 0 < 1 - x := by linarith [hx.2]
    refine ((((hasDerivAt_id x).const_sub 1).log h.ne').add (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const _))).congr_deriv ?_
    simp only [id]; push_cast; field_simp; ring
  have hm : MonotoneOn (fun x => log (1 - x) + (x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - W)))) (Set.Icc 0 W) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 W) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (one_div_le_one_div_of_le hW' (by linarith [hx'.2])))
  have := hm ⟨le_rfl, h0.trans h1⟩ ⟨h0, h1⟩ h0
  simp at this; linarith

/-- The logarithm of `1 - s` from above. -/
theorem log_up {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 1 - s ≤ exp (-(s + s ^ 2 / 2)) := by
  rw [← log_le_iff_le_exp (by linarith)]
  have hd : ∀ x ∈ Set.Icc 0 s, HasDerivAt (fun x => -(log (1 - x) + (x + x ^ 2 / 2))) (x ^ 2 / (1 - x)) x := fun x hx => by
    have h : 0 < 1 - x := by linarith [hx.2]
    refine ((((hasDerivAt_id x).const_sub 1).log h.ne').add ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2))).neg.congr_deriv ?_
    simp only [id]; push_cast; field_simp; ring
  have hm : MonotoneOn (fun x => -(log (1 - x) + (x + x ^ 2 / 2))) (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_nonneg (sq_nonneg _) (by linarith [hx'.2])
  have := hm ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp at this; linarith

/-- The two lower bounds for `z² / 2 + log (1 - p u) / p`, `u = 1 - cos z`, for both rows. -/
theorem logO (z : ℝ) : (1 - cos z) + (1 - cos z) ^ 2 / 40 + (1 - cos z) ^ 3 / 1080 + 0.0354 * z ^ 4 - 0.0007 * z ^ 6 ≤ z ^ 2 / 2 := by
  have u0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have u2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  have e4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
  have e6 : z ^ 6 = (z ^ 2) ^ 3 := by ring
  have hx := sq_nonneg z
  rw [e4, e6]
  have h5 := ver5 z
  have h9 := ver9 z
  generalize 1 - cos z = u at *
  generalize z ^ 2 = x at *
  have chord : u ^ 2 / 40 + u ^ 3 / 1080 ≤ (1 / 20 + 4 / 1080) * u := by nlinarith [mul_nonneg u0 (by linarith : 0 ≤ 2 - u), mul_nonneg (mul_nonneg u0 u0) (by linarith : 0 ≤ 2 - u)]
  rcases le_total x 10 with h | h
  · have := polyO hx h
    have : u + u ^ 2 / 40 + u ^ 3 / 1080 ≤ (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) + (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) ^ 2 / 40
      + (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) ^ 3 / 1080 := by gcongr
    linarith
  · rcases le_total x 36 with h' | h'
    · have := polyO2 h h'; linarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ x - 36) (by nlinarith : 0 ≤ 7 / 10000 * x ^ 2 - 102 / 10000 * x + 1 / 2 - 0.3672)]

theorem logB (z : ℝ) : (1 - cos z) + (1 - cos z) ^ 2 / 100 + (1 - cos z) ^ 3 / 7200 + 0.0391 * z ^ 4 - 0.001 * z ^ 6 ≤ z ^ 2 / 2 := by
  have u0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have u2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  have e4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
  have e6 : z ^ 6 = (z ^ 2) ^ 3 := by ring
  have hx := sq_nonneg z
  rw [e4, e6]
  have h5 := ver5 z
  generalize 1 - cos z = u at *
  generalize z ^ 2 = x at *
  rcases le_total x 9 with h | h
  · have := polyB hx h
    have : u + u ^ 2 / 100 + u ^ 3 / 7200 ≤ (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) + (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) ^ 2 / 100
      + (x / 2 - x ^ 2 / 24 + x ^ 3 / 720 - x ^ 4 / 40320 + x ^ 5 / 3628800) ^ 3 / 7200 := by gcongr
    linarith
  · have h2 : u + u ^ 2 / 100 + u ^ 3 / 7200 ≤ 2 + 2 ^ 2 / 100 + 2 ^ 3 / 7200 := by gcongr
    nlinarith [mul_nonneg (by linarith : 0 ≤ x - 9) (sq_nonneg (x - 15))]

/-- The tent multiplier. -/
theorem tent_mult {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 20) (u : ℝ) : (1 - cos u) / (1 - p * (1 - cos u)) ≤ u ^ 2 / 2 - u ^ 4 / 36 + u ^ 6 / 720 := by
  have u0 : 0 ≤ 1 - cos u := by linarith [cos_le_one u]
  have u2 : 1 - cos u ≤ 2 := by linarith [neg_one_le_cos u]
  have h1 := cos_low6 u
  have h2 := one_sub_sq_div_two_le_cos (x := u)
  have h3 : (1 - cos u) ^ 2 ≤ (u ^ 2 / 2) ^ 2 := by gcongr; linarith
  have hP : 0.9 ≤ 1 - p * (1 - cos u) := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  have h4 : 1 - cos u + (1 - cos u) ^ 2 / 18 ≤ u ^ 2 / 2 - u ^ 4 / 36 + u ^ 6 / 720 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by linarith))
  nlinarith [mul_nonneg u0 u0, mul_nonneg (mul_nonneg u0 u0) (by nlinarith : 0 ≤ (1 / 18 : ℝ) * (1 - p * (1 - cos u)) - p)]

/-- One factor `R`. -/
theorem R_up {q u : ℝ} (hq : 0.95 ≤ q) (hq1 : q < 1) (hu : u ^ 2 ≤ 2.25) : 1 - q * (1 - cos u) ≤ exp (-(q * u ^ 2 / 2)) := by
  have u0 : 0 ≤ 1 - cos u := by linarith [cos_le_one u]
  have h1 := cos_up4 u
  have h2 := one_sub_sq_div_two_le_cos (x := u)
  have h4 := cos_low6 u
  have e4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
  have e6 : u ^ 6 = (u ^ 2) ^ 3 := by ring
  rw [e4] at h1; rw [e4, e6] at h4
  have hx := sq_nonneg u
  have c0 : 0 < cos u := by nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) (by linarith : 0 ≤ 2.25 - u ^ 2)]
  have s1 : q * (1 - cos u) < 1 := by nlinarith
  refine (log_up (mul_nonneg (by linarith) u0) s1).trans (exp_le_exp.2 (neg_le_neg ?_))
  generalize u ^ 2 = x at *
  set s := x / 2 - x ^ 2 / 24 with hs
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 - cos u := by linarith
  have hs2 : 13 / 32 * x ≤ s := by rw [hs]; nlinarith
  have h3 : q * s + (q * s) ^ 2 / 2 ≤ q * (1 - cos u) + (q * (1 - cos u)) ^ 2 / 2 := by gcongr
  refine le_trans ?_ h3
  have h5 : (13 / 32 * x) ^ 2 ≤ s ^ 2 := by gcongr
  have h6 : q * 0.95 * s ^ 2 ≤ (q * s) ^ 2 := by rw [mul_pow]; nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg s), mul_nonneg (mul_nonneg (by linarith : 0 ≤ q) (sub_nonneg.2 hq)) (sq_nonneg s)]
  have h7 : q * (13 / 32 * x) ^ 2 ≤ q * s ^ 2 := by gcongr
  rw [hs] at *
  nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg x)]

/-- The damping of the full cosine product. -/
theorem abs_cos_up (u : ℝ) : |cos u| ≤ 1 - u ^ 2 / 2 + 0.09 * u ^ 4 := by
  have h1 := cos_up4 u
  have h2 := cos_low6 u
  have h3 := neg_one_le_cos u
  have e4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
  have e6 : u ^ 6 = (u ^ 2) ^ 3 := by ring
  have hx := sq_nonneg u
  rw [e4] at h1 h2 ⊢; rw [e6] at h2
  generalize u ^ 2 = x at *
  refine abs_le.2 ⟨?_, by nlinarith⟩
  rcases le_total x 6 with h | h
  · rcases le_total x 2.5 with h' | h'
    · nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : 0 ≤ 2.5 - x), sq_nonneg (x - 4)]
    · nlinarith [mul_nonneg (sq_nonneg (x - 4.1)) (by linarith : 0 ≤ 0.12 - x / 720)]
  · nlinarith

end
end Halfspace.Erasure.Wide

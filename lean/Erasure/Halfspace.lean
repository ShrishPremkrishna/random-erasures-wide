import Erasure.Main

/-! # The corollary for halfspaces (Section 10)

The odd lift and the shift of the threshold follow `Noise/KernelLift.lean` and `Noise/KernelThreshold.lean` of the public repository halfspace-noise-stability,
the identity of Peres follows `Noise/EndFlip.lean`. -/
namespace Halfspace.Erasure
open Real Finset Noise Filter
noncomputable section
variable {n : ℕ} {p : ℝ}

/-! ## The identity of Peres -/

/-- Reverse the coordinates in `I`. -/
def flip (I : Finset (Fin n)) : Cube n ≃ Cube n where
  toFun x i := if i ∈ I then !(x i) else x i
  invFun x i := if i ∈ I then !(x i) else x i
  left_inv x := by funext i; by_cases h : i ∈ I <;> simp [h]
  right_inv x := by funext i; by_cases h : i ∈ I <;> simp [h]

theorem flip_apply (I : Finset (Fin n)) (x : Cube n) (i : Fin n) : flip I x i = if i ∈ I then !(x i) else x i := rfl

theorem walsh_flip (I A : Finset (Fin n)) (x : Cube n) :
    walsh A (flip I x) = walsh A x * ∏ i, if i ∈ I then (if i ∈ A then (-1 : ℝ) else 1) else 1 := by
  have e : ∏ i, (if i ∈ I then (if i ∈ A then (-1 : ℝ) else 1) else 1) = ∏ i ∈ A, if i ∈ I then (-1 : ℝ) else 1 := by
    rw [← prod_ite_mem_eq A]; exact prod_congr rfl fun i _ => by split_ifs <;> rfl
  rw [e, walsh, walsh, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [flip_apply]; split_ifs
  · rw [sg_not]; ring
  · ring

theorem stab_flip (p : ℝ) (f : Cube n → ℝ) : EI p (fun I => Ex fun x => f x * f (flip I x)) = stab (1 - 2 * p) f := by
  have e : ∀ I, (Ex fun x => f x * f (flip I x)) = ∑ A : Finset (Fin n), coeff f A ^ 2 * ∏ i, if i ∈ I then (if i ∈ A then (-1 : ℝ) else 1) else 1 := fun I => by
    conv_lhs => rw [← synth_coeff f]
    rw [synth_coeff f]
    have e1 : ∀ x, f x * synth (coeff f) (flip I x) = ∑ A : Finset (Fin n), (coeff f A * ∏ i, if i ∈ I then (if i ∈ A then (-1 : ℝ) else 1) else 1) * (f x * walsh A x) := fun x => by
      rw [synth, mul_sum]; exact sum_congr rfl fun A _ => by rw [walsh_flip]; ring
    have e2 : ∀ x, f x * f (flip I x) = f x * synth (coeff f) (flip I x) := fun x => by rw [synth_coeff]
    rw [Ex_congr e2, Ex_congr e1, Ex_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [Ex_mul_left]; change _ * coeff f A = _; ring
  rw [EI_congr e, EI_sum, stab]
  refine sum_congr rfl fun A _ => ?_
  rw [EI_mul_left, EI_prod p (fun i => if i ∈ A then (-1 : ℝ) else 1) fun _ => 1, mul_comm]
  congr 1
  have e3 : ∀ i, p * (if i ∈ A then (-1 : ℝ) else 1) + (1 - p) * 1 = if i ∈ A then 1 - 2 * p else 1 := fun i => by split_ifs <;> ring
  simp only [e3]; rw [prod_ite_mem_eq, prod_const]

theorem lin_flip (a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : lin a (flip I x) = lin a x - 2 * lin (restr a I) x := by
  simp only [lin, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [restr, flip_apply]
  by_cases h : i ∈ I <;> simp [h, sg_not]; ring

theorem sign_flip_identity (u v : ℝ) (hu : u ≠ 0) (hv : u - 2 * v ≠ 0) :
    1 - Real.sign u * Real.sign (u - 2 * v) = (Real.sign u - Real.sign (u - 2 * v)) * Real.sign v := by
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with h' | h'
  · rw [Real.sign_of_neg h, Real.sign_of_neg h']; ring
  · rw [Real.sign_of_neg h, Real.sign_of_pos h', Real.sign_of_neg (show v < 0 by linarith)]; ring
  · rw [Real.sign_of_pos h, Real.sign_of_neg h', Real.sign_of_pos (show 0 < v by linarith)]; ring
  · rw [Real.sign_of_pos h, Real.sign_of_pos h']; ring

/-- The probability of a change is a correlation with odd predictions from the mask. -/
theorem peres (p : ℝ) {a : Fin n → ℝ} (ha : ∀ x, lin a x ≠ 0) :
    1 - stab (1 - 2 * p) (fun x => Real.sign (lin a x)) = 2 * EI p fun I => Ex fun x => Real.sign (lin a x) * Real.sign (lin (restr a I) x) := by
  rw [← stab_flip, ← EI_const (n := n) (p := p) 1, ← EI_sub, ← EI_mul_left]
  refine EI_congr fun I => ?_
  set f : Cube n → ℝ := fun x => Real.sign (lin a x)
  set m : Cube n → ℝ := fun x => Real.sign (lin (restr a I) x) with hm
  have hflip : ∀ x, m (flip I x) = -m x := fun x => by
    have e : restr (restr a I) I = restr a I := by funext i; simp only [restr]; split_ifs <;> rfl
    simp only [hm]; rw [lin_flip, e, show ∀ y : ℝ, y - 2 * y = -y by intro; ring, Real.sign_neg]
  have e : ∀ x, 1 - f x * f (flip I x) = f x * m x - f (flip I x) * m x := fun x => by
    have h := ha (flip I x)
    simp only [f, hm]; rw [lin_flip] at h ⊢; rw [← sub_mul]; exact sign_flip_identity _ _ (ha x) h
  have h := Ex_congr e
  have h' := Ex_equiv (flip I) fun x => f x * m x
  simp only [hflip, mul_neg, Ex_neg] at h'
  rw [Ex_sub, Ex_const, Ex_sub] at h
  change 1 - (Ex fun x => f x * f (flip I x)) = 2 * Ex fun x => f x * m x
  linarith

/-- `1 - 2 G(√p) = G(1 - 2 p)`. -/
theorem G_double (h0 : 0 ≤ p) (h1 : p ≤ 1) : G (1 - 2 * p) = 1 - 2 * G √p := by
  have hs : √p ≤ 1 := sqrt_le_one.2 h1
  have e1 := sin_arcsin (by linarith [sqrt_nonneg p]) hs
  have h2 := arcsin_nonneg.2 (sqrt_nonneg p)
  have h3 := arcsin_le_pi_div_two √p
  have e : arcsin (1 - 2 * p) = π / 2 - 2 * arcsin √p := by
    have h4 : 1 - 2 * p = sin (π / 2 - 2 * arcsin √p) := by rw [sin_pi_div_two_sub, cos_two_mul', cos_sq', e1, sq_sqrt h0]; ring
    rw [h4, arcsin_sin (by linarith) (by linarith)]
  rw [G, G, e]; field_simp

/-- Strict homogeneous halfspaces. -/
theorem stab_strict {p₀ : ℝ} (h : ErasureStatement.oddFamily p₀) (h1 : p₀ ≤ 1) (hp : 0 < p) (hp0 : p ≤ p₀) {a : Fin n → ℝ} (ha : ∀ x, lin a x ≠ 0) :
    G (1 - 2 * p) < stab (1 - 2 * p) fun x => Real.sign (lin a x) := by
  have hsg : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> simp
  have h2 := h n p hp hp0 (fun x => Real.sign (lin a x)) (fun x => ?_) (fun x => hsg _) (fun I x => Real.sign (lin (restr a I) x)) (fun I x => hsg _) fun I x y hxy => ?_
  · simp only [prob_eq, mean_eq] at h2
    have h3 := peres p ha
    rw [G_double hp.le (hp0.trans h1)]
    change EI p _ < G √p at h2
    linarith
  · change Real.sign (lin a (opp x)) = _
    rw [← Real.sign_neg]; congr 1; simp [lin, opp, sg_not]
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [hxy i hi]
    · simp [restr, hi]

/-! ## The odd lift -/

/-- The odd function on one more coordinate. -/
def lift (f : Cube n → ℝ) (x : Cube (n + 1)) : ℝ := if x 0 then f (Fin.tail x) else -f (opp (Fin.tail x))

theorem opp_opp (x : Cube n) : opp (opp x) = x := by funext i; simp [opp]

theorem lift_pos (f : Cube n → ℝ) (x : Cube n) : lift f (Fin.cons true x) = f x := by simp [lift]

theorem lift_neg (f : Cube n → ℝ) (x : Cube n) : lift f (Fin.cons false (opp x)) = -f x := by simp [lift, opp_opp]

theorem Ex_pair (F : Cube (n + 1) → ℝ) : Ex F = Ex fun x : Cube n => (F (Fin.cons true x) + F (Fin.cons false (opp x))) / 2 := by
  have := Ex_equiv oppE fun x : Cube n => F (Fin.cons false x)
  change (Ex fun x => F (Fin.cons false (opp x))) = _ at this
  rw [Ex_succ, Ex_div, Ex_add, Ex_div, Ex_add, this]

theorem kernel_cons (r : ℝ) (b c : Bool) (x y : Cube n) :
    kernel r (Fin.cons b x) (Fin.cons c y) = (1 + r * sg b * sg c) * kernel r x y := by simp [kernel, Fin.prod_univ_succ]

theorem kernel_neg_left (r : ℝ) (x y : Cube n) : kernel r (opp x) y = kernel (-r) x y := by
  simp only [kernel, opp, sg_not, mul_neg, neg_mul]

theorem kernel_neg_right (r : ℝ) (x y : Cube n) : kernel r x (opp y) = kernel (-r) x y := by rw [kernel_comm, kernel_neg_left, kernel_comm]

theorem stab_lift (r : ℝ) (f : Cube n → ℝ) : stab r (lift f) = (1 + r) / 2 * stab r f - (1 - r) / 2 * stab (-r) f := by
  simp only [stab_eq_kernel]
  rw [Ex_pair]
  simp only [← Ex_mul_left, ← Ex_sub]
  refine Ex_congr fun x => ?_
  rw [Ex_pair, Ex_pair, ← Ex_add, ← Ex_div]
  refine Ex_congr fun y => ?_
  simp only [kernel_cons, lift_pos, lift_neg, kernel_neg_left, kernel_neg_right, neg_neg, show sg true = 1 from rfl, show sg false = -1 from rfl]
  ring

theorem stab_lift_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (f : Cube n → ℝ) : stab r (lift f) ≤ stab r f := by
  have h : 0 ≤ stab r f + stab (-r) f := by
    rw [stab, stab, ← sum_add_distrib]
    refine sum_nonneg fun A _ => ?_
    rw [← add_mul]
    refine mul_nonneg ?_ (sq_nonneg _)
    have e := neg_le_abs ((-r) ^ A.card)
    rw [abs_pow, abs_neg, abs_of_nonneg hr] at e
    linarith
  rw [stab_lift]
  linarith [mul_nonneg (sub_nonneg.mpr hr') h]

theorem lin_opp (a : Fin n → ℝ) (x : Cube n) : lin a (opp x) = -lin a x := by simp [lin, opp, sg_not]

theorem lin_lift (a : Fin n → ℝ) (s : ℝ) (x : Cube (n + 1)) :
    lin (Fin.cons (-s) a) x = if x 0 then lin a (Fin.tail x) - s else -(lin a (opp (Fin.tail x)) - s) := by
  have e := lin_cons (Fin.cons (-s) a : Fin (n + 1) → ℝ) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at e
  rw [e, lin_opp]
  cases x 0 <;> simp [sg]; ring

/-- Move the threshold, so that there are no ties and the values stay the same. -/
theorem threshold_shift (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∃ s' : ℝ, (∀ x, lin a x ≠ s') ∧ threshold a s b = fun x => Real.sign (lin a x - s') := by
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
    have : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
      rw [eventually_all]
      intro x
      by_cases hx : lin a x = s
      · exact Eventually.of_forall fun τ h => absurd hx h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hx))] with τ hτ _ using hτ.2
    obtain ⟨τ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨τ, h2, h1⟩
  have key : ∀ x, lin a x - (s - b * τ) ≠ 0 ∧ threshold a s b x = Real.sign (lin a x - (s - b * τ)) := fun x => by
    rw [threshold, show lin a x - (s - b * τ) = (lin a x - s) + b * τ by ring]
    split_ifs with hx
    · rw [hx, sub_self, zero_add]
      rcases hb with rfl | rfl
      · exact ⟨by linarith, by rw [Real.sign_of_pos (by linarith)]⟩
      · exact ⟨by linarith, by rw [Real.sign_of_neg (by linarith)]⟩
    · have h1 := hτ' x hx
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hx) with h2 | h2
      · rw [abs_of_neg h2] at h1
        have h3 : lin a x - s + b * τ < 0 := by rcases hb with rfl | rfl <;> linarith
        exact ⟨h3.ne, by rw [Real.sign_of_neg h2, Real.sign_of_neg h3]⟩
      · rw [abs_of_pos h2] at h1
        have h3 : 0 < lin a x - s + b * τ := by rcases hb with rfl | rfl <;> linarith
        exact ⟨h3.ne', by rw [Real.sign_of_pos h2, Real.sign_of_pos h3]⟩
  exact ⟨s - b * τ, fun x => sub_ne_zero.1 (key x).1, funext fun x => (key x).2⟩

/-- The corollary. -/
theorem halfspaceBound_of {p₀ : ℝ} (h : ErasureStatement.oddFamily p₀) (h1 : p₀ ≤ 1 / 2) : ErasureStatement.halfspaceBound (1 - 2 * p₀) := by
  intro r hr0 hr1 n a s b hb
  obtain ⟨s', hs, he⟩ := threshold_shift a s b hb
  set c : Fin (n + 1) → ℝ := Fin.cons (-s') a with hc
  have hne : ∀ x, lin c x ≠ 0 := fun x => by
    rw [hc, lin_lift]; split_ifs
    · exact sub_ne_zero.2 (hs _)
    · exact neg_ne_zero.2 (sub_ne_zero.2 (hs _))
  have h2 := stab_strict (p := (1 - r) / 2) h (by linarith) (by linarith) (by linarith) hne
  rw [show 1 - 2 * ((1 - r) / 2) = r by ring] at h2
  have h3 : (fun x => Real.sign (lin c x)) = lift fun x => Real.sign (lin a x - s') := by
    funext x; rw [hc, lin_lift, lift]; split_ifs
    · rfl
    · rw [Real.sign_neg]
  rw [h3] at h2
  have h4 := h2.trans_le (stab_lift_le (by linarith) hr1.le _)
  rw [← he] at h4
  exact h4

end
end Halfspace.Erasure

import Common.Interfaces

/-! # The conditional mean as a mean over the cube; its monotonicity -/
namespace Halfspace.Erasure.OP
open Real Finset Noise ErasureStatement
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- `x` on `I`, `y` elsewhere. -/
def mix (I : Finset (Fin n)) (x y : Cube n) : Cube n := fun i => if i ∈ I then x i else y i

theorem card_mix (I : Finset (Fin n)) (x z : Cube n) (hz : ∀ i ∈ I, z i = x i) : #{y : Cube n | mix I x y = z} = 2 ^ I.card := by
  have : (univ.filter fun y : Cube n => mix I x y = z) = Fintype.piFinset fun i => if i ∈ I then (univ : Finset Bool) else {z i} := by
    ext y; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, mix]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ I <;> simp [h]
    exact (hz i h).symm
  rw [this, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ I then (univ : Finset Bool) else {z i}).card = if i ∈ I then 2 else 1 := fun i => by split_ifs <;> simp
  simp only [this]; rw [prod_ite]; simp

theorem sum_mix (I : Finset (Fin n)) (x : Cube n) (f : Cube n → ℝ) : ∑ y, f (mix I x y) = 2 ^ I.card * ∑ z with ∀ i ∈ I, z i = x i, f z := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter fun z : Cube n => ∀ i ∈ I, z i = x i) (g := mix I x)
    (fun y _ => mem_filter.2 ⟨mem_univ _, fun i hi => by simp [mix, hi]⟩), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, card_mix I x z (mem_filter.1 hz).2, nsmul_eq_mul]
  push_cast; ring

theorem condMean_eq (f : Cube n → ℝ) (I : Finset (Fin n)) (x : Cube n) : condMean f I x = Ex fun y => f (mix I x y) := by
  have h1 := sum_mix I x fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_pi_const, Fintype.card_bool, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  rw [Ex, sum_mix, h1, condMean, mul_div_mul_left _ _ (by positivity)]

theorem condMean_mono {f : Cube n → ℝ} (hf : Monotone f) (I : Finset (Fin n)) : Monotone (condMean f I) := fun x x' h => by
  rw [condMean_eq, condMean_eq]
  exact Ex_mono fun y => hf fun i => by unfold mix; split_ifs; exacts [h i, le_rfl]

theorem sign_mono : Monotone Real.sign := fun a b h => by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [Real.sign_of_neg ha]; rcases Real.sign_apply_eq b with h | h | h <;> rw [h] <;> norm_num
  · subst ha; rw [Real.sign_zero]; rcases h.eq_or_lt with h | h
    · rw [← h, Real.sign_zero]
    · rw [Real.sign_of_pos h]; norm_num
  · rw [Real.sign_of_pos ha, Real.sign_of_pos (ha.trans_le h)]

theorem best_pred {f : Cube n → ℝ} (hf : Monotone f) : Pred (best f) :=
  ⟨abs_best f, best_dep f, fun I => sign_mono.comp (condMean_mono hf I)⟩

/-- The linear coefficients of a monotone function are not negative. -/
theorem coeff_mono {g : Cube n → ℝ} (hg : Monotone g) (i : Fin n) : 0 ≤ coeff g {i} := by
  have h1 : coeff g {i} = Ex fun x => g (fl i x) * sg (fl i x i) := by rw [coeff_single, Ex_equiv (fl i) fun x => g x * sg (x i)]
  have h2 : 2 * coeff g {i} = Ex fun x => g x * sg (x i) + g (fl i x) * sg (fl i x i) := by
    rw [Ex_add, ← h1, ← coeff_single]; ring
  have h3 : 0 ≤ 2 * coeff g {i} := by
    rw [h2]; refine Ex_nonneg fun x => ?_
    have e : sg (fl i x i) = -sg (x i) := by simp [sg, fl]; cases x i <;> simp
    rw [e]
    cases hx : x i
    · have : g x ≤ g (fl i x) := hg fun j => by
        by_cases h : j = i
        · subst h; rw [hx]; exact Bool.false_le _
        · simp [fl, h]
      simp [sg]; linarith
    · have : g (fl i x) ≤ g x := hg fun j => by
        by_cases h : j = i
        · subst h; rw [hx]; exact Bool.le_true _
        · simp [fl, h]
      simp [sg]; linarith
  linarith

theorem Phi_EQ (p : ℝ) (f : Cube n → ℝ) : Phi p f = EQ p fun I x => f x * best f I x := by
  rw [Phi_eq]; simp only [prob_eq, mean_eq]; rfl

end
end Halfspace.Erasure.OP

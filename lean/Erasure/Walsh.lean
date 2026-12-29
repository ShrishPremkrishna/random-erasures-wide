import Erasure.Defs

/-! # Walsh coefficients: inversion, Parseval, the noise operator and the functions `H v` (Sections 2 and 3)

`T_one`, `parseval` and `walsh_fl` follow `Noise/NearWalsh.lean` of the public repository. -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ}

theorem kernel_one (x y : Cube n) : kernel 1 x y = if x = y then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp only [kernel, one_mul, sg_mul_self]; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sg]

theorem T_one (f : Cube n → ℝ) (x : Cube n) : T 1 f x = f x := by
  simp [T, Ex, kernel_one]

/-- Inversion. -/
theorem synth_coeff (f : Cube n → ℝ) : synth (coeff f) = f := by
  funext x; rw [← T_one f x, T_expand, synth]
  exact sum_congr rfl fun A _ => by rw [one_pow]; ring

theorem walsh_empty (x : Cube n) : walsh ∅ x = 1 := by simp [walsh]

theorem walsh_single (i : Fin n) (x : Cube n) : walsh {i} x = sg (x i) := by simp [walsh]

theorem coeff_walsh (A B : Finset (Fin n)) : coeff (walsh A) B = if A = B then 1 else 0 := by
  have e : ∀ x : Cube n, walsh A x * walsh B x = ∏ i, (if i ∈ A then sg (x i) else 1) * (if i ∈ B then sg (x i) else 1) := fun x => by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  rw [coeff, Ex_congr e, Ex_prod fun i b => (if i ∈ A then sg b else 1) * (if i ∈ B then sg b else 1)]
  split_ifs with h
  · subst h; refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi, sg]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by by_contra hc; push Not at hc; exact h (Finset.ext hc)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all [sg]

theorem coeff_synth (L : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : coeff (synth L) A = L A := by
  simp only [coeff, synth, sum_mul]
  rw [Ex_sum univ fun B x => L B * walsh B x * walsh A x]
  have : ∀ B, Ex (fun x => L B * walsh B x * walsh A x) = L B * if B = A then 1 else 0 := fun B => by
    rw [← coeff_walsh, coeff, ← Ex_mul_left]; exact Ex_congr fun x => by ring
  simp [this]

theorem parseval (f g : Cube n → ℝ) : Ex (fun x => f x * g x) = ∑ A : Finset (Fin n), coeff f A * coeff g A := by
  conv_lhs => rw [← synth_coeff g]
  simp only [synth, mul_sum]
  rw [Ex_sum univ fun A x => f x * (coeff g A * walsh A x)]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rw [coeff]
  rw [← Ex_mul_right]; exact Ex_congr fun x => by ring

theorem Ex_sq_eq (f : Cube n → ℝ) : Ex (fun x => f x ^ 2) = ∑ A : Finset (Fin n), coeff f A ^ 2 := by
  simp only [sq]; exact parseval f f

theorem nrm_sq (f : Cube n → ℝ) : nrm f ^ 2 = ∑ A : Finset (Fin n), coeff f A ^ 2 := by
  rw [nrm, sq_sqrt (Ex_nonneg fun x => sq_nonneg _), Ex_sq_eq]

theorem coeff_single (f : Cube n → ℝ) (i : Fin n) : coeff f {i} = Ex fun x => f x * sg (x i) := by simp [coeff, walsh]

theorem coeff_empty (f : Cube n → ℝ) : coeff f ∅ = Ex f := by simp [coeff, walsh]

theorem coeff_sub (f g : Cube n → ℝ) (A : Finset (Fin n)) : coeff (fun x => f x - g x) A = coeff f A - coeff g A := by
  simp only [coeff, sub_mul]; exact Ex_sub _ _

theorem coeff_T (t : ℝ) (f : Cube n → ℝ) (A : Finset (Fin n)) : coeff (T t f) A = t ^ A.card * coeff f A := by
  have : T t f = synth fun A => t ^ A.card * coeff f A := by
    funext x; rw [T_expand, synth]; exact sum_congr rfl fun A _ => by ring
  rw [this, coeff_synth]

theorem abs_walsh (A : Finset (Fin n)) (x : Cube n) : |walsh A x| = 1 := by simp [walsh, abs_prod, abs_sg]

theorem abs_coeff_le {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (A : Finset (Fin n)) : |coeff f A| ≤ 1 := by
  refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans (Ex_const 1).le)
  rw [abs_mul, abs_walsh, mul_one]; exact hf x

theorem energy_le_one {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) : ∑ A, coeff f A ^ 2 ≤ 1 := by
  rw [← Ex_sq_eq]; exact (Ex_mono fun x => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf x)).trans (Ex_const 1).le

theorem walsh_fl {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (x : Cube n) : walsh A (fl i x) = -walsh A x := by
  rw [walsh, walsh, ← mul_prod_erase A _ hi, ← mul_prod_erase A _ hi, sg_fl, ite_eq_left rfl, neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (ne_of_mem_erase hj)]

/-- `g` depends only on the coordinates in `I`. -/
def Dep (I : Finset (Fin n)) (g : Cube n → ℝ) : Prop := ∀ x y : Cube n, (∀ i ∈ I, x i = y i) → g x = g y

theorem coeff_dep {I A : Finset (Fin n)} {g : Cube n → ℝ} (hg : Dep I g) (h : ¬ A ⊆ I) : coeff g A = 0 := by
  obtain ⟨i, hi, hI⟩ := not_subset.1 h
  have e := Ex_equiv (fl i) fun x => g x * walsh A x
  have h1 : ∀ x, g (fl i x) * walsh A (fl i x) = -(g x * walsh A x) := fun x => by
    rw [walsh_fl hi, hg (fl i x) x fun j hj => by
      have : j ≠ i := fun h => hI (h ▸ hj)
      simp [fl, this], mul_neg]
  rw [Ex_congr h1, Ex_neg] at e
  rw [coeff]; linarith

/-- `opp` as a permutation. -/
def oppE : Cube n ≃ Cube n where
  toFun := opp
  invFun := opp
  left_inv x := by funext i; simp [opp]
  right_inv x := by funext i; simp [opp]

theorem walsh_opp (A : Finset (Fin n)) (x : Cube n) : walsh A (opp x) = (-1) ^ A.card * walsh A x := by
  simp only [walsh, opp, sg_not, prod_neg]

theorem coeff_odd {f : Cube n → ℝ} (hf : ∀ x, f (opp x) = -f x) {A : Finset (Fin n)} (hA : Even A.card) : coeff f A = 0 := by
  have e := Ex_equiv oppE fun x => f x * walsh A x
  have h1 : ∀ x, f (oppE x) * walsh A (oppE x) = -(f x * walsh A x) := fun x => by
    change f (opp x) * walsh A (opp x) = _
    rw [walsh_opp, hf, hA.neg_one_pow]; ring
  rw [Ex_congr h1, Ex_neg] at e
  rw [coeff]; linarith

/-! ## The functions `H v` -/

theorem coeff_H (v : Fin n → ℝ) (A : Finset (Fin n)) : coeff (H v) A = Hc v A := coeff_synth _ _

theorem Hc_mul (t : ℝ) (v : Fin n → ℝ) (A : Finset (Fin n)) : Hc (fun i => t * v i) A = t ^ A.card * Hc v A := by
  simp only [Hc, prod_mul_distrib, prod_const]; ring

theorem H_mul (t : ℝ) (v : Fin n → ℝ) : H (fun i => t * v i) = T t (H v) := by
  funext x; rw [T_expand, H, synth]
  exact sum_congr rfl fun A _ => by rw [Hc_mul, coeff_H]; ring

theorem gam_even {j : ℕ} (h : Even j) : gam j = 0 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih => rw [show k + 1 + (k + 1) = k + k + 2 by ring, gam, ih, mul_zero]

theorem Hc_even (v : Fin n → ℝ) {A : Finset (Fin n)} (h : Even A.card) : Hc v A = 0 := by rw [Hc, gam_even h, zero_mul]

theorem Hc_single (v : Fin n → ℝ) (i : Fin n) : Hc v {i} = k0 * v i := by simp [Hc, gam]

theorem Hc_restr (v : Fin n → ℝ) (I A : Finset (Fin n)) : Hc (restr v I) A = if A ⊆ I then Hc v A else 0 := by
  split_ifs with h
  · rw [Hc, Hc]; congr 1; exact prod_congr rfl fun i hi => by simp [restr, h hi]
  · obtain ⟨i, hi, hI⟩ := not_subset.1 h
    rw [Hc, prod_eq_zero hi (by simp [restr, hI]), mul_zero]

/-- The sets of a sum are the empty one, the singletons and the sets with at least two elements. -/
theorem sum_sets (F : Finset (Fin n) → ℝ) :
    ∑ A, F A = F ∅ + ∑ i, F {i} + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), F A := by
  have e : univ.filter (fun A : Finset (Fin n) => ¬ 2 ≤ A.card) = insert ∅ (univ.image fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, not_le, mem_insert, mem_image]
    constructor
    · intro h
      rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h | h
      · exact Or.inl (card_eq_zero.mp (by omega))
      · obtain ⟨i, hi⟩ := card_eq_one.mp h
        exact Or.inr ⟨i, hi.symm⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  rw [← sum_filter_not_add_sum_filter univ (fun A : Finset (Fin n) => 2 ≤ A.card) F, e,
    sum_insert (by simp), sum_image fun i _ j _ h => singleton_injective h]

end
end Halfspace.Erasure

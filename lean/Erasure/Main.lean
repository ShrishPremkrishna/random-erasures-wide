import Erasure.Assembly
import Erasure.Statement

/-! # The reduction (Section 2) and the two theorems, from the inputs -/
namespace Halfspace.Erasure
open Real Finset Noise
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The reduction: the length of the level-one part of the averaged predictor. -/
theorem level_one_large (hp : 0 < p) (hp1 : p ≤ 1 / 2000) {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) (h0 : coeff f ∅ = 0) (hc : G √p ≤ EI p fun I => Ex fun x => f x * g I x) :
    (2 / π - p) ^ 2 ≤ ∑ i, qc p g {i} ^ 2 := by
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hd1 : √p ≤ 1 := by rw [sqrt_le_one]; linarith
  have h1 := (G_ge hd.le hd1).trans hc
  rw [corr_eq hp] at h1
  set u : Finset (Fin n) → ℝ := fun A => if A = ∅ then 0 else √p ^ (A.card - 1) * qc p g A with hu
  have h2 : ∑ A, √p ^ A.card * (coeff f A * qc p g A) = √p * ∑ A, coeff f A * u A := by
    rw [mul_sum]; refine sum_congr rfl fun A _ => ?_
    rw [hu]; simp only
    split_ifs with h
    · rw [h, h0]; ring
    · have : √p ^ A.card = √p * √p ^ (A.card - 1) := by
        rw [← pow_succ']; congr 1; have := card_pos.2 (ne_empty_iff_nonempty.1 h); omega
      rw [this]; ring
  rw [h2, mul_comm] at h1
  have h3 : 2 / π ≤ ∑ A, coeff f A * u A := le_of_mul_le_mul_left h1 hd
  have h4 := sum_mul_sq_le_sq_mul_sq univ (coeff f) u
  have h5 := energy_le_one hf
  have hu2 : ∑ A, u A ^ 2 ≤ ∑ i, qc p g {i} ^ 2 + p := by
    rw [sum_sets]
    have e0 : u ∅ = 0 := by simp [hu]
    have e1 : ∀ i, u {i} = qc p g {i} := fun i => by simp [hu]
    rw [e0]; simp only [e1]
    have h6 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), u A ^ 2 ≤ p * ∑ A, qc p g A ^ 2 := by
      rw [mul_sum]
      refine (sum_le_sum fun A hA => ?_).trans (sum_le_univ_sum_of_nonneg fun A => by positivity)
      have hA := (mem_filter.1 hA).2
      have hne : A ≠ ∅ := fun h => by rw [h] at hA; simp at hA
      rw [hu]; simp only [hne, ite_false]
      rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, hd2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc p ^ (A.card - 1) ≤ p ^ 1 := pow_le_pow_of_le_one hp.le (by linarith) (by omega)
        _ = p := pow_one p
    have h7 := sum_qc_sq hp (by linarith) hg dep
    nlinarith
  have hK := K_gt
  have h8 : (2 / π) ^ 2 ≤ (∑ A, coeff f A * u A) ^ 2 := by gcongr
  have h9 : 0 ≤ ∑ A, u A ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h10 : (∑ A, coeff f A ^ 2) * ∑ A, u A ^ 2 ≤ 1 * ∑ A, u A ^ 2 := by gcongr
  have h11 : 0 ≤ p * (2 * (2 / π) - 1 - p) := mul_nonneg hp.le (by linarith)
  linarith

/-- Both theorems from the inputs. -/
theorem erasure (h : Inputs) (hp : 0 < p) {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ I x, |g I x| ≤ 1) (dep : ∀ I, Dep I (g I)) (h0 : coeff f ∅ = 0) (hc : Case p f) :
    EI p (fun I => Ex fun x => f x * g I x) < G √p := by
  by_contra hcon; push Not at hcon
  have hp1 : p ≤ 1 / 2000 := by rcases hc with hc | hc; · linarith
                                · linarith [hc.1]
  have h1 := level_one_large hp hp1 hf hg dep h0 hcon
  have hK := K_gt
  set Q := ∑ i, qc p g {i} ^ 2
  have hQ : 0.4 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hs := sqrt_pos.2 hQ0
  have hs2 := sq_sqrt hQ0.le
  have hk := k0_pos
  refine absurd (Setup.contra (v := fun i => qc p g {i} / √Q) (lam := √Q / k0) ⟨hp, hp1, hf, hg, dep, ?_, fun i => ?_, fun i => ?_, ?_⟩ h h0 hc) (not_lt.2 hcon)
  · simp only [div_pow, ← sum_div, hs2]; exact div_self hQ0.ne'
  · field_simp
  · simp only [div_pow, hs2]
    rw [div_le_iff₀ hQ0]
    have := qc_single_le hp (by linarith) hg dep i
    nlinarith
  · rw [mul_div_cancel₀ _ hk.ne']
    exact le_sqrt_of_sq_le h1

/-! ## The statements in terms of mathlib -/
open ErasureStatement

theorem mean_eq (F : Cube n → ℝ) : mean F = Ex F := rfl

theorem prob_eq (p : ℝ) (I : Finset (Fin n)) : prob p I = mu p I := (mu_eq p I).symm

theorem balancedFamily_of (h : Inputs) : balancedFamily (1 / 40000) := fun n p h0 h1 f hf0 hf g hg dep => by
  simp only [prob_eq, mean_eq] at *
  exact erasure h h0 hf hg dep (by rw [coeff_empty]; exact hf0) (Or.inl h1)

theorem oddFamily_of (h : Inputs) : oddFamily (1 / 5000) := fun n p h0 h1 f hf0 hf g hg dep => by
  simp only [prob_eq, mean_eq]
  have ho : ∀ x, f (opp x) = -f x := hf0
  exact erasure h h0 hf hg dep (coeff_odd ho (by simp)) (Or.inr ⟨h1, fun A hA => coeff_odd ho (by rw [hA]; exact even_two)⟩)

/-- The predictor that attains the conditional mean. -/
def best (f : Cube n → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := Real.sign (condMean f I x)

theorem condMean_dep (f : Cube n → ℝ) (I : Finset (Fin n)) : Dep I (condMean f I) := fun x y h => by
  have : ∀ z : Cube n, (∀ i ∈ I, z i = x i) ↔ ∀ i ∈ I, z i = y i := fun z => forall₂_congr fun i hi => by rw [h i hi]
  simp only [condMean, this]

/-- The tower property. -/
theorem mean_condMean (f : Cube n → ℝ) {I : Finset (Fin n)} {s : Cube n → ℝ} (hs : Dep I s) :
    mean (fun x => condMean f I x * s x) = mean fun x => f x * s x := by
  unfold mean; congr 1
  set N : Cube n → ℝ := fun x => (#{y : Cube n | ∀ i ∈ I, y i = x i} : ℝ) with hN
  have hN0 : ∀ x, N x ≠ 0 := fun x => by
    rw [hN]; simp only; rw [Nat.cast_ne_zero, card_ne_zero]; exact ⟨x, by simp⟩
  have hNd : ∀ x y : Cube n, (∀ i ∈ I, y i = x i) → N x = N y := fun x y h => by
    have : ∀ z : Cube n, (∀ i ∈ I, z i = x i) ↔ ∀ i ∈ I, z i = y i := fun z => forall₂_congr fun i hi => by rw [h i hi]
    simp only [hN, this]
  have e1 : ∀ x, condMean f I x * s x = ∑ y, if ∀ i ∈ I, y i = x i then f y * s y / N y else 0 := fun x => by
    rw [condMean, ← sum_filter, sum_div, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hy := (mem_filter.1 hy).2
    change f y / N x * s x = _
    rw [hNd x y hy, hs x y fun i hi => (hy i hi).symm]; ring
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : ((univ.filter fun x : Cube n => ∀ i ∈ I, y i = x i).card : ℝ) = N y := by
    rw [hN]; simp only; congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
    exact forall₂_congr fun i _ => eq_comm
  rw [this]; field_simp [hN0 y]

theorem Phi_eq (p : ℝ) (f : Cube n → ℝ) : Phi p f = ∑ I, prob p I * mean fun x => f x * best f I x := by
  refine sum_congr rfl fun I _ => ?_
  rw [← mean_condMean f (s := best f I) fun x y h => by rw [best, best, condMean_dep f I x y h]]
  congr 2; funext x
  rw [best]
  rcases lt_trichotomy (condMean f I x) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

theorem abs_best (f : Cube n → ℝ) (I : Finset (Fin n)) (x : Cube n) : |best f I x| ≤ 1 := by
  rw [best]; rcases Real.sign_apply_eq (condMean f I x) with h | h | h <;> rw [h] <;> simp

theorem best_dep (f : Cube n → ℝ) (I : Finset (Fin n)) : Dep I (best f I) := fun x y h => by rw [best, best, condMean_dep f I x y h]

theorem balancedMean_of {p₁ : ℝ} (h : balancedFamily p₁) : balancedMean p₁ := fun n p h0 h1 f hf0 hf => by
  rw [Phi_eq]; exact h n p h0 h1 f hf0 hf (best f) (abs_best f) (best_dep f)

theorem oddMean_of {p₀ : ℝ} (h : oddFamily p₀) : oddMean p₀ := fun n p h0 h1 f hf0 hf => by
  rw [Phi_eq]; exact h n p h0 h1 f hf0 hf (best f) (abs_best f) (best_dep f)

end
end Halfspace.Erasure

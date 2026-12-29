import Common.Pert

/-! # The perturbation at one frequency with deletion probability `θ` (a copy of `Common/Pert.lean`, where it is `1/4`); `p = 1` is the cube -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p θ : ℝ}

/-- The coefficients kept when `R` is withheld, each coordinate with probability `θ`. -/
def keepT (θ : ℝ) (c : Finset (Fin n) → ℝ) (R S : Finset (Fin n)) : ℝ := if Disjoint S R then c S / (1 - θ) ^ S.card else 0

/-- The mean over the withheld sets gives the coefficient back. -/
theorem EI_keepT (h1 : θ < 1) (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : EI θ (fun R => keepT θ c R S) = c S := by
  have h : ∀ R, keepT θ c R S = c S * ∏ i, if i ∈ R then (if i ∈ S then (0 : ℝ) else 1) else if i ∈ S then (1 - θ)⁻¹ else 1 := fun R => by
    rw [keepT]; split_ifs with h
    · have : ∀ i, (if i ∈ R then (if i ∈ S then (0 : ℝ) else 1) else if i ∈ S then (1 - θ)⁻¹ else 1) = if i ∈ S then (1 - θ)⁻¹ else 1 := fun i => by
        by_cases h1 : i ∈ R <;> by_cases h2 : i ∈ S <;> simp [h1, h2]
        exact (disjoint_left.1 h h2 h1).elim
      simp only [this, prod_ite_mem, univ_inter, prod_const]
      rw [div_eq_mul_inv, ← inv_pow]
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 h
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi', ite_eq_left hi]), mul_zero]
  rw [EI_congr h, EI_mul_left, EI_prod, prod_eq_one fun i _ => ?_, mul_one]
  have : 1 - θ ≠ 0 := by linarith
  split_ifs
  · field_simp; ring
  · ring

/-- The withheld factor against the survival of `S`. -/
theorem EI_withheldT (θ : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) :
    EI θ (fun R => if Disjoint S R then ∏ i ∈ R, a i else 0) = (1 - θ) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - a i) * θ) := by
  have h : ∀ R : Finset (Fin n), (if Disjoint S R then ∏ i ∈ R, a i else 0) = ∏ i, if i ∈ R then (if i ∈ S then (0 : ℝ) else a i) else 1 := fun R => by
    split_ifs with h
    · rw [prod_ite, prod_const_one, mul_one]
      have : univ.filter (· ∈ R) = R := by ext; simp
      rw [this]; exact prod_congr rfl fun i hi => by rw [ite_eq_right fun h' => disjoint_left.1 h h' hi]
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 h
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi', ite_eq_left hi])]
  rw [EI_congr h, EI_prod, ← prod_mul_prod_compl S, ← compl_eq_univ_sdiff]
  congr 1
  · rw [prod_congr rfl fun i hi => by rw [ite_eq_left hi], prod_const]; congr 1; ring
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.1 hi)]; ring

/-- The coefficient of `δ²`. -/
def JcT (θ p : ℝ) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∑ S, c S ^ 2 / (1 - θ) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - |ph p (t * v i)|) * θ)

/-- The pointwise comparison at one frequency. -/
theorem freqT (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (δ t : ℝ) :
    phi p v t - t * δ * (EQ p fun I x => Po p c I x * sin (t * zq p v I x)) - t ^ 2 * δ ^ 2 / 2 * JcT θ p v c t ≤
      EI θ fun R => EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keepT θ c R) I x)) := by
  have hz : ∀ I x, t * zq p v I x = ∑ j, t * v j * Yv p I x j := fun I x => by
    rw [zq_eq, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hphi : (EQ p fun I x => cos (t * zq p v I x)) = phi p v t := by
    have h := EQ_coords (p := p) (fun j => t * v j) (fun β _ => cos β) (fun β s w => by simp only [cos_add, cos_sub]; ring) (W := fun _ _ => 0) univ fun i _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [sdiff_self, sum_empty, cos_zero, EQ_const, mul_one, bot_eq_empty] at h
    rw [phi, ← h]; exact EQ_congr fun I x => by rw [hz]
  -- one withheld set
  have one : ∀ R : Finset (Fin n), phi p v t - t * δ * (EQ p fun I x => Po p (keepT θ c R) I x * sin (t * zq p v I x))
      - t ^ 2 * δ ^ 2 / 2 * (∏ i ∈ R, |ph p (t * v i)|) * ∑ S, keepT θ c R S ^ 2 ≤ EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keepT θ c R) I x)) := fun R => by
    set W : Finset (Fin n) → Cube n → ℝ := fun I x => t * δ * Po p (keepT θ c R) I x with hW
    have free : ∀ i ∈ R, Free i W := fun i hi => by
      have h1 : ∀ S, Free i fun I x => keepT θ c R S * YS p S I x := fun S => by
        by_cases h : Disjoint S R
        · have hS : i ∉ S := fun h' => disjoint_left.1 h h' hi
          exact ⟨fun I x => congrArg (keepT θ c R S * ·) ((free_YS (p := p) hS).1 I x), fun I x => congrArg (keepT θ c R S * ·) ((free_YS (p := p) hS).2 I x)⟩
        · simp only [keepT, ite_eq_right h, zero_mul]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact ⟨fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).1 I x], fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).2 I x]⟩
    have e1 := EQ_coords (p := p) (fun j => t * v j) rem rem_add R free
    have e2 : (EQ p fun I x => rem (∑ j, t * v j * Yv p I x j) (W I x)) =
        (EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keepT θ c R) I x))) - phi p v t + t * δ * EQ p fun I x => Po p (keepT θ c R) I x * sin (t * zq p v I x) := by
      rw [← hphi, ← EQ_mul_left, ← EQ_sub, ← EQ_add]
      refine EQ_congr fun I x => ?_
      simp only [← hz, rem, hW]
      rw [show t * zq p v I x + t * δ * Po p (keepT θ c R) I x = t * (zq p v I x + δ * Po p (keepT θ c R) I x) by ring]; ring
    have e3 : |EQ p fun I x => rem (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x)| ≤ t ^ 2 * δ ^ 2 / 2 * ∑ S, keepT θ c R S ^ 2 := by
      have e4 : (EQ p fun I x => W I x ^ 2 / 2) = t ^ 2 * δ ^ 2 / 2 * ∑ S, keepT θ c R S ^ 2 := by
        rw [← EQ_poly_sq hp, ← EQ_mul_left]; exact EQ_congr fun I x => by simp only [hW, Po]; ring
      rw [← e4, abs_le]
      constructor
      · have := EQ_mono hp.le hp1 fun I x => (abs_le.1 (abs_rem_le (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x))).1
        have h2 := EQ_mul_left (p := p) (fun I x => W I x ^ 2 / 2) (-1)
        simp only [neg_mul, one_mul] at h2; linarith
      · exact EQ_mono hp.le hp1 fun I x => (abs_le.1 (abs_rem_le (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x))).2
    rw [e2] at e1
    have e5 : |(∏ i ∈ R, ph p (t * v i)) * EQ p fun I x => rem (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x)| ≤ (∏ i ∈ R, |ph p (t * v i)|) * (t ^ 2 * δ ^ 2 / 2 * ∑ S, keepT θ c R S ^ 2) := by
      rw [abs_mul, abs_prod]; exact mul_le_mul_of_nonneg_left e3 (prod_nonneg fun _ _ => abs_nonneg _)
    have := (abs_le.1 e5).1
    linarith
  refine le_trans (le_of_eq ?_) (EI_mono hθ0 hθ1.le one)
  rw [EI_sub, EI_sub, EI_const, EI_mul_left]
  congr 1
  · congr 2
    rw [EQ_congr fun I x => by rw [Po, sum_mul], EQ_sum]
    rw [EI_congr fun R => by rw [EQ_congr fun I x => by rw [Po, sum_mul], EQ_sum], EI_sum]
    refine sum_congr rfl fun S _ => ?_
    have h1 : ∀ d : ℝ, (EQ p fun I x => d * YS p S I x * sin (t * zq p v I x)) = d * EQ p fun I x => YS p S I x * sin (t * zq p v I x) := fun d => by
      rw [← EQ_mul_left]; exact EQ_congr fun I x => by ring
    rw [h1, EI_congr fun R => h1 (keepT θ c R S), EI_mul_right, EI_keepT hθ1]
  · rw [EI_congr fun R => by rw [mul_assoc], EI_mul_left]
    congr 1
    rw [JcT, EI_congr fun R => mul_sum _ _ _, EI_sum]
    refine sum_congr rfl fun S _ => ?_
    have h1 : ∀ R : Finset (Fin n), (∏ i ∈ R, |ph p (t * v i)|) * keepT θ c R S ^ 2 = c S ^ 2 / ((1 - θ) ^ S.card) ^ 2 * if Disjoint S R then ∏ i ∈ R, |ph p (t * v i)| else 0 := fun R => by
      rw [keepT]; split_ifs
      · ring
      · ring
    rw [EI_congr h1, EI_mul_left, EI_withheldT]
    have : (1 - θ) ^ S.card ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp

end
end Halfspace.Erasure.Wide

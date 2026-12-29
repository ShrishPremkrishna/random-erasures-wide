import Half.Cube

/-!
# Independent biased bits (Lemmas 6.1 and 6.2)

`Eb τ F` is the mean of `F y` for independent signs `sg (y i)` with mean `τ i`; `Eb 0 = Ex`.
`cen a τ y = ∑ a i (sg (y i) - τ i)` is the centered sum. `stein_id` is the finite integration identity, `conc` the concentration bound.
-/
namespace Halfspace.Analytic
open Real Finset
noncomputable section
variable {n : ℕ}

def ker (τ : Fin n → ℝ) (y : Cube n) : ℝ := ∏ i, (1 + τ i * sg (y i))
def Eb (τ : Fin n → ℝ) (F : Cube n → ℝ) : ℝ := Ex fun y => ker τ y * F y
def cen (a τ : Fin n → ℝ) (y : Cube n) : ℝ := ∑ i, a i * (sg (y i) - τ i)

lemma cen_eq (a τ : Fin n → ℝ) (y : Cube n) : cen a τ y = lin a y - ∑ i, a i * τ i := by
  simp only [cen, lin, mul_sub, sum_sub_distrib]

lemma cen_fl (a τ : Fin n → ℝ) (i : Fin n) (y : Cube n) :
    cen a τ (fl i y) = cen a τ y - 2 * a i * sg (y i) := by
  rw [cen_eq, cen_eq, lin_fl]; ring

lemma Eb_zero (F : Cube n → ℝ) : Eb 0 F = Ex F := by simp [Eb, ker]

section basic
variable (τ : Fin n → ℝ) (F G : Cube n → ℝ) (r : ℝ)
lemma Eb_add : Eb τ (fun y => F y + G y) = Eb τ F + Eb τ G := by simp only [Eb, mul_add, Ex_add]
lemma Eb_sub : Eb τ (fun y => F y - G y) = Eb τ F - Eb τ G := by simp only [Eb, mul_sub, Ex_sub]
lemma Eb_mul : Eb τ (fun y => r * F y) = r * Eb τ F := by simp only [Eb, mul_left_comm _ r, Ex_mul_left]
lemma Eb_const : Eb τ (fun _ => r) = r := by
  rw [Eb, Ex_mul_right, show Ex (ker τ) = 1 from ?_, one_mul]
  unfold ker
  rw [Ex_prod (fun i b => 1 + τ i * sg b)]
  exact prod_eq_one fun i _ => by simp [sg]; ring
lemma Eb_sum {ι : Type*} (s : Finset ι) (F : ι → Cube n → ℝ) :
    Eb τ (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, Eb τ (F i) := by simp only [Eb, mul_sum, Ex_sum]
end basic

variable {τ : Fin n → ℝ} {F G : Cube n → ℝ}

lemma ker_nonneg (hτ : ∀ i, |τ i| ≤ 1) (y : Cube n) : 0 ≤ ker τ y :=
  prod_nonneg fun i _ => by
    have h : |τ i * sg (y i)| ≤ 1 := by simpa only [abs_mul, abs_sg, mul_one] using hτ i
    linarith [(abs_le.mp h).1]

lemma Eb_mono (hτ : ∀ i, |τ i| ≤ 1) (h : ∀ y, F y ≤ G y) : Eb τ F ≤ Eb τ G :=
  Ex_mono fun y => mul_le_mul_of_nonneg_left (h y) (ker_nonneg hτ y)

lemma Eb_nonneg (hτ : ∀ i, |τ i| ≤ 1) (h : ∀ y, 0 ≤ F y) : 0 ≤ Eb τ F :=
  Ex_nonneg fun y => mul_nonneg (ker_nonneg hτ y) (h y)

lemma abs_Eb_le (hτ : ∀ i, |τ i| ≤ 1) (F : Cube n → ℝ) : |Eb τ F| ≤ Eb τ fun y => |F y| := by
  refine (abs_Ex_le _).trans_eq (Ex_congr fun y => ?_)
  rw [abs_mul, abs_of_nonneg (ker_nonneg hτ y)]

/-- The mean of the absolute value is at most one when the second moment is one. -/
lemma Eb_abs_le (hτ : ∀ i, |τ i| ≤ 1) (h : Eb τ (fun y => F y ^ 2) = 1) : Eb τ (fun y => |F y|) ≤ 1 := by
  have h1 := Eb_mono (F := fun y => |F y|) (G := fun y => 1 / 2 * F y ^ 2 + 1 / 2) hτ
    fun y => by nlinarith [sq_nonneg (|F y| - 1), sq_abs (F y)]
  rw [Eb_add τ (fun y => 1 / 2 * F y ^ 2) (fun _ => 1 / 2), Eb_mul, h, Eb_const] at h1
  linarith

/-- Integration over one bit. -/
lemma Eb_bit (τ : Fin n → ℝ) (F : Cube n → ℝ) (i : Fin n) :
    Eb τ (fun y => (sg (y i) - τ i) * F y) =
      (1 - τ i ^ 2) * Eb τ (fun y => sg (y i) * (F y - F (fl i y)) / 2) := by
  have hs (Φ : Cube n → ℝ) : Ex Φ = Ex fun y => (Φ y + Φ (fl i y)) / 2 := by
    rw [Ex_div, Ex_add, Ex_equiv (fl i) Φ]; ring
  rw [← Eb_mul, Eb, Eb, hs, hs (fun y => ker τ y * _)]
  refine Ex_congr fun y => ?_
  have hk (y : Cube n) : ker τ y = (1 + τ i * sg (y i)) * ∏ j ∈ univ.erase i, (1 + τ j * sg (y j)) :=
    (mul_prod_erase univ _ (mem_univ i)).symm
  have he : ∏ j ∈ univ.erase i, (1 + τ j * sg (fl i y j)) = ∏ j ∈ univ.erase i, (1 + τ j * sg (y j)) :=
    prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (ne_of_mem_erase hj)]
  have hf : fl i (fl i y) = y := (fl i).left_inv y
  have hq := sg_sq (y i)
  rw [hk (fl i y), hk y, he, hf, sg_fl i i y, ite_eq_left rfl]
  linear_combination (τ i * (F y + F (fl i y)) / 2 * ∏ j ∈ univ.erase i, (1 + τ j * sg (y j))) * hq

/-- The mean given all bits but one. -/
lemma Eb_cond (τ : Fin n → ℝ) (F : Cube n → ℝ) (i : Fin n) (ht : τ i ^ 2 < 1) :
    Eb τ F = Eb τ fun y => (1 + τ i * sg (y i)) / 2 * F y + (1 - τ i * sg (y i)) / 2 * F (fl i y) := by
  have h := Eb_bit τ F i
  have h2 := Eb_bit τ (fun y => sg (y i) * F y) i
  have hf (y : Cube n) : (sg (y i) * (sg (y i) * F y - sg (fl i y i) * F (fl i y)) / 2) = (F y + F (fl i y)) / 2 := by
    rw [sg_fl, ite_eq_left rfl]; linear_combination (F y + F (fl i y)) / 2 * sg_sq (y i)
  have h3 (y : Cube n) : (sg (y i) - τ i) * (sg (y i) * F y) = F y - τ i * (sg (y i) * F y) := by
    linear_combination F y * sg_sq (y i)
  have h4 (y : Cube n) : (sg (y i) - τ i) * F y = sg (y i) * F y - τ i * F y := by ring
  simp only [hf, h3] at h2
  simp only [h4] at h
  rw [Eb_sub τ F, Eb_mul] at h2
  rw [Eb_sub τ (fun y => sg (y i) * F y), Eb_mul] at h
  have h5 (y : Cube n) : (1 + τ i * sg (y i)) / 2 * F y + (1 - τ i * sg (y i)) / 2 * F (fl i y) =
      (F y + F (fl i y)) / 2 + τ i * (sg (y i) * (F y - F (fl i y)) / 2) := by ring
  simp only [h5]
  rw [Eb_add τ (fun y => (F y + F (fl i y)) / 2), Eb_mul]
  have : (1 - τ i ^ 2) * (Eb τ (fun y => (F y + F (fl i y)) / 2) +
      τ i * Eb τ (fun y => sg (y i) * (F y - F (fl i y)) / 2) - Eb τ F) = 0 := by
    linear_combination -h2 - τ i * h
  linarith [(mul_eq_zero.1 this).resolve_left (sub_pos.2 ht).ne']

/-- The finite integration identity, for two vectors. -/
theorem stein_id (b a τ : Fin n → ℝ) (P : ℝ → ℝ) :
    Eb τ (fun y => cen b τ y * P (cen a τ y)) = ∑ i, Eb τ fun y =>
      b i * (1 - τ i ^ 2) * (sg (y i) * (P (cen a τ y) - P (cen a τ y - 2 * a i * sg (y i))) / 2) := by
  have h1 (y : Cube n) : cen b τ y * P (cen a τ y) =
      ∑ i, b i * ((sg (y i) - τ i) * P (cen a τ y)) := by
    rw [cen, sum_mul]; exact sum_congr rfl fun i _ => by ring
  simp only [h1, Eb_sum, Eb_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Eb_bit τ (fun y => P (cen a τ y)) i, mul_assoc]
  simp only [cen_fl]

/-- The variance of a centered sum. -/
lemma cen_var (a τ : Fin n → ℝ) : Eb τ (fun y => cen a τ y ^ 2) = ∑ i, a i ^ 2 * (1 - τ i ^ 2) := by
  have h1 := stein_id a a τ (fun x => x)
  simp only [← pow_two] at h1
  rw [h1]
  refine sum_congr rfl fun i _ => ?_
  have (y : Cube n) : a i * (1 - τ i ^ 2) * (sg (y i) * (cen a τ y - (cen a τ y - 2 * a i * sg (y i))) / 2) =
      a i ^ 2 * (1 - τ i ^ 2) := by linear_combination a i ^ 2 * (1 - τ i ^ 2) * sg_sq (y i)
  simp only [this, Eb_const]

section unit
variable {a : Fin n → ℝ} {θ r : ℝ}

/-- The common hypotheses: `τ i ^ 2 = θ < 1`, variance one. -/
structure Unit (a τ : Fin n → ℝ) (θ : ℝ) : Prop where
  sq : ∀ i, τ i ^ 2 = θ
  lt : θ < 1
  one : ∑ i, a i ^ 2 * (1 - θ) = 1

lemma Unit.le (h : Unit a τ θ) (i : Fin n) : |τ i| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two, h.sq]; exact h.lt.le)

lemma Unit.first (h : Unit a τ θ) : Eb τ (fun y => |cen a τ y|) ≤ 1 :=
  Eb_abs_le h.le (by rw [cen_var]; exact (sum_congr rfl fun i _ => by rw [h.sq]).trans h.one)

/-- The jump of the sign at `z` along the coordinate `i`. -/
def jump (a τ : Fin n → ℝ) (z : ℝ) (i : Fin n) (y : Cube n) : ℝ :=
  |Real.sign (cen a τ y - z) - Real.sign (cen a τ y - 2 * a i * sg (y i) - z)|

lemma sign_mono : Monotone Real.sign := fun x y h => by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num
  · rcases h.eq_or_lt with rfl | h
    · rfl
    · rw [Real.sign_zero, Real.sign_of_pos h]; exact zero_le_one
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

lemma abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- The endpoint jump identity with Cauchy, for weights `d i`. -/
theorem Unit.jump_sum (h : Unit a τ θ) (hr : 0 < r) (d : Fin n → ℝ) (z : ℝ) :
    ∑ i, d i * (a i ^ 2 * (1 - θ)) * Eb τ (jump a τ z i) ≤
      (∑ i, d i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2)) / r + r := by
  let b := fun i => d i * (|a i| * a i)
  have h1 := stein_id b a τ (fun x => Real.sign (x - z))
  have h2 (i : Fin n) (y : Cube n) : b i * (1 - τ i ^ 2) * (sg (y i) * (Real.sign (cen a τ y - z) -
      Real.sign (cen a τ y - 2 * a i * sg (y i) - z)) / 2) = d i * (a i ^ 2 * (1 - θ)) / 2 * jump a τ z i y := by
    have : (a i * sg (y i)) * (Real.sign (cen a τ y - z) - Real.sign (cen a τ y - 2 * a i * sg (y i) - z)) =
        |a i| * jump a τ z i y := by
      rw [jump, ← mul_one |a i|, ← abs_sg (y i), ← abs_mul, ← abs_mul, abs_of_nonneg]
      rcases le_total 0 (a i * sg (y i)) with h0 | h0
      · exact mul_nonneg h0 (sub_nonneg.2 (sign_mono (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.2 (sign_mono (by linarith)))
    simp only [b, h.sq]
    linear_combination (d i * |a i| * (1 - θ) / 2) * this + d i * (1 - θ) / 2 * jump a τ z i y * sq_abs (a i)
  simp only [h2, Eb_mul] at h1
  have h3 : Eb τ (fun y => cen b τ y * Real.sign (cen a τ y - z)) ≤
      Eb τ (fun y => 1 / (2 * r) * cen b τ y ^ 2 + r / 2) := Eb_mono h.le fun y => by
    have h4 : cen b τ y * Real.sign (cen a τ y - z) ≤ |cen b τ y| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le _)
    refine h4.trans ?_
    have h3 := sq_nonneg (|cen b τ y| - r)
    rw [sub_sq, sq_abs] at h3
    rw [← sub_nonneg, show 1 / (2 * r) * cen b τ y ^ 2 + r / 2 - |cen b τ y| =
      (cen b τ y ^ 2 - 2 * |cen b τ y| * r + r ^ 2) / (2 * r) by field_simp; ring]
    positivity
  rw [Eb_add τ (fun y => 1 / (2 * r) * cen b τ y ^ 2) (fun _ => r / 2), Eb_const, Eb_mul, cen_var, h1] at h3
  have h5 : ∑ i, b i ^ 2 * (1 - τ i ^ 2) = ∑ i, d i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2) :=
    sum_congr rfl fun i _ => by
      rw [h.sq]; simp only [b]; rw [mul_pow, mul_pow, sq_abs]; ring
  have h8 : ∑ i, d i * (a i ^ 2 * (1 - θ)) / 2 * Eb τ (jump a τ z i) =
      (∑ i, d i * (a i ^ 2 * (1 - θ)) * Eb τ (jump a τ z i)) / 2 := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [h5, h8] at h3
  have h9 : 1 / (2 * r) * ∑ i, d i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2) =
      (∑ i, d i ^ 2 * (a i ^ 2 * (1 - θ) * a i ^ 2)) / r / 2 := by
    rw [div_div, mul_comm r 2]; ring
  rw [h9] at h3
  linarith

end unit
end
end Halfspace.Analytic

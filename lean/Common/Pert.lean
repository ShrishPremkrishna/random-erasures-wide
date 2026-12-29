import Common.Law
import Common.Major

/-! # The perturbation -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The characteristic function of `Z`. -/
def phi (p : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := ∏ i, ph p (t * v i)

/-- The sum of the damping. -/
def damp (p : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, (1 - |ph p (t * v i)|)

/-- `P = ∑ c_S Y_S`. -/
def Po (p : ℝ) (c : Finset (Fin n) → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := ∑ S, c S * YS p S I x

/-- The coefficients kept when `R` is withheld. -/
def keep (c : Finset (Fin n) → ℝ) (R S : Finset (Fin n)) : ℝ := if Disjoint S R then c S / (3 / 4) ^ S.card else 0

/-- The remainder of the cosine. -/
def rem (β w : ℝ) : ℝ := cos (β + w) - cos β + w * sin β

theorem rem_add (β s w : ℝ) : rem (β + s) w + rem (β - s) w = 2 * cos s * rem β w := by
  simp only [rem, show β + s + w = (β + w) + s by ring, show β - s + w = (β + w) - s by ring, cos_add _ s, cos_sub _ s, sin_add _ s, sin_sub _ s]; ring

theorem abs_rem_le (β w : ℝ) : |rem β w| ≤ w ^ 2 / 2 := by
  have h1 : rem β w = -(cos β * (1 - cos w)) + sin β * (w - sin w) := by rw [rem, cos_add]; ring
  -- by Cauchy it is enough that `(1 - cos w)² + (w - sin w)² ≤ w⁴ / 4`
  have key : ∀ w : ℝ, 0 ≤ w → (1 - cos w) ^ 2 + (w - sin w) ^ 2 ≤ w ^ 4 / 4 := fun w hw => by
    set h : ℝ → ℝ := fun w => w ^ 4 / 4 - (1 - cos w) ^ 2 - (w - sin w) ^ 2 with hh
    have hd : ∀ x, HasDerivAt h (x ^ 3 - 2 * x * (1 - cos x)) x := fun x => by
      refine ((((hasDerivAt_pow 4 x).div_const 4).sub (((hasDerivAt_cos x).const_sub 1).pow 2)).sub (((hasDerivAt_id x).sub (hasDerivAt_sin x)).pow 2)).congr_deriv ?_
      simp only [Pi.sub_apply, id]; push_cast; ring
    have hm : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have h2 := one_sub_sq_div_two_le_cos (x := x)
      have h3 : 2 * x * (1 - cos x) ≤ 2 * x * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by have : 0 < x := hx; positivity)
      have h4 : 2 * x * (x ^ 2 / 2) = x ^ 3 := by ring
      linarith
    have := hm (Set.mem_Ici.2 le_rfl) hw hw
    simp only [hh, cos_zero, sin_zero] at this; linarith
  have key2 : (1 - cos w) ^ 2 + (w - sin w) ^ 2 ≤ w ^ 4 / 4 := by
    rcases le_total 0 w with h | h
    · exact key w h
    · have := key (-w) (by linarith)
      rw [cos_neg, sin_neg] at this
      calc _ = (1 - cos w) ^ 2 + (-w - -sin w) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h5 : rem β w ^ 2 + (cos β * (w - sin w) + sin β * (1 - cos w)) ^ 2 = (cos β ^ 2 + sin β ^ 2) * ((1 - cos w) ^ 2 + (w - sin w) ^ 2) := by rw [h1]; ring
  rw [cos_sq_add_sin_sq, one_mul] at h5
  calc _ ≤ (1 - cos w) ^ 2 + (w - sin w) ^ 2 := by linarith [sq_nonneg (cos β * (w - sin w) + sin β * (1 - cos w))]
    _ ≤ _ := key2.trans (le_of_eq (by ring))

/-- The mean of the kept polynomial over the withheld sets. -/
theorem EI_keep (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : EI (1 / 4) (fun R => keep c R S) = c S := by
  have h : ∀ R, keep c R S = c S * ∏ i, if i ∈ R then (if i ∈ S then (0 : ℝ) else 1) else if i ∈ S then 4 / 3 else 1 := fun R => by
    rw [keep]; split_ifs with h
    · have : ∀ i, (if i ∈ R then (if i ∈ S then (0 : ℝ) else 1) else if i ∈ S then 4 / 3 else 1) = if i ∈ S then 4 / 3 else 1 := fun i => by
        by_cases h1 : i ∈ R <;> by_cases h2 : i ∈ S <;> simp [h1, h2]
        exact (disjoint_left.1 h h2 h1).elim
      simp only [this, prod_ite_mem, univ_inter, prod_const]
      rw [div_eq_mul_inv, ← inv_pow]; norm_num
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 h
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi', ite_eq_left hi]), mul_zero]
  rw [EI_congr h, EI_mul_left, EI_prod, prod_eq_one fun i _ => ?_, mul_one]
  split_ifs <;> norm_num

/-- The withheld factor against the survival of `S`. -/
theorem EI_withheld (a : Fin n → ℝ) (S : Finset (Fin n)) :
    EI (1 / 4) (fun R => if Disjoint S R then ∏ i ∈ R, a i else 0) = (3 / 4) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - a i) / 4) := by
  have h : ∀ R : Finset (Fin n), (if Disjoint S R then ∏ i ∈ R, a i else 0) = ∏ i, if i ∈ R then (if i ∈ S then (0 : ℝ) else a i) else 1 := fun R => by
    split_ifs with h
    · rw [prod_ite, prod_const_one, mul_one]
      have : univ.filter (· ∈ R) = R := by ext; simp
      rw [this]; exact prod_congr rfl fun i hi => by rw [ite_eq_right fun h' => disjoint_left.1 h h' hi]
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 h
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi', ite_eq_left hi])]
  rw [EI_congr h, EI_prod, ← prod_mul_prod_compl S, ← compl_eq_univ_sdiff]
  congr 1
  · rw [prod_congr rfl fun i hi => by rw [ite_eq_left hi], prod_const]; norm_num
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.1 hi)]; ring

/-- The coefficient of `δ²`. -/
def Jc (p : ℝ) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∑ S, c S ^ 2 / (3 / 4) ^ S.card * ∏ i ∈ univ \ S, (1 - (1 - |ph p (t * v i)|) / 4)

/-- The pointwise comparison at one frequency. -/
theorem freq (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (δ t : ℝ) :
    phi p v t - t * δ * (EQ p fun I x => Po p c I x * sin (t * zq p v I x)) - t ^ 2 * δ ^ 2 / 2 * Jc p v c t ≤
      EI (1 / 4) fun R => EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keep c R) I x)) := by
  have hz : ∀ I x, t * zq p v I x = ∑ j, t * v j * Yv p I x j := fun I x => by
    rw [zq_eq, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hphi : (EQ p fun I x => cos (t * zq p v I x)) = phi p v t := by
    have h := EQ_coords (p := p) (fun j => t * v j) (fun β _ => cos β) (fun β s w => by simp only [cos_add, cos_sub]; ring) (W := fun _ _ => 0) univ fun i _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [sdiff_self, sum_empty, cos_zero, EQ_const, mul_one, bot_eq_empty] at h
    rw [phi, ← h]; exact EQ_congr fun I x => by rw [hz]
  -- one withheld set
  have one : ∀ R : Finset (Fin n), phi p v t - t * δ * (EQ p fun I x => Po p (keep c R) I x * sin (t * zq p v I x))
      - t ^ 2 * δ ^ 2 / 2 * (∏ i ∈ R, |ph p (t * v i)|) * ∑ S, keep c R S ^ 2 ≤ EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keep c R) I x)) := fun R => by
    set W : Finset (Fin n) → Cube n → ℝ := fun I x => t * δ * Po p (keep c R) I x with hW
    have free : ∀ i ∈ R, Free i W := fun i hi => by
      have h1 : ∀ S, Free i fun I x => keep c R S * YS p S I x := fun S => by
        by_cases h : Disjoint S R
        · have hS : i ∉ S := fun h' => disjoint_left.1 h h' hi
          exact ⟨fun I x => congrArg (keep c R S * ·) ((free_YS (p := p) hS).1 I x), fun I x => congrArg (keep c R S * ·) ((free_YS (p := p) hS).2 I x)⟩
        · simp only [keep, ite_eq_right h, zero_mul]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact ⟨fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).1 I x], fun I x => by simp only [hW, Po]; rw [sum_congr rfl fun S _ => (h1 S).2 I x]⟩
    have e1 := EQ_coords (p := p) (fun j => t * v j) rem rem_add R free
    have e2 : (EQ p fun I x => rem (∑ j, t * v j * Yv p I x j) (W I x)) =
        (EQ p fun I x => cos (t * (zq p v I x + δ * Po p (keep c R) I x))) - phi p v t + t * δ * EQ p fun I x => Po p (keep c R) I x * sin (t * zq p v I x) := by
      rw [← hphi, ← EQ_mul_left, ← EQ_sub, ← EQ_add]
      refine EQ_congr fun I x => ?_
      simp only [← hz, rem, hW]
      rw [show t * zq p v I x + t * δ * Po p (keep c R) I x = t * (zq p v I x + δ * Po p (keep c R) I x) by ring]; ring
    have e3 : |EQ p fun I x => rem (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x)| ≤ t ^ 2 * δ ^ 2 / 2 * ∑ S, keep c R S ^ 2 := by
      have e4 : (EQ p fun I x => W I x ^ 2 / 2) = t ^ 2 * δ ^ 2 / 2 * ∑ S, keep c R S ^ 2 := by
        rw [← EQ_poly_sq hp, ← EQ_mul_left]; exact EQ_congr fun I x => by simp only [hW, Po]; ring
      rw [← e4, abs_le]
      constructor
      · have := EQ_mono hp.le hp1 fun I x => (abs_le.1 (abs_rem_le (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x))).1
        have h2 := EQ_mul_left (p := p) (fun I x => W I x ^ 2 / 2) (-1)
        simp only [neg_mul, one_mul] at h2; linarith
      · exact EQ_mono hp.le hp1 fun I x => (abs_le.1 (abs_rem_le (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x))).2
    rw [e2] at e1
    have e5 : |(∏ i ∈ R, ph p (t * v i)) * EQ p fun I x => rem (∑ j ∈ univ \ R, t * v j * Yv p I x j) (W I x)| ≤ (∏ i ∈ R, |ph p (t * v i)|) * (t ^ 2 * δ ^ 2 / 2 * ∑ S, keep c R S ^ 2) := by
      rw [abs_mul, abs_prod]; exact mul_le_mul_of_nonneg_left e3 (prod_nonneg fun _ _ => abs_nonneg _)
    have := (abs_le.1 e5).1
    linarith
  refine le_trans (le_of_eq ?_) (EI_mono (by norm_num) (by norm_num) one)
  rw [EI_sub, EI_sub, EI_const, EI_mul_left]
  congr 1
  · congr 2
    rw [EQ_congr fun I x => by rw [Po, sum_mul], EQ_sum]
    rw [EI_congr fun R => by rw [EQ_congr fun I x => by rw [Po, sum_mul], EQ_sum], EI_sum]
    refine sum_congr rfl fun S _ => ?_
    have h1 : ∀ d : ℝ, (EQ p fun I x => d * YS p S I x * sin (t * zq p v I x)) = d * EQ p fun I x => YS p S I x * sin (t * zq p v I x) := fun d => by
      rw [← EQ_mul_left]; exact EQ_congr fun I x => by ring
    rw [h1, EI_congr fun R => h1 (keep c R S), EI_mul_right, EI_keep]
  · rw [EI_congr fun R => by rw [mul_assoc], EI_mul_left]
    congr 1
    rw [Jc, EI_congr fun R => mul_sum _ _ _, EI_sum]
    refine sum_congr rfl fun S _ => ?_
    have h1 : ∀ R : Finset (Fin n), (∏ i ∈ R, |ph p (t * v i)|) * keep c R S ^ 2 = c S ^ 2 / ((3 / 4) ^ S.card) ^ 2 * if Disjoint S R then ∏ i ∈ R, |ph p (t * v i)| else 0 := fun R => by
      rw [keep]; split_ifs
      · ring
      · ring
    rw [EI_congr h1, EI_mul_left, EI_withheld]
    field_simp

end
end Halfspace.Erasure.OP

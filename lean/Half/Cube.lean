import Half.Basic

/-! # Finite sums over the cube, and Bessel's inequality -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

/-- The mean of a product is the product of the means, over any field. -/
theorem sum_prod {R : Type*} [Field R] [CharZero R] (g : Fin n → Bool → R) :
    (∑ x : Cube n, ∏ i, g i (x i)) / 2 ^ n = ∏ i, (g i true + g i false) / 2 := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h, prod_div_distrib]
  simp

theorem Ex_prod (g : Fin n → Bool → ℝ) : Ex (fun x => ∏ i, g i (x i)) = ∏ i, (g i true + g i false) / 2 := sum_prod g

theorem cexp_lin (z : Fin n → ℂ) :
    (∑ x : Cube n, Complex.exp (∑ i, z i * (sg (x i) : ℂ))) / 2 ^ n = ∏ i, Complex.cosh (z i) := by
  have h := sum_prod (R := ℂ) (n := n) fun i b => Complex.exp (z i * (sg b : ℂ))
  simp only [← Complex.exp_sum] at h
  rw [h]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.cosh]; simp [sg]

theorem Ex_cos (b : Fin n → ℝ) (c : ℝ) : Ex (fun x => cos (lin b x + c)) = cos c * ∏ i, cos (b i) := by
  have h := congrArg (fun z => (Complex.exp (c * Complex.I) * z).re) (cexp_lin fun i => (b i : ℂ) * Complex.I)
  simp only [Complex.cosh_mul_I, mul_div_assoc', mul_sum] at h
  have e1 : ∀ x : Cube n, Complex.exp (c * Complex.I) * Complex.exp (∑ i, (b i : ℂ) * Complex.I * (sg (x i) : ℂ))
      = Complex.exp (((lin b x + c : ℝ) : ℂ) * Complex.I) := fun x => by
    rw [← Complex.exp_add]; congr 1; simp only [lin]; push_cast; rw [add_mul, sum_mul, add_comm]; congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [e1] at h
  rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.re_sum] at h
  simp only [Complex.exp_ofReal_mul_I_re] at h
  have e2 : ∏ i, Complex.cos (b i : ℂ) = ((∏ i, cos (b i) : ℝ) : ℂ) := by push_cast; rfl
  rw [Ex, h, e2, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]

/-- The mean over the first sign, then over the others. -/
theorem Ex_succ (F : Cube (n + 1) → ℝ) :
    Ex F = Ex fun x : Cube n => (F (Fin.cons true x) + F (Fin.cons false x)) / 2 := by
  unfold Ex
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_div, pow_succ]
  simp only [Fin.consEquiv_apply]; field_simp

theorem lin_cons (a : Fin (n + 1) → ℝ) (b : Bool) (x : Cube n) : lin a (Fin.cons b x) = a 0 * sg b + lin (Fin.tail a) x := by
  simp [lin, Fin.sum_univ_succ, Fin.tail]

theorem dot_succ (a b : Fin (n + 1) → ℝ) : dot a b = a 0 * b 0 + dot (Fin.tail a) (Fin.tail b) := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]

theorem Ex_sq (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 2) = dot a a := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    rw [Ex_succ, dot_succ, ← ih]
    simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]
    have h : ∀ x : Cube n, ((a 0 * 1 + lin (Fin.tail a) x) ^ 2 + (a 0 * -1 + lin (Fin.tail a) x) ^ 2) / 2 = a 0 * a 0 + lin (Fin.tail a) x ^ 2 :=
      fun x => by ring
    rw [Ex_congr h, Ex_add, Ex_const]

theorem Ex_lin_mul (a b : Fin n → ℝ) : Ex (fun x => lin a x * lin b x) = dot a b := by
  have h : ∀ x, lin a x * lin b x = 1 / 2 * (lin (a + b) x ^ 2 - lin a x ^ 2 - lin b x ^ 2) := fun x => by rw [lin_add]; ring
  rw [Ex_congr h, Ex_mul_left, Ex_sub, Ex_sub, Ex_sq, Ex_sq, Ex_sq, dot_add_self]; ring

theorem Ex_four (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 4) = 3 * (dot a a) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    have h : ∀ x : Cube n, (lin a (Fin.cons true x) ^ 4 + lin a (Fin.cons false x) ^ 4) / 2
        = lin (Fin.tail a) x ^ 4 + 6 * a 0 ^ 2 * lin (Fin.tail a) x ^ 2 + a 0 ^ 4 := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Ex_succ, Ex_congr h, Ex_add, Ex_add, Ex_mul_left, Ex_const, ih, Ex_sq, dot_succ, Fin.sum_univ_succ]
    simp only [Fin.tail]; ring

theorem Ex_six_le (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 6) ≤ 15 * (dot a a) ^ 3 := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    have h : ∀ x : Cube n, (lin a (Fin.cons true x) ^ 6 + lin a (Fin.cons false x) ^ 6) / 2
        = lin (Fin.tail a) x ^ 6 + 15 * a 0 ^ 2 * lin (Fin.tail a) x ^ 4 + 15 * a 0 ^ 4 * lin (Fin.tail a) x ^ 2 + a 0 ^ 6 := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Ex_succ, Ex_congr h, Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_const, Ex_four, Ex_sq, dot_succ]
    have h1 := ih (Fin.tail a)
    set N := dot (Fin.tail a) (Fin.tail a)
    have N0 : 0 ≤ N := dot_self_nonneg _
    have F0 : 0 ≤ ∑ i, Fin.tail a i ^ 4 := sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ a 0 ^ 2 * ∑ i, Fin.tail a i ^ 4 := by positivity
    have h3 : 0 ≤ a 0 ^ 4 * N := by positivity
    have h4 : 0 ≤ a 0 ^ 6 := by positivity
    nlinarith

/-- For the exponential moments on a slice. -/
theorem norm_Ex_cexp (v k : Fin n → ℝ) (u : ℝ) :
    ‖(∑ x : Cube n, Complex.exp ((lin v x : ℂ) + Complex.I * (u * lin k x : ℝ))) / 2 ^ n‖ ^ 2
      ≤ ∏ i, (cos (u * k i) ^ 2 + sinh (v i) ^ 2) := by
  have e : ∀ x : Cube n, ((lin v x : ℂ) + Complex.I * (u * lin k x : ℝ)) = ∑ i, ((v i : ℂ) + ((u * k i : ℝ) : ℂ) * Complex.I) * (sg (x i) : ℂ) := fun x => by
    simp only [lin]; push_cast; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [cexp_lin, norm_prod, ← prod_pow]
  refine le_of_eq (prod_congr rfl fun i _ => ?_)
  rw [Complex.sq_norm, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.normSq_add_mul_I]
  nlinarith [sin_sq_add_cos_sq (u * k i), cosh_sq (v i)]

/-- Flipping one sign. -/
def fl (i : Fin n) : Cube n ≃ Cube n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

theorem sg_fl (i j : Fin n) (x : Cube n) : sg (fl i x j) = if j = i then -sg (x j) else sg (x j) := by
  by_cases h : j = i
  · subst h; simp [fl, sg_not]
  · simp [fl, h]

theorem lin_fl (v : Fin n → ℝ) (i : Fin n) (x : Cube n) : lin v (fl i x) = lin v x - 2 * (v i * sg (x i)) := by
  have h : ∀ j, v j * sg (fl i x j) = v j * sg (x j) - if j = i then 2 * (v i * sg (x i)) else 0 := fun j => by
    rw [sg_fl]; split_ifs with h
    · subst h; ring
    · ring
  simp only [lin, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem dot_sum_left {r : ℕ} (α : Fin r → ℝ) (e : Fin r → Fin n → ℝ) (c : Fin n → ℝ) :
    dot (∑ q, α q • e q) c = ∑ q, α q * dot (e q) c := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

/-- Bessel's inequality for vectors that are orthogonal, but not normalized (a zero vector contributes `0 / 0 = 0`). -/
theorem bessel (c : Fin n → ℝ) {r : ℕ} (e : Fin r → Fin n → ℝ) (he : ∀ p q, p ≠ q → dot (e p) (e q) = 0) :
    ∑ q, dot (e q) c ^ 2 / dot (e q) (e q) ≤ dot c c := by
  set α : Fin r → ℝ := fun q => dot (e q) c / dot (e q) (e q) with hα
  have h1 := dot_self_nonneg (c - ∑ q, α q • e q)
  rw [dot_sub_self, dot_comm c (∑ q, α q • e q), dot_sum_left α e c, dot_sum_left α e (∑ q, α q • e q)] at h1
  have h2 : ∀ q, α q * dot (e q) (∑ p, α p • e p) = dot (e q) c ^ 2 / dot (e q) (e q) := fun q => by
    rw [dot_comm, dot_sum_left, sum_eq_single q (fun p _ hp => by rw [he p q hp, mul_zero]) (fun h => absurd (mem_univ q) h), hα]
    rcases eq_or_ne (dot (e q) (e q)) 0 with h | h
    · simp [h]
    · field_simp
  have h3 : ∀ q, α q * dot (e q) c = dot (e q) c ^ 2 / dot (e q) (e q) := fun q => by rw [hα]; ring
  rw [sum_congr rfl fun q _ => h2 q, sum_congr rfl fun q _ => h3 q] at h1
  linarith

theorem Ex_mul_lin (F : Cube n → ℝ) (e : Fin n → ℝ) : Ex (fun x => F x * lin e x) = dot e fun i => Ex fun x => F x * sg (x i) := by
  simp only [lin, mul_sum, dot]
  rw [Ex_sum]; refine sum_congr rfl fun i _ => ?_
  rw [← Ex_mul_left]; exact Ex_congr fun x => by ring

theorem W_ge (a : Fin n → ℝ) {r : ℕ} (e : Fin r → Fin n → ℝ) (he : ∀ p q, p ≠ q → dot (e p) (e q) = 0) :
    ∑ q, (Ex fun x => Real.sign (lin a x) * lin (e q) x) ^ 2 / dot (e q) (e q) ≤ W a := by
  have := bessel (fun i => Ex fun x => Real.sign (lin a x) * sg (x i)) e he
  rw [dot_self_eq] at this
  simp only [← Ex_mul_lin] at this
  exact this

theorem sign_smul {r : ℝ} (hr : 0 < r) (y : ℝ) : Real.sign (r * y) = Real.sign y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hr h)]
  · simp [h]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hr h)]

theorem W_smul (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : W (r • a) = W a := by
  simp only [W, lin_smul, sign_smul hr]

theorem tie_ineq (L B : ℝ) (h : L + B ≠ 0) :
    Real.sign L * B + (if L = 0 then |B| else 0) ≤ Real.sign (L + B) * B := by
  rcases lt_trichotomy L 0 with h1 | h1 | h1 <;> rcases lt_or_gt_of_ne h with h2 | h2
  · simp [Real.sign_of_neg h1, Real.sign_of_neg h2, h1.ne]
  · simp only [Real.sign_of_neg h1, Real.sign_of_pos h2, h1.ne, ite_false]; linarith
  · subst h1; rw [zero_add] at h2; simp [Real.sign_of_neg h2, abs_of_neg h2]
  · subst h1; rw [zero_add] at h2; simp [Real.sign_of_pos h2, abs_of_pos h2]
  · simp only [Real.sign_of_pos h1, Real.sign_of_neg h2, h1.ne', ite_false]; linarith
  · simp [Real.sign_of_pos h1, Real.sign_of_pos h2, h1.ne']

theorem flip_ineq (L B : ℝ) : |L| - 2 * |B| * (if |L| ≤ |B| ∧ L ≠ 0 then 1 else 0) ≤ Real.sign (L + B) * L := by
  have hb := abs_nonneg B
  have hs : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by
    rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> simp
  have h1 : -|L| ≤ Real.sign (L + B) * L := by
    have := neg_abs_le (Real.sign (L + B) * L)
    rw [abs_mul] at this
    nlinarith [hs (L + B), abs_nonneg L]
  split_ifs with h
  · linarith [h.1]
  · rcases lt_trichotomy L 0 with h2 | h2 | h2
    · have h3 : |B| < |L| := by by_contra hc; exact h ⟨not_lt.1 hc, h2.ne⟩
      rw [abs_of_neg h2] at h3 ⊢
      rw [Real.sign_of_neg (by linarith [le_abs_self B])]; linarith
    · simp [h2]
    · have h3 : |B| < |L| := by by_contra hc; exact h ⟨not_lt.1 hc, h2.ne'⟩
      rw [abs_of_pos h2] at h3 ⊢
      rw [Real.sign_of_pos (by linarith [neg_abs_le B])]; linarith

end Halfspace

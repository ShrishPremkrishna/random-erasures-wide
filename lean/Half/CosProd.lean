import Half.Fourier1d

/-! # Products of cosines along sequences -/

namespace Halfspace

open Real Filter Topology

lemma abs_prod_sub_prod {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : |∏ i ∈ s, y i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hy i
    calc |x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i|
        = |x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i| := by ring_nf
      _ ≤ |x a| * |∏ i ∈ s, x i - ∏ i ∈ s, y i| + |x a - y a| * |∏ i ∈ s, y i| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * |∏ i ∈ s, x i - ∏ i ∈ s, y i| + |x a - y a| * 1 := by gcongr; exact hx a
      _ ≤ _ := by linarith

lemma abs_sin_sub_le (x : ℝ) : |sin x - x| ≤ |x| ^ 3 / 6 := by
  have key : ∀ x : ℝ, 0 < x → |sin x - x| ≤ x ^ 3 / 6 := fun x hx => by
    have := sin_gt_sub_cube hx
    have := sin_lt hx
    have : 0 < x ^ 3 := by positivity
    rw [abs_le]; constructor <;> linarith
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (-x) (by linarith)
    rw [sin_neg, show -sin x - -x = -(sin x - x) by ring, abs_neg] at this
    rwa [abs_of_neg h]
  · simp [h]
  · rw [abs_of_pos h]; exact key x h

lemma one_sub_cos_le (x : ℝ) : |1 - cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (one_sub_cos_nonneg x)]; linarith [one_sub_sq_div_two_le_cos (x := x)]

/-- one factor, `b` small -/
lemma cos_factor {a b μ : ℝ} (hμ : μ ≤ 1) (ha : |a| ≤ μ) (hb : |b| ≤ 1 / 2) :
    |cos (a + b) - cos b * exp (-(a ^ 2 / 2 + a * b))| ≤ 5 * μ * (a ^ 2 + b ^ 2) := by
  have h0 := abs_nonneg a
  have h1 := abs_nonneg b
  have ea : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have eb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have a2 : |a| ^ 2 ≤ μ * |a| := by nlinarith
  have a2' : |a| ^ 2 ≤ μ := by nlinarith
  have ab : |a| * |b| ≤ (|a| ^ 2 + |b| ^ 2) / 2 := by nlinarith [sq_nonneg (|a| - |b|)]
  have hz : |-(a ^ 2 / 2 + a * b)| ≤ |a| ^ 2 / 2 + |a| * |b| := by
    rw [abs_neg]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_pow]; norm_num
  have r2 := abs_exp_sub_one_sub_id_le (hz.trans (by nlinarith))
  have r2' : |exp (-(a ^ 2 / 2 + a * b)) - 1 - -(a ^ 2 / 2 + a * b)| ≤ 2 * μ * (|a| ^ 2 + |b| ^ 2) := by
    refine r2.trans ?_
    rw [← sq_abs]
    calc _ ≤ (|a| ^ 2 / 2 + |a| * |b|) ^ 2 := by gcongr
      _ ≤ |a| ^ 2 * (|a| ^ 2 / 2 + 2 * |b| ^ 2) := by nlinarith [mul_nonneg (sq_nonneg |a|) (sq_nonneg (|a| / 2 - |b|)), mul_nonneg (sq_nonneg |a|) (sq_nonneg |b|)]
      _ ≤ μ * (|a| ^ 2 / 2 + 2 * |b| ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (h0.trans ha) (sq_nonneg |a|)]
  have r1 : |cos a - 1 + a ^ 2 / 2| ≤ μ * |a| ^ 2 := by
    have := Real.cos_bound (ha.trans hμ)
    rw [show cos a - 1 + a ^ 2 / 2 = cos a - (1 - a ^ 2 / 2) by ring]
    refine this.trans ?_
    have : |a| ^ 4 ≤ μ * |a| ^ 2 := by nlinarith [sq_nonneg |a|]
    have : 0 ≤ |a| ^ 4 := by positivity
    linarith
  have s1 : |a * b * cos b - sin a * sin b| ≤ μ * (|a| ^ 2 + |b| ^ 2) := by
    have e : a * b * cos b - sin a * sin b = -((sin a - a) * sin b) - a * (sin b - b) - a * b * (1 - cos b) := by ring
    have t1 : |(sin a - a) * sin b| ≤ |a| ^ 3 / 6 * |b| := by
      rw [abs_mul]; exact mul_le_mul (abs_sin_sub_le a) abs_sin_le_abs (abs_nonneg _) (by positivity)
    have t2 : |a * (sin b - b)| ≤ |a| * (|b| ^ 3 / 6) := by rw [abs_mul]; gcongr; exact abs_sin_sub_le b
    have t3 : |a * b * (1 - cos b)| ≤ |a| * |b| * (|b| ^ 2 / 2) := by
      rw [abs_mul, abs_mul]; gcongr; rw [← eb]; exact one_sub_cos_le b
    have m0 : 0 ≤ μ := h0.trans ha
    have b1 : |b| ≤ 1 := by linarith
    have u1 : |a| ^ 3 / 6 * |b| ≤ μ * ((|a| ^ 2 + |b| ^ 2) / 12) := by
      calc _ = |a| ^ 2 * (|a| * |b| / 6) := by ring
        _ ≤ μ * ((|a| ^ 2 + |b| ^ 2) / 2 / 6) := by gcongr
        _ = _ := by ring
    have u2 : |a| * |b| ^ 3 ≤ μ * |b| ^ 2 := by
      calc |a| * |b| ^ 3 = |a| * (|b| ^ 2 * |b|) := by ring
        _ ≤ μ * (|b| ^ 2 * 1) := by gcongr
        _ = _ := by ring
    have p1 := mul_nonneg (h0.trans ha) (sq_nonneg |a|)
    have p2 := mul_nonneg (h0.trans ha) (sq_nonneg |b|)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_neg]
    nlinarith
  have e : cos (a + b) - cos b * exp (-(a ^ 2 / 2 + a * b))
      = cos b * ((cos a - 1 + a ^ 2 / 2) - (exp (-(a ^ 2 / 2 + a * b)) - 1 - -(a ^ 2 / 2 + a * b)))
        + (a * b * cos b - sin a * sin b) := by rw [cos_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have p1 := mul_nonneg (h0.trans ha) (sq_nonneg |a|)
  have p2 := mul_nonneg (h0.trans ha) (sq_nonneg |b|)
  have := mul_le_mul (abs_cos_le_one b) ((abs_sub _ _).trans (add_le_add r1 r2')) (abs_nonneg _) zero_le_one
  rw [show 5 * μ * (a ^ 2 + b ^ 2) = 5 * (μ * |a| ^ 2) + 5 * (μ * |b| ^ 2) by rw [ea, eb]; ring]
  linarith

lemma abs_exp_sub_one_le' (x : ℝ) : |exp x - 1| ≤ |x| * exp |x| := by
  have h1 := add_one_le_exp x
  have h2 := add_one_le_exp (-x)
  have h3 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have h4 := exp_pos x
  have h5 : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_nonpos h] at h5 ⊢
    rw [abs_of_nonpos (by linarith [exp_le_one_iff.2 h])]; nlinarith

/-- The comparison with explicit errors. -/
theorem cos_prod_bound {n : ℕ} (a b : Fin n → ℝ) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (ha : ∀ i, |a i| ≤ μ) :
    |∏ i, cos (a i + b i) - exp (-(dot a a) / 2) * ∏ i, cos (b i)|
      ≤ 5 * μ * (dot a a + dot b b) + (|dot a b| + 4 * μ * dot b b) * exp (|dot a b| + 4 * μ * dot b b) := by
  classical
  set e : Fin n → ℝ := fun i => if |b i| ≤ 1 / 2 then a i ^ 2 / 2 + a i * b i else 0 with he
  have hy : ∀ i, |cos (b i) * exp (-e i)| ≤ 1 := fun i => by
    simp only [he]
    split_ifs with h
    · have c1 := cos_le_quartic' (y := b i) (h.trans (by linarith [pi_gt_three]))
      have c0 : 0 ≤ cos (b i) := cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [(abs_le.1 h).1, pi_gt_three]) (by linarith [(abs_le.1 h).2, pi_gt_three])
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ exp (-b i ^ 2 / 2 - b i ^ 4 / 12) * exp (-(a i ^ 2 / 2 + a i * b i)) := by gcongr
        _ = exp (-((a i + b i) ^ 2 / 2 + b i ^ 4 / 12)) := by rw [← exp_add]; ring_nf
        _ ≤ 1 := exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity)
    · simpa using abs_cos_le_one (b i)
  have hd : ∀ i, |cos (a i + b i) - cos (b i) * exp (-e i)| ≤ 5 * μ * (a i ^ 2 + b i ^ 2) := fun i => by
    simp only [he]
    split_ifs with h
    · exact cos_factor h1 (ha i) h
    · rw [neg_zero, exp_zero, mul_one]
      have hb : 1 / 4 ≤ b i ^ 2 := by rw [← sq_abs]; nlinarith [not_le.1 h]
      have := abs_cos_sub_cos_le (a i + b i) (b i)
      rw [add_sub_cancel_right] at this
      nlinarith [ha i, mul_nonneg h0 (sq_nonneg (a i))]
  have s1 := (abs_prod_sub_prod Finset.univ (fun i => cos (a i + b i)) (fun i => cos (b i) * exp (-e i))
    (fun i => abs_cos_le_one _) hy).trans (Finset.sum_le_sum fun i _ => hd i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.prod_mul_distrib, ← exp_sum] at s1
  have haa : dot a a = ∑ i, a i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  have hbb : dot b b = ∑ i, b i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [← haa, ← hbb] at s1
  have hE : |dot a a / 2 + dot a b - ∑ i, e i| ≤ 4 * μ * dot b b := by
    have : dot a a / 2 + dot a b - ∑ i, e i = ∑ i, (a i ^ 2 / 2 + a i * b i - e i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, haa, dot, Finset.sum_div]
    rw [this, hbb, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [he]
    split_ifs with h
    · simp; positivity
    · have h' := not_le.1 h
      have := ha i
      have q := abs_nonneg (a i)
      rw [sub_zero]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_div, abs_pow, ← sq_abs (b i), abs_two]
      have t1 : |a i| * |b i| ≤ μ * (2 * |b i| ^ 2) := by gcongr; nlinarith
      have t2 : |a i| ^ 2 ≤ μ := by nlinarith
      have t3 : μ * 1 ≤ μ * (4 * |b i| ^ 2) := by gcongr; nlinarith
      linarith
  have hx : |dot a a / 2 - ∑ i, e i| ≤ |dot a b| + 4 * μ * dot b b := by
    calc _ = |(dot a a / 2 + dot a b - ∑ i, e i) - dot a b| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hP : |∏ i, cos (b i)| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _
  have hA : 0 ≤ dot a a := by rw [haa]; positivity
  have hB : 0 ≤ dot b b := by rw [hbb]; positivity
  have hη : 0 ≤ |dot a b| + 4 * μ * dot b b := by positivity
  have s2 : |(∏ i, cos (b i)) * exp (∑ i, -e i) - exp (-(dot a a) / 2) * ∏ i, cos (b i)|
      ≤ (|dot a b| + 4 * μ * dot b b) * exp (|dot a b| + 4 * μ * dot b b) := by
    have : (∏ i, cos (b i)) * exp (∑ i, -e i) - exp (-(dot a a) / 2) * ∏ i, cos (b i)
        = (∏ i, cos (b i)) * exp (-(dot a a) / 2) * (exp (dot a a / 2 - ∑ i, e i) - 1) := by
      have : exp (∑ i, -e i) = exp (-(dot a a) / 2) * exp (dot a a / 2 - ∑ i, e i) := by
        rw [← exp_add, Finset.sum_neg_distrib]; ring_nf
      rw [this]; ring
    rw [this, abs_mul, abs_mul, abs_of_pos (exp_pos (-(dot a a) / 2))]
    calc _ ≤ 1 * 1 * (|dot a a / 2 - ∑ i, e i| * exp |dot a a / 2 - ∑ i, e i|) := by
          gcongr
          · exact exp_le_one_iff.2 (by linarith)
          · exact abs_exp_sub_one_le' _
      _ ≤ _ := by rw [one_mul, one_mul]; gcongr
  calc _ = |(∏ i, cos (a i + b i) - (∏ i, cos (b i)) * exp (∑ i, -e i))
        + ((∏ i, cos (b i)) * exp (∑ i, -e i) - exp (-(dot a a) / 2) * ∏ i, cos (b i))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add s1 s2)

/-- The errors of `cos_prod_bound` are small for small `μ`. -/
lemma cos_prod_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ μ > 0, μ ≤ 1 ∧
    5 * μ * (C + C) + (μ + 4 * μ * C) * exp (μ + 4 * μ * C) < ε := by
  have h : Tendsto (fun μ : ℝ => 5 * μ * (C + C) + (μ + 4 * μ * C) * exp (μ + 4 * μ * C)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun μ : ℝ => 5 * μ * (C + C) + (μ + 4 * μ * C) * exp (μ + 4 * μ * C) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨μ, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨μ, h2.1, h2.2.le, h1⟩

/-- Uniform version: `|a|^2, |b|^2 ≤ C`, entries of `a` and `a.b` at most `μ`. -/
theorem cos_prod_unif (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ μ > 0, ∀ (n : ℕ) (a b : Fin n → ℝ), dot a a ≤ C → dot b b ≤ C →
    (∀ i, |a i| ≤ μ) → |dot a b| ≤ μ → |∏ i, cos (a i + b i) - exp (-(dot a a) / 2) * ∏ i, cos (b i)| < ε := by
  obtain ⟨μ, h0, h1, h2⟩ := cos_prod_small C hε
  refine ⟨μ, h0, fun n a b ha hb hs ho => (cos_prod_bound a b h0.le h1 hs).trans_lt (lt_of_le_of_lt ?_ h2)⟩
  have hb0 : 0 ≤ dot b b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have : 0 ≤ C := hb0.trans hb
  gcongr

theorem cos_prod (n : ℕ → ℕ) (α b : ∀ m, Fin (n m) → ℝ) (C : ℝ) (hα : ∀ m, dot (α m) (α m) ≤ C) (hb : ∀ m, dot (b m) (b m) ≤ C)
    (hs : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |α m i| ≤ ε) (ho : Tendsto (fun m => dot (α m) (b m)) atTop (𝓝 0)) :
    Tendsto (fun m => ∏ i, cos (α m i + b m i) - exp (-(dot (α m) (α m)) / 2) * ∏ i, cos (b m i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨μ, h0, h⟩ := cos_prod_unif C hε
  have h1 := (Metric.tendsto_nhds.1 ho) μ h0
  filter_upwards [hs μ h0, h1] with m a1 a2
  rw [Real.dist_eq, sub_zero] at a2 ⊢
  exact h (n m) (α m) (b m) (hα m) (hb m) a1 a2.le

end Halfspace

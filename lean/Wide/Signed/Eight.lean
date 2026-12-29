import Wide.Signed.Shift

/-! # Inequality (6.6): adding one coordinate at one frequency -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ}

/-- The tent. -/
def tent (c z : ℝ) : ℝ := max (c - |z|) 0

theorem tent_nonneg (c z : ℝ) : 0 ≤ tent c z := le_max_right _ _

theorem tent_abs {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : (|z + c| + |z - c|) / 2 - |z| = tent c z := by
  rw [tent]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ z + c)]
    rcases le_total c z with h' | h'
    · rw [abs_of_nonneg (by linarith : 0 ≤ z - c), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith : z - c ≤ 0), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith : z - c ≤ 0)]
    rcases le_total (-z) c with h' | h'
    · rw [abs_of_nonneg (by linarith : 0 ≤ z + c), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith : z + c ≤ 0), max_eq_right (by linarith)]; ring

theorem tent_eq {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : IntegrableOn (fun u => (1 - cos (c * u)) / u ^ 2 * cos (z * u)) (Set.Ioi 0) ∧
    tent c z = 2 / π * ∫ u in Set.Ioi (0 : ℝ), (1 - cos (c * u)) / u ^ 2 * cos (z * u) := by
  have i1 := one_sub_cos_integrable (z + c)
  have i2 := one_sub_cos_integrable (z - c)
  have i3 := one_sub_cos_integrable z
  have e : ∀ u : ℝ, ((1 - cos (u * (z + c))) / u ^ 2 + (1 - cos (u * (z - c))) / u ^ 2) / 2 - (1 - cos (u * z)) / u ^ 2 = (1 - cos (c * u)) / u ^ 2 * cos (z * u) := fun u => by
    rw [mul_add, mul_sub, cos_add, cos_sub, mul_comm u z, mul_comm u c]; ring
  have i5 : IntegrableOn (fun u => ((1 - cos (u * (z + c))) / u ^ 2 + (1 - cos (u * (z - c))) / u ^ 2) / 2) (Set.Ioi 0) := (i1.add i2).div_const 2
  constructor
  · have i4 : IntegrableOn (fun u => ((1 - cos (u * (z + c))) / u ^ 2 + (1 - cos (u * (z - c))) / u ^ 2) / 2 - (1 - cos (u * z)) / u ^ 2) (Set.Ioi 0) := i5.sub i3
    exact i4.congr_fun (fun u _ => e u) measurableSet_Ioi
  · rw [← tent_abs hc, abs_eq_int, abs_eq_int, abs_eq_int, ← setIntegral_congr_fun measurableSet_Ioi (fun u _ => e u),
      integral_sub i5 i3, integral_div, integral_add i1 i2]
    ring

/-- `d χ_i` of the paper: the mean of the tent of the weight `v i` against the sum of the others. -/
def Hh (p : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 / π * ∫ u in Set.Ioi (0 : ℝ), (1 - cos (v i * u)) / u ^ 2 * ∏ j ∈ univ.erase i, (1 - p * (1 - cos (v j * u)))

theorem prod_cos_eq {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (u : ℝ) :
    ev (fun z => cos (z * u)) (∏ j ∈ s, op (1 - w j) (w j) (v j)) = ∏ j ∈ s, (1 - w j * (1 - cos (v j * u))) := by
  rw [ev_cos]; exact prod_congr rfl fun j _ => by ring

theorem Hh_integrable (p : ℝ) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    IntegrableOn (fun u => (1 - cos (v i * u)) / u ^ 2 * ∏ j ∈ univ.erase i, (1 - p * (1 - cos (v j * u)))) (Set.Ioi 0) := by
  have h := (ev_int (∏ j ∈ univ.erase i, op (1 - p) p (v j)) _ fun z => (tent_eq (hv i) z).1).1
  simpa only [prod_cos_eq] using h

/-- Larger probabilities make the mean of the tent smaller. -/
theorem tent_mono {p : ℝ} (hp : 0 ≤ p) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin n) {w : Fin n → ℝ} (hw : ∀ j, p ≤ w j) (hw' : ∀ j, w j ≤ 1 / 2) :
    ev (tent (v i)) (∏ j ∈ univ.erase i, op (1 - w j) (w j) (v j)) ≤ Hh p v i := by
  set a := ∏ j ∈ univ.erase i, op (1 - w j) (w j) (v j) with ha
  have h := ev_int a _ fun z => (tent_eq (hv i) z).1
  have e : ev (tent (v i)) a = 2 / π * ev (fun z => ∫ u in Set.Ioi (0 : ℝ), (1 - cos (v i * u)) / u ^ 2 * cos (z * u)) a := by
    rw [← ev_fun]; congr 1; funext z; rw [(tent_eq (hv i) z).2]
  rw [e, h.2, Hh]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on h.1 (Hh_integrable p hv i) measurableSet_Ioi fun u _ => ?_) (by positivity)
  rw [ha, prod_cos_eq]
  have hc := fun j => And.intro (neg_one_le_cos (v j * u)) (cos_le_one (v j * u))
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_) (div_nonneg (by linarith [(hc i).2]) (sq_nonneg _))
  · nlinarith [hc j, hw j, hw' j]
  · nlinarith [hc j, hw j, hw' j]

/-- The sine of the absolute value under the two shifts. -/
theorem sin_shift (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : (sin (t * |z + c|) + sin (t * |z - c|)) / 2 = cos (t * c) * sin (t * |z|) + sin (t * tent c z) := by
  have key : ∀ z, 0 ≤ z → (sin (t * |z + c|) + sin (t * |z - c|)) / 2 = cos (t * c) * sin (t * |z|) + sin (t * tent c z) := fun z h => by
    rw [tent, abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ z + c)]
    rcases le_total c z with h' | h'
    · rw [abs_of_nonneg (by linarith : 0 ≤ z - c), max_eq_right (by linarith), mul_zero, sin_zero, mul_add, mul_sub, sin_add, sin_sub]; ring
    · rw [abs_of_nonpos (by linarith : z - c ≤ 0), max_eq_left (by linarith), mul_add, neg_sub, mul_sub, sin_add, sin_sub]; ring
  rcases le_total 0 z with h | h
  · exact key z h
  · have := key (-z) (by linarith)
    rw [show -z + c = -(z - c) by ring, show -z - c = -(z + c) by ring, tent, abs_neg, abs_neg, abs_neg] at this
    rw [tent, ← this]; ring

/-- `F(z) = sin (t |z|)`. -/
def Fs (t z : ℝ) : ℝ := sin (t * |z|)

theorem ev_Fs (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (a : Alg) (α β : ℝ) :
    ev (Fs t) (a * op α β c) = (α + β * cos (t * c)) * ev (Fs t) a + β * ev (fun z => sin (t * tent c z)) a := by
  rw [ev_op]
  have h := ev_lin (Fs t) (fun z => sin (t * tent c z)) (cos (t * c)) 1 a
  have e : (fun z => (Fs t (z + c) + Fs t (z - c)) / 2) = fun z => cos (t * c) * Fs t z + 1 * sin (t * tent c z) := by
    funext z; simp only [Fs]; rw [sin_shift t hc]; ring
  rw [e, h]; ring

section eight
variable {p t : ℝ} {v : Fin n → ℝ}

/-- The mean of the sine on the masks is nonnegative. -/
theorem ev_Fs_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (hs : ∀ i, t * v i ≤ π) (s : Finset (Fin n)) :
    0 ≤ ev (Fs t) (∏ i ∈ s, op (1 - p) p (v i)) := by
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def, ev_single, Fs]
  | insert i s hi ih =>
    rw [prod_insert hi, mul_comm, ev_Fs t (hv i)]
    refine add_nonneg (mul_nonneg (by nlinarith [neg_one_le_cos (t * v i)]) ih) (mul_nonneg hp ?_)
    refine Nn.prod s (fun _ _ => by linarith) (fun _ _ => hp) _ fun z => ?_
    have h1 : tent (v i) z ≤ v i := max_le (by linarith [abs_nonneg z]) (hv i)
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht (tent_nonneg _ _)) ((mul_le_mul_of_nonneg_left h1 ht).trans (hs i))

/-- The defect of one coordinate. -/
def Ed (p t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  p * (1 - p) * t * ((1 - cos (t * v i)) / (1 - p + p * cos (t * v i))) * (∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j))) * Hh p v i

theorem common (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, p ≤ (1 - p) * cos (t * v i)) (S : Finset (Fin n)) (i : Fin n) :
    ev (tent (v i)) (∏ j ∈ univ.erase i, op (if j ∈ S then (1 - p) * cos (t * v j) else cos (t * v j) / (1 - p + p * cos (t * v j)) * (1 - p))
      (if j ∈ S then p else cos (t * v j) / (1 - p + p * cos (t * v j)) * p) (v j)) ≤ (∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j))) * Hh p v i := by
  have hC : ∀ j, 0 < cos (t * v j) := fun j => by have := hc j; by_contra h; push Not at h; nlinarith
  have hP : ∀ j, 0 < 1 - p + p * cos (t * v j) := fun j => by have := hC j; have := mul_pos hp this; linarith
  have hR : ∀ j, 0 < p + (1 - p) * cos (t * v j) := fun j => by have := hc j; linarith
  set r : Fin n → ℝ := fun j => if j ∈ S then p + (1 - p) * cos (t * v j) else cos (t * v j) / (1 - p + p * cos (t * v j)) with hr
  set w : Fin n → ℝ := fun j => if j ∈ S then p / (p + (1 - p) * cos (t * v j)) else p with hw
  have r0 : ∀ j, 0 ≤ r j := fun j => by
    simp only [hr]; split_ifs
    · exact (hR j).le
    · exact (div_pos (hC j) (hP j)).le
  have r1 : ∀ j, r j ≤ p + (1 - p) * cos (t * v j) := fun j => by
    simp only [hr]; split_ifs
    · exact le_rfl
    · rw [div_le_iff₀ (hP j)]
      nlinarith [mul_nonneg (mul_nonneg hp.le (by linarith : 0 ≤ 1 - p)) (sq_nonneg (1 - cos (t * v j)))]
  have e : ∀ j, op (if j ∈ S then (1 - p) * cos (t * v j) else cos (t * v j) / (1 - p + p * cos (t * v j)) * (1 - p))
      (if j ∈ S then p else cos (t * v j) / (1 - p + p * cos (t * v j)) * p) (v j) = r j • op (1 - w j) (w j) (v j) := fun j => by
    simp only [op, smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul, hr, hw]
    have := (hR j).ne'
    split_ifs
    · congr 3 <;> field_simp; ring
    · congr 3 <;> ring
  rw [prod_congr rfl fun j _ => e j, prod_smul, ev_smul]
  have w0 : ∀ j, p ≤ w j := fun j => by
    simp only [hw]; split_ifs
    · rw [le_div_iff₀ (hR j)]; nlinarith [mul_nonneg (mul_nonneg hp.le (by linarith : 0 ≤ 1 - p)) (by linarith [cos_le_one (t * v j)] : 0 ≤ 1 - cos (t * v j)), mul_pos hp hp]
    · exact le_rfl
  have w1 : ∀ j, w j ≤ 1 / 2 := fun j => by
    simp only [hw]; split_ifs
    · rw [div_le_iff₀ (hR j)]; linarith [hc j]
    · linarith
  have h0 : 0 ≤ ev (tent (v i)) (∏ j ∈ univ.erase i, op (1 - w j) (w j) (v j)) :=
    Nn.prod _ (fun j _ => by linarith [w1 j]) (fun j _ => hp.le.trans (w0 j)) _ fun z => tent_nonneg _ _
  exact mul_le_mul (prod_le_prod₀ (fun j _ => r0 j) fun j _ => r1 j) (tent_mono hp.le hv i w0 w1) h0 (prod_nonneg fun j _ => (hR j).le)

/-- (6.6). -/
theorem eight (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (hc : ∀ i, p ≤ (1 - p) * cos (t * v i)) :
    (EI p fun I => (∏ i ∈ univ \ I, cos (t * v i)) * Ex fun x => sin (t * |lin (restr v I) x|)) ≤
      (∏ i, cos (t * v i) / (1 - p + p * cos (t * v i))) * (EI p fun I => Ex fun x => sin (t * |lin (restr v I) x|)) + ∑ i, Ed p t v i := by
  have hC : ∀ j, 0 < cos (t * v j) := fun j => by have := hc j; by_contra h; push Not at h; nlinarith
  have hP : ∀ j, 0 < 1 - p + p * cos (t * v j) := fun j => by have := hC j; have := mul_pos hp this; linarith
  set ρ : Fin n → ℝ := fun i => cos (t * v i) / (1 - p + p * cos (t * v i)) with hρ
  have h1 := ev_masks (Fs t) v (fun i => cos (t * v i)) p
  have h2 := ev_masks (Fs t) v (fun _ => 1) p
  simp only [mul_one, prod_const_one, one_mul] at h2
  set X : Finset (Fin n) → Fin n → Alg := fun S i => op (if i ∈ S then (1 - p) * cos (t * v i) else ρ i * (1 - p)) (if i ∈ S then p else ρ i * p) (v i) with hX
  have tel : ∀ S : Finset (Fin n), ev (Fs t) (∏ i, X S i) ≤ (∏ i, ρ i) * ev (Fs t) (∏ i, op (1 - p) p (v i)) + ∑ i ∈ S, Ed p t v i := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have e : ∀ i, X ∅ i = ρ i • op (1 - p) p (v i) := fun i => by
        simp only [hX, notMem_empty, ite_false, op, smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul]
        rw [show ρ i * p / 2 = ρ i * (p / 2) by ring]
      rw [prod_congr rfl fun i _ => e i, prod_smul, ev_smul, sum_empty, add_zero]
    | insert i S hi ih =>
      have e : ∏ j ∈ univ.erase i, X (insert i S) j = ∏ j ∈ univ.erase i, X S j := prod_congr rfl fun j hj => by
        simp only [hX, mem_insert, (mem_erase.1 hj).1, false_or]
      have e1 := mul_prod_erase univ (X (insert i S)) (mem_univ i)
      have e2 := mul_prod_erase univ (X S) (mem_univ i)
      rw [← e1, e, mul_comm]
      rw [← e2, mul_comm] at ih
      set a := ∏ j ∈ univ.erase i, X S j with ha
      have x1 : X (insert i S) i = op ((1 - p) * cos (t * v i)) p (v i) := by simp [hX]
      have x2 : X S i = op (ρ i * (1 - p)) (ρ i * p) (v i) := by simp [hX, hi]
      rw [x2, ev_Fs t (hv i)] at ih
      rw [x1, ev_Fs t (hv i), sum_insert hi]
      have h3 := common hp hp1 hv hc S i
      change ev (tent (v i)) a ≤ _ at h3
      have hN : Nn a := Nn.prod _ (fun j _ => by
          split_ifs
          · exact mul_nonneg (by linarith) (hC j).le
          · exact mul_nonneg (div_pos (hC j) (hP j)).le (by linarith)) fun j _ => by
          split_ifs
          · exact hp.le
          · exact mul_nonneg (div_pos (hC j) (hP j)).le hp.le
      have h4 : ev (fun z => sin (t * tent (v i) z)) a ≤ t * ev (tent (v i)) a := by
        rw [← ev_fun]; exact hN.mono fun z => sin_le (mul_nonneg ht (tent_nonneg (v i) z))
      have h5 : ev (fun z => sin (t * tent (v i) z)) a ≤ t * ((∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j))) * Hh p v i) := h4.trans (mul_le_mul_of_nonneg_left h3 ht)
      have h0 : ρ i * (1 - p + p * cos (t * v i)) = cos (t * v i) := div_mul_cancel₀ _ (hP i).ne'
      have h6 : ρ i * (1 - p) + ρ i * p * cos (t * v i) = cos (t * v i) := by linarith
      have h7 : p - ρ i * p = p * (1 - p) * ((1 - cos (t * v i)) / (1 - p + p * cos (t * v i))) := by
        refine mul_right_cancel₀ (hP i).ne' ?_
        rw [mul_assoc (p * (1 - p)), div_mul_cancel₀ _ (hP i).ne', sub_mul, mul_right_comm, h0]; ring
      have h8 : 0 ≤ p - ρ i * p := by
        rw [h7]; exact mul_nonneg (mul_nonneg hp.le (by linarith)) (div_nonneg (by linarith [cos_le_one (t * v i)]) (hP i).le)
      have h9 := mul_le_mul_of_nonneg_left h5 h8
      have h10 : (p - ρ i * p) * (t * ((∏ j ∈ univ.erase i, (p + (1 - p) * cos (t * v j))) * Hh p v i)) = Ed p t v i := by rw [h7, Ed]; ring
      rw [h6] at ih
      rw [h10] at h9
      rw [show (1 - p) * cos (t * v i) + p * cos (t * v i) = cos (t * v i) by ring]
      linarith
  have h3 := tel univ
  simp only [hX, mem_univ, ite_true] at h3
  rw [h1, h2] at h3
  exact h3

end eight
end
end Halfspace.Erasure.Wide

import Wide.Interfaces
import Common.Main
import Erasure.Halfspace

/-! # The dual function `W`: its coefficients, reflections, the level one, and the two families from a bound for `E|W|` -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP ErasureStatement
noncomputable section
variable {n : ℕ} {p : ℝ} {c : Consts} {g : Finset (Fin n) → Cube n → ℝ}

theorem coeff_const (r : ℝ) (S : Finset (Fin n)) : coeff (fun _ => r) S = if S = ∅ then r else 0 := by
  have h : ∀ x : Cube n, r * walsh S x = r * (walsh S x * walsh ∅ x) := fun x => by rw [walsh_empty, mul_one]
  rw [coeff, Ex_congr h, Ex_mul_left]
  have := coeff_walsh S ∅; rw [coeff] at this; rw [this]; split_ifs <;> simp

/-- The coefficients of `W`. -/
theorem coeff_Wm (hp : 0 < p) (S : Finset (Fin n)) : coeff (Wm p g) S = if S = ∅ then 0 else √p ^ (S.card - 1) * qc p g S := by
  have hd := sqrt_pos.2 hp
  have h1 : coeff (Wm p g) S = (√p ^ S.card * qc p g S - (if S = ∅ then EQ p g else 0)) / √p := by
    have e : (EI p fun I => coeff (g I) S) = Ex fun x => EI p fun I => g I x * walsh S x := EI_Ex_swap _
    rw [qc_mul hp, ← coeff_const, e, coeff, coeff, ← Ex_sub, ← Ex_div]
    refine Ex_congr fun x => ?_
    rw [EI_mul_right, Wm]; ring
  rw [h1]; split_ifs with h
  · subst h
    have : √p ^ (∅ : Finset (Fin n)).card * qc p g ∅ = EQ p g := by rw [qc_mul hp, EQ]; exact EI_congr fun I => coeff_empty _
    rw [this, sub_self, zero_div]
  · have : √p ^ S.card = √p * √p ^ (S.card - 1) := by
      rw [← pow_succ']; congr 1; have := card_pos.2 (ne_empty_iff_nonempty.1 h); omega
    rw [this]; field_simp; ring

theorem qc_odd (h : ∀ I x, g I (opp x) = -g I x) {S : Finset (Fin n)} (hS : Even S.card) : qc p g S = 0 := by
  rw [qc, EI_congr (V := fun _ => 0) fun I => coeff_odd (h I) hS]; simp [EI]

/-- For odd predictions the level 2 is empty. -/
theorem levelTwo_odd {s : Stage} (h : c.odd = true) (hz : s.z2 = 0) : LevelTwo c s := fun n g v p _ _ hg _ _ => by
  rw [hz, zero_mul]
  exact le_of_eq (sum_eq_zero fun S hS => by rw [qc_odd (hg.odd h) (by rw [(mem_filter.1 hS).2]; exact even_two)]; ring)

/-- The weight of the levels from 2. -/
def ee (c : Consts) (p : ℝ) : ℝ := if c.odd = true then p else √p

/-- What `Γ ≤ E|W|` implies for the level one. -/
theorem level_one (hp : 0 < p) (hp1 : p ≤ 1) (hg : Pred c g) (hc : G √p / √p ≤ Ex fun x => |Wm p g x|) :
    (2 / π * (1 + p / 6)) ^ 2 ≤ ∑ i, qc p g {i} ^ 2 + ee c p ^ 2 * (1 - ∑ i, qc p g {i} ^ 2) ∧
    ∃ X : Fin n → ℝ, (∀ v : Fin n → ℝ, ∑ i, v i * X i ≤ Ex fun x => |lin v x|) ∧
      2 / π * (1 + p / 6) ≤ ∑ i, X i * qc p g {i} + ee c p * (1 - (∑ i, X i ^ 2 + ∑ i, qc p g {i} ^ 2) / 2) := by
  have hd := sqrt_pos.2 hp
  have hd2 := sq_sqrt hp.le
  have hd1 : √p ≤ 1 := by rwa [sqrt_le_one]
  have h1 : 2 / π * (1 + p / 6) ≤ Ex fun x => |Wm p g x| := by
    refine le_trans ?_ hc
    rw [le_div_iff₀ hd, mul_comm]; have := G_ge3 hd.le hd1; rwa [hd2] at this
  set f : Cube n → ℝ := fun x => Real.sign (Wm p g x) with hf0
  have hf : ∀ x, |f x| ≤ 1 := fun x => by rw [hf0]; simp only; rcases Real.sign_apply_eq (Wm p g x) with h | h | h <;> rw [h] <;> simp
  set u : Finset (Fin n) → ℝ := fun S => coeff (Wm p g) S with hu
  have h2 : (Ex fun x => |Wm p g x|) = ∑ S, coeff f S * u S := by
    rw [← parseval]; refine Ex_congr fun x => ?_
    rw [hf0]; simp only
    rcases lt_trichotomy (Wm p g x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [h2] at h1
  have h5 := energy_le_one hf
  have h7 := sum_qc_sq hp hp1 hg.le hg.dep
  have e0 : u ∅ = 0 := by rw [hu]; simp only; rw [coeff_Wm hp, ite_eq_left rfl]
  have e1 : ∀ i, u {i} = qc p g {i} := fun i => by rw [hu]; simp only; rw [coeff_Wm hp]; simp
  have ee0 : 0 ≤ ee c p := by rw [ee]; split_ifs <;> positivity
  have uA : ∀ A : Finset (Fin n), 2 ≤ A.card → |u A| ≤ ee c p * |qc p g A| := fun A hA => by
    have hne : A ≠ ∅ := fun h => by rw [h] at hA; simp at hA
    rw [hu]; simp only; rw [coeff_Wm hp, ite_eq_right hne, abs_mul, abs_of_nonneg (by positivity)]
    by_cases ho : c.odd = true
    · rcases Nat.lt_or_ge A.card 3 with h | h
      · rw [qc_odd (hg.odd ho) (by rw [show A.card = 2 by omega]; exact even_two)]; simp
      · rw [ee, ite_eq_left ho]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc √p ^ (A.card - 1) ≤ √p ^ 2 := pow_le_pow_of_le_one hd.le hd1 (by omega)
          _ = p := hd2
    · rw [ee, ite_eq_right ho]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc √p ^ (A.card - 1) ≤ √p ^ 1 := pow_le_pow_of_le_one hd.le hd1 (by omega)
        _ = √p := pow_one _
  have s1 := sum_sets fun A => coeff f A ^ 2
  have s2 := sum_sets fun A => qc p g A ^ 2
  constructor
  · have h4 := sum_mul_sq_le_sq_mul_sq univ (coeff f) u
    have hu2 : ∑ A, u A ^ 2 ≤ ∑ i, qc p g {i} ^ 2 + ee c p ^ 2 * (1 - ∑ i, qc p g {i} ^ 2) := by
      rw [sum_sets, e0]; simp only [e1]
      have h6 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), u A ^ 2 ≤ ee c p ^ 2 * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun A hA => ?_
        rw [← sq_abs (u A), ← sq_abs (qc p g A), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (uA A (mem_filter.1 hA).2) 2
      have h8 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2 ≤ 1 - ∑ i, qc p g {i} ^ 2 := by
        linarith [sq_nonneg (qc p g ∅)]
      have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (ee c p))
      linarith
    have h8 : (2 / π * (1 + p / 6)) ^ 2 ≤ (∑ A, coeff f A * u A) ^ 2 := by gcongr
    have h9 : 0 ≤ ∑ A, u A ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h10 : (∑ A, coeff f A ^ 2) * ∑ A, u A ^ 2 ≤ 1 * ∑ A, u A ^ 2 := by gcongr
    linarith
  · refine ⟨fun i => coeff f {i}, fun v => ?_, ?_⟩
    · rw [← Ex_lin]; exact Ex_mono fun x => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf x))
    refine h1.trans ?_
    rw [sum_sets, e0, mul_zero, zero_add]; simp only [e1]
    have h6 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), coeff f A * u A ≤
        ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), ee c p / 2 * (coeff f A ^ 2 + qc p g A ^ 2) := by
      refine sum_le_sum fun A hA' => ?_
      have k1 : |coeff f A| * |qc p g A| ≤ (coeff f A ^ 2 + qc p g A ^ 2) / 2 := by
        rw [← sq_abs (coeff f A), ← sq_abs (qc p g A)]; nlinarith [sq_nonneg (|coeff f A| - |qc p g A|)]
      calc _ ≤ |coeff f A| * |u A| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |coeff f A| * (ee c p * |qc p g A|) := by gcongr; exact uA A (mem_filter.1 hA').2
        _ = ee c p * (|coeff f A| * |qc p g A|) := by ring
        _ ≤ ee c p * ((coeff f A ^ 2 + qc p g A ^ 2) / 2) := by gcongr
        _ = _ := by ring
    rw [← mul_sum, sum_add_distrib] at h6
    have h8 : ee c p / 2 * (∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), coeff f A ^ 2 + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), qc p g A ^ 2)
        ≤ ee c p / 2 * (2 - (∑ i, coeff f {i} ^ 2 + ∑ i, qc p g {i} ^ 2)) := by
      gcongr; linarith [sq_nonneg (qc p g ∅), sq_nonneg (coeff f ∅)]
    linarith

/-! ## Reflections -/

theorem flip_opp (J : Finset (Fin n)) (x : Cube n) : flip J (opp x) = opp (flip J x) := by
  funext i; simp only [flip_apply, opp]; split_ifs <;> rfl

/-- Reflecting coordinates: the linear coefficients can be taken nonnegative. -/
theorem reflect (hp : 0 < p) (hg : Pred c g) :
    ∃ g' : Finset (Fin n) → Cube n → ℝ, Pred c g' ∧ (∀ i, 0 ≤ qc p g' {i}) ∧ (Ex fun x => |Wm p g' x|) = Ex fun x => |Wm p g x| := by
  set J := univ.filter fun i => qc p g {i} < 0 with hJ
  have hd := sqrt_pos.2 hp
  have m : ∀ I, Ex (fun x => g I (flip J x)) = Ex (g I) := fun I => Ex_equiv (flip J) (g I)
  refine ⟨fun I x => g I (flip J x), ⟨fun I x => hg.le I _, fun I x y h => hg.dep I _ _ fun i hi => ?_, fun ho I x => ?_⟩, fun i => ?_, ?_⟩
  · simp only [flip_apply, h i hi]
  · simp only [flip_opp]; exact hg.odd ho I _
  · have h1 : ∀ I, coeff (fun x => g I (flip J x)) {i} = (if i ∈ J then -1 else 1) * coeff (g I) {i} := fun I => by
      rw [coeff_single, coeff_single, ← Ex_equiv (flip J) (fun x => g I x * sg (x i)), ← Ex_mul_left]
      refine Ex_congr fun x => ?_
      rw [flip_apply]; split_ifs <;> simp [sg_not]
    have h2 : qc p (fun I x => g I (flip J x)) {i} = (if i ∈ J then -1 else 1) * qc p g {i} := by
      rw [qc, EI_congr h1, EI_mul_left, qc]; ring
    rw [h2, hJ]; simp only [mem_filter, mem_univ, true_and]
    split_ifs with h
    · linarith
    · push Not at h; linarith
  · rw [← Ex_equiv (flip J) fun x => |Wm p g x|]
    refine Ex_congr fun x => ?_
    simp only [Wm, EQ, m]

/-! ## The families from the bound for the dual function -/

theorem corr_le (hp : 0 < p) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (h0 : Ex f = 0) :
    (EQ p fun I x => f x * g I x) ≤ √p * Ex fun x => |Wm p g x| := by
  have hd := sqrt_pos.2 hp
  have h1 : (EQ p fun I x => f x * g I x) = √p * Ex fun x => f x * Wm p g x := by
    have e : ∀ x, √p * (f x * Wm p g x) = f x * (EI p fun I => g I x) - f x * EQ p g := fun x => by rw [Wm]; field_simp
    rw [← Ex_mul_left, Ex_congr e, Ex_sub, Ex_mul_right, h0, zero_mul, sub_zero, EQ, EI_Ex_swap]
    exact Ex_congr fun x => EI_mul_left _ _
  rw [h1]; refine mul_le_mul_of_nonneg_left (Ex_mono fun x => (le_abs_self _).trans ?_) hd.le
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf x)

/-- The bound for the dual function. -/
def Core (c : Consts) : Prop :=
  ∀ (n : ℕ) (p : ℝ) (g : Finset (Fin n) → Cube n → ℝ), 0 < p → p ≤ c.p0 → Pred c g → (Ex fun x => |Wm p g x|) < G √p / √p

theorem balancedFamily_of_core (ho : c.odd = false) (h : Core c) : balancedFamily c.p0 := fun n p h0 h1 f hf0 hf g hg dep => by
  simp only [prob_eq, mean_eq] at *
  have := h n p g h0 h1 ⟨hg, dep, fun h => by rw [ho] at h; exact absurd h (by decide)⟩
  rw [lt_div_iff₀ (sqrt_pos.2 h0), mul_comm] at this
  exact (corr_le h0 hf hf0).trans_lt this

theorem oddFamily_of_core (h : Core c) : oddFamily c.p0 := fun n p h0 h1 f hf0 hf g hg dep => by
  simp only [prob_eq, mean_eq] at *
  have hodd : ∀ x, f (opp x) = -f x := hf0
  have hz : Ex f = 0 := by rw [← coeff_empty]; exact coeff_odd hodd (by simp)
  set g' : Finset (Fin n) → Cube n → ℝ := fun I x => (g I x - g I (opp x)) / 2
  have := h n p g' h0 h1 ⟨fun I x => ?_, fun I x y hxy => ?_, fun _ I x => ?_⟩
  · rw [lt_div_iff₀ (sqrt_pos.2 h0), mul_comm] at this
    refine lt_of_eq_of_lt (EI_congr fun I => ?_) ((corr_le h0 hf hz).trans_lt this)
    have e := Ex_equiv oppE fun x => f x * g I x
    have e2 : ∀ x, f (oppE x) * g I (oppE x) = -(f x * g I (opp x)) := fun x => by rw [show oppE x = opp x from rfl, hodd]; ring
    rw [Ex_congr e2, Ex_neg] at e
    have e3 : ∀ x, f x * g' I x = (f x * g I x - f x * g I (opp x)) / 2 := fun x => by simp only [g']; ring
    rw [Ex_congr e3, Ex_div, Ex_sub]; linarith
  · have a := abs_le.1 (hg I x); have b := abs_le.1 (hg I (opp x)); rw [abs_le]; constructor <;> simp only [g'] <;> linarith [a.1, a.2, b.1, b.2]
  · simp only [g']; rw [dep I x y hxy, dep I (opp x) (opp y) fun i hi => by simp [opp, hxy i hi]]
  · simp only [g', opp_opp]; ring

end
end Halfspace.Erasure.Wide

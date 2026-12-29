import Common.NormF.Mean
import Common.Row200
import Common.Easy

/-! # The ordinary norm: `Norm`, for every row with `p0 ≤ 1/200` 

The function need not be odd. The cube is the law at `p = 1`: the predictor is `f` on the full mask and zero elsewhere. -/
namespace Halfspace.Erasure.OP
open Real Finset Noise MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem EI_one_eq (U : Finset (Fin n) → ℝ) : EI 1 U = U univ := by
  rw [EI, sum_eq_single univ (fun I _ hI => ?_) (by simp)]
  · simp [mu]
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by by_contra h; push Not at h; exact hI (eq_univ_iff_forall.2 h)
    rw [mu, prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

theorem zq_one (v : Fin n → ℝ) (x : Cube n) : zq 1 v univ x = lin v x := by
  rw [zq, sqrt_one, div_one]; congr 1; funext i; simp [restr]

/-- The norm on the cube, with the deficit written out. -/
theorem norm_core {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, v i ^ 2 ≤ 1 / 80) (hb : B4 v ≤ 1 / 2000) :
    starA (fun A => coeff f A - Hc v A) ≤ 16 / 5 * √(B4 v) + 31 / 10 * √(k0 + B4 v - (Ex fun x => |lin v x|) + cap f v) := by
  have hB : 0 < B4 v := by
    have h1 := B4_pos hv
    rcases (B4_nonneg v).eq_or_lt with h | h
    · rw [← h, mul_zero] at h1; linarith
    · exact h
  have hD : 0 ≤ k0 + B4 v - (Ex fun x => |lin v x|) + cap f v := by
    have h1 := (abs_le.1 (Analytic.abs_mean n v hv)).2
    linarith [cap_nonneg hf v]
  set D := k0 + B4 v - (Ex fun x => |lin v x|) + cap f v with hDd
  set b := B4 v
  have hT := TF_pos hB
  set g : Finset (Fin n) → Cube n → ℝ := fun I => if I = univ then f else fun _ => 0 with hg
  have gu : g univ = f := by simp [hg]
  have g1 : ∀ I x, |g I x| ≤ 1 := fun I x => by
    by_cases h : I = univ
    · rw [h, gu]; exact hf x
    · simp [hg, h]
  have gd : ∀ I, Dep I (g I) := fun I => by
    by_cases h : I = univ
    · rw [h, gu]; intro x y hxy; rw [funext fun i => hxy i (mem_univ i)]
    · intro x y _; simp [hg, h]
  have q1 : ∀ A, qc 1 g A = coeff f A := fun A => by rw [qc, EI_one_eq, gu]; simp
  have m1 : (EQ 1 fun I x => |zq 1 v I x|) = Ex fun x => |lin v x| := by rw [EQ, EI_one_eq]; simp only [zq_one]
  have a1 : capQ 1 g v = cap f v := by rw [capQ, EQ, EI_one_eq]; simp only [zq_one, gu, cap]
  have hE : M0 1 v (TF b) - (EQ 1 fun I x => |zq 1 v I x|) + capQ 1 g v ≤ D + 0.36 * b := by
    rw [m1, a1]; linarith [M0_F hv hB hb]
  have hJ := J_F hv hB hb
  have hBf := Bf_int
  have sB := sqrt_nonneg b
  have sD := sqrt_nonneg D
  refine starA_le _ (by positivity) fun c hc => ?_
  have h1 := lemma2 one_pos le_rfl v c hT (G := fun t => 64 / 27 * exp (3 / 640 * t ^ 2 - damp 1 v t / 4)) (by have := continuous_damp (p := 1) v; fun_prop)
    (fun t _ => Jc_le one_pos le_rfl hs hc t) hJ hc.sq g1 gd (by positivity) (by norm_num) hE
  have h2 := La_sub one_pos v hT hc (hBf.1.const_mul √b) fun t ht => er_F hv hs hB hb ht
  rw [integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hBf.2 sB
  have h4 : ∑ S, c S * (coeff f S - Hc v S) = ∑ S, c S * qc 1 g S - ∑ S, c S * Hc v S := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun S _ => by rw [q1]; ring
  have h5 : √((1.98 + 1 / 4) * (D + 0.36 * b)) ≤ 1.4934 * √D + 0.8961 * √b := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 := sq_sqrt hD
    have e2 := sq_sqrt hB.le
    nlinarith [mul_nonneg sD sB]
  rw [h4]; linarith

/-- The step `Norm`, for every row in the range. -/
theorem norm_of {c : Consts} (h1 : c.p0 ≤ 1 / 200) (h2 : c.b0 * c.p0 ≤ 1 / 2000) (h3 : 1 ≤ c.ca) (h4 : 16 / 5 ≤ c.xB) (h5 : 31 / 10 ≤ c.xD) : Norm c := by
  intro n f v hf hv hb
  refine (norm_core hf hv.unit (fun i => (hv.small i).trans (by linarith)) (hb.trans h2)).trans ?_
  have hB := B4_nonneg v
  have : k0 + B4 v - (Ex fun x => |lin v x|) + cap f v ≤ Df c f v := by
    rw [Df]; have := mul_le_mul_of_nonneg_right h3 hB; linarith
  gcongr

theorem norm : Norm row := norm_of (by norm_num [row]) (by norm_num [row]) (by norm_num [row]) (by norm_num [row]) (by norm_num [row])

end
end Halfspace.Erasure.OP

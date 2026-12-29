import Wide.PertInt

/-! # Lemma 3.1 with abstract majorants of the coefficient: the assembly -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The absolute mean of `U + δ P` from the bounds at the single frequencies. -/
theorem abs_mean_pert (hp : 0 < p) (hp1 : p ≤ 1 / 20) (v : Fin n → ℝ) (P : Cube n → ℝ) (δ : ℝ) {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 L)) (hJ : ∀ t ∈ Set.Ioc 0 L, JcT (1 / 5) 1 v (coeff P) t ≤ g t) :
    (Ex fun x => |lin v x + δ * P x|) ≤ (Ex fun x => 2 / π * ∫ t in Set.Ioc 0 L, (1 - cos (t * lin v x)) / t ^ 2) + δ * (Ex fun x => P x * sL L (lin v x))
      + δ ^ 2 * (1 / π * ∫ t in Set.Ioc 0 L, g t) + 2 / π * (1 / L + 2 * √p * ∫ t in Set.Ioi (2 * √p * L), phi p v t / t ^ 2) := by
  have t0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have t1 : (1 / 5 : ℝ) < 1 := by norm_num
  -- the mean over the withheld sets
  have s1 : ∀ x, |lin v x + δ * P x| ≤ EI (1 / 5) fun R => |lin v x + δ * PR (1 / 5) P R x| := fun x => by
    have h1 : lin v x + δ * P x = EI (1 / 5) fun R => lin v x + δ * PR (1 / 5) P R x := by rw [EI_add, EI_const, EI_mul_left, PR_mean t1]
    rw [h1, abs_le]
    constructor
    · have := EI_mono (p := 1 / 5) t0 t1.le fun R => neg_abs_le (lin v x + δ * PR (1 / 5) P R x)
      have h2 := EI_mul_left (p := 1 / 5) (fun R => |lin v x + δ * PR (1 / 5) P R x|) (-1)
      simp only [neg_mul, one_mul] at h2; linarith
    · exact EI_mono t0 t1.le fun R => le_abs_self _
  have s2 : (Ex fun x => EI (1 / 5) fun R => |lin v x + δ * PR (1 / 5) P R x|) = EI (1 / 5) fun R => Ex fun x => |lin v x + δ * PR (1 / 5) P R x| := by
    simp only [EI]; rw [Ex_sum]; exact sum_congr rfl fun R _ => Ex_mul_left ..
  refine (Ex_mono s1).trans ?_
  rw [s2]
  have i1 := fun R : Finset (Fin n) => Ex_integral fun x => one_sub_cos_integrable (lin v x + δ * PR (1 / 5) P R x)
  have i2 := EI_integral (p := 1 / 5) fun R => (i1 R).1
  have s3 : (EI (1 / 5) fun R => Ex fun x => |lin v x + δ * PR (1 / 5) P R x|) =
      2 / π * ∫ t in Set.Ioi (0 : ℝ), EI (1 / 5) fun R => Ex fun x => (1 - cos (t * (lin v x + δ * PR (1 / 5) P R x))) / t ^ 2 := by
    rw [← i2.2, ← EI_mul_left]; exact EI_congr fun R => by
      rw [← (i1 R).2, ← Ex_mul_left]; exact Ex_congr fun x => abs_eq_int _
  have e3 : ∀ t, (EI (1 / 5) fun R => Ex fun x => (1 - cos (t * (lin v x + δ * PR (1 / 5) P R x))) / t ^ 2) = (1 - CR (1 / 5) v P δ t) / t ^ 2 := fun t => by
    have : ∀ R : Finset (Fin n), (Ex fun x => (1 - cos (t * (lin v x + δ * PR (1 / 5) P R x))) / t ^ 2) =
        1 / t ^ 2 - 1 / t ^ 2 * Ex fun x => cos (t * (lin v x + δ * PR (1 / 5) P R x)) := fun R => by
      rw [← Ex_mul_left]
      have h := Ex_mul_left (n := n) (fun _ => (1 : ℝ)) (1 / t ^ 2)
      rw [Ex_one, mul_one] at h
      nth_rw 1 [← h]; rw [← Ex_sub]; exact Ex_congr fun x => by ring
    rw [EI_congr this, EI_sub, EI_const, EI_mul_left, CR]; ring
  have i3 := i2.1
  simp only [e3] at i3 s3
  -- the low band
  have l1 : ∀ x : Cube n, IntegrableOn (fun t => (1 - cos (t * lin v x)) / t ^ 2 + δ * (P x * (sin (t * lin v x) / t))) (Set.Ioc 0 L) := fun x =>
    ((one_sub_cos_integrable _).mono_set Set.Ioc_subset_Ioi_self).add (((sin_div_integrable _ L).const_mul _).const_mul _)
  have l2 := Ex_integral_Ioc l1
  have low : ∫ t in Set.Ioc 0 L, (1 - CR (1 / 5) v P δ t) / t ^ 2 ≤
      (∫ t in Set.Ioc 0 L, Ex fun x => (1 - cos (t * lin v x)) / t ^ 2 + δ * (P x * (sin (t * lin v x) / t))) + δ ^ 2 / 2 * ∫ t in Set.Ioc 0 L, g t := by
    rw [← integral_const_mul, ← integral_add l2.1 (hg.const_mul _)]
    refine setIntegral_mono_on (i3.mono_set Set.Ioc_subset_Ioi_self) (l2.1.add (hg.const_mul _)) measurableSet_Ioc fun t ht => ?_
    have h0 : 0 < t := ht.1
    have h1 := CR_low t0 t1 v P δ t
    have h2 : t ^ 2 * δ ^ 2 / 2 * JcT (1 / 5) 1 v (coeff P) t ≤ t ^ 2 * δ ^ 2 / 2 * g t := by gcongr; exact hJ t ht
    have h3 : (Ex fun x => (1 - cos (t * lin v x)) / t ^ 2 + δ * (P x * (sin (t * lin v x) / t))) = (1 - cosP v t) / t ^ 2 + δ / t * Ex fun x => P x * sin (t * lin v x) := by
      rw [Ex_add, Ex_div, Ex_sub, Ex_one, cosP_mean, ← Ex_mul_left]; congr 1; exact Ex_congr fun x => by ring
    rw [h3, div_le_iff₀ (by positivity)]
    refine le_trans (by linarith : _ ≤ 1 - (cosP v t - t * δ * (Ex fun x => P x * sin (t * lin v x)) - t ^ 2 * δ ^ 2 / 2 * g t)) (le_of_eq ?_)
    field_simp; ring
  have e4 : (Ex fun x => 2 / π * ∫ t in Set.Ioc 0 L, (1 - cos (t * lin v x)) / t ^ 2) + δ * (Ex fun x => P x * sL L (lin v x)) =
      2 / π * ∫ t in Set.Ioc 0 L, Ex fun x => (1 - cos (t * lin v x)) / t ^ 2 + δ * (P x * (sin (t * lin v x) / t)) := by
    rw [← l2.2, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add]; refine Ex_congr fun x => ?_
    rw [integral_add ((one_sub_cos_integrable _).mono_set Set.Ioc_subset_Ioi_self) (((sin_div_integrable _ L).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, sL_eq hL.le]; ring
  -- the high band
  have hh := high_int hL hp (hp1.trans (by norm_num)) v
  have high : ∫ t in Set.Ioi L, (1 - CR (1 / 5) v P δ t) / t ^ 2 ≤ 1 / L + 2 * √p * ∫ t in Set.Ioi (2 * √p * L), phi p v t / t ^ 2 := by
    rw [← hh.2]
    refine setIntegral_mono_on (i3.mono_set (Set.Ioi_subset_Ioi hL.le)) hh.1 measurableSet_Ioi fun t _ => ?_
    have h1 := CR_high t0 t1 v P δ t
    have h2 := prod_le_phi hp hp1 v t
    gcongr; linarith
  have sp : ∫ t in Set.Ioi (0 : ℝ), (1 - CR (1 / 5) v P δ t) / t ^ 2 = (∫ t in Set.Ioc 0 L, (1 - CR (1 / 5) v P δ t) / t ^ 2) + ∫ t in Set.Ioi L, (1 - CR (1 / 5) v P δ t) / t ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hL.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (i3.mono_set Set.Ioc_subset_Ioi_self) (i3.mono_set (Set.Ioi_subset_Ioi hL.le))
  rw [s3, sp, e4]
  have hK : (0 : ℝ) ≤ 2 / π := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add low high) hK
  refine this.trans (le_of_eq ?_); ring

/-- Lemma 3.1 from the majorants `A2`, `A3` of the coefficient. -/
theorem perturb_of (hp : 0 < p) (hp1 : p ≤ 1 / 20) {v : Fin n → ℝ} (hB : 0 < B4 v) {k ε J2 J3 : ℝ} (hk : 0 < k) (hε : 0 ≤ ε)
    {W P : Cube n → ℝ} {R : ℝ → ℝ} {A2 A3 : ℝ → ℝ} (h2 : IntegrableOn A2 (Set.Ioc 0 (LB v))) (h3 : IntegrableOn A3 (Set.Ioc 0 (LB v)))
    (hJ : ∀ t ∈ Set.Ioc 0 (LB v), JcT (1 / 5) 1 v (coeff P) t ≤ A2 t * sq2 P + A3 t * sqp P)
    (j2 : 1 / π * ∫ t in Set.Ioc 0 (LB v), A2 t ≤ J2) (j3 : 1 / π * ∫ t in Set.Ioc 0 (LB v), A3 t ≤ J3)
    (hW : ∀ x, W x = k * lin v x + P x - R (lin v x))
    (h : (Ex fun x => |W x|) ≤ (Ex fun x => |k * lin v x + P x|) - (Ex fun x => |R (lin v x)|) + ε * (Ex fun x => P x ^ 2) / k) :
    (Ex fun x => |W x|) ≤ (Ex fun x => W x * sL (LB v) (lin v x)) + (Ex fun x => sL (LB v) (lin v x) * R (lin v x) - |R (lin v x)|)
      + bdry p v k + ((J2 + ε) * sq2 P + (J3 + ε) * sqp P) / k := by
  have hL := (LB_sq hB).1
  have m := abs_mean_pert hp hp1 v P (1 / k) hL ((h2.mul_const (sq2 P)).add (h3.mul_const (sqp P))) hJ
  simp only [Pi.add_apply] at m
  rw [integral_add (h2.mul_const _) (h3.mul_const _), integral_mul_const, integral_mul_const] at m
  have e1 : (Ex fun x => |k * lin v x + P x|) = k * Ex fun x => |lin v x + 1 / k * P x| := by
    rw [← Ex_mul_left]; refine Ex_congr fun x => ?_
    rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]; congr 1; field_simp
  have s2 : 0 ≤ sq2 P := sum_nonneg fun _ _ => sq_nonneg _
  have s3 : 0 ≤ sqp P := sum_nonneg fun _ _ => by positivity
  have e2 : (Ex fun x => P x ^ 2) ≤ sq2 P + sqp P := by
    rw [Ex_sq_eq, ← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => S.card = 2)]
    refine add_le_add le_rfl (sum_le_sum fun S _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
  have e3 : (Ex fun x => P x * sL (LB v) (lin v x)) + k * (Ex fun x => 2 / π * ∫ t in Set.Ioc 0 (LB v), (1 - cos (t * lin v x)) / t ^ 2) =
      (Ex fun x => W x * sL (LB v) (lin v x)) + (Ex fun x => sL (LB v) (lin v x) * R (lin v x)) + k * (2 / π * ((cosP v (LB v) - 1) / LB v)) := by
    have a : (Ex fun x => 2 / π * ((cos (LB v * lin v x) - 1) / LB v)) = 2 / π * ((cosP v (LB v) - 1) / LB v) := by
      rw [Ex_mul_left, Ex_div, Ex_sub, Ex_one, cosP_mean]
    rw [← a, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add, ← Ex_add, ← Ex_add]
    refine Ex_congr fun x => ?_
    rw [← low_terms hL, hW]; ring
  have a1 := mul_le_mul_of_nonneg_left m hk.le
  have a2 := mul_le_mul_of_nonneg_right j2 s2
  have a3 := mul_le_mul_of_nonneg_right j3 s3
  have a4 := mul_le_mul_of_nonneg_left e2 hε
  have a5 := div_le_div_of_nonneg_right (add_le_add (add_le_add a2 a3) a4) hk.le
  rw [Ex_sub]
  refine h.trans ?_
  rw [e1]
  set I2 := ∫ t in Set.Ioc 0 (LB v), A2 t
  set I3 := ∫ t in Set.Ioc 0 (LB v), A3 t
  set T := ∫ t in Set.Ioi (2 * √p * LB v), phi p v t / t ^ 2 with hT
  have b1 : k * ((Ex fun x => 2 / π * ∫ t in Set.Ioc 0 (LB v), (1 - cos (t * lin v x)) / t ^ 2) + 1 / k * (Ex fun x => P x * sL (LB v) (lin v x))
      + (1 / k) ^ 2 * (1 / π * (I2 * sq2 P + I3 * sqp P)) + 2 / π * (1 / LB v + 2 * √p * T)) =
      ((Ex fun x => P x * sL (LB v) (lin v x)) + k * (Ex fun x => 2 / π * ∫ t in Set.Ioc 0 (LB v), (1 - cos (t * lin v x)) / t ^ 2))
        + (1 / π * I2 * sq2 P + 1 / π * I3 * sqp P) / k + k * (2 / π * (1 / LB v + 2 * √p * T)) := by field_simp; ring
  rw [b1, e3] at a1
  have b2 : bdry p v k = k * (2 / π * ((cosP v (LB v) - 1) / LB v)) + k * (2 / π * (1 / LB v + 2 * √p * T)) := by
    rw [bdry, ← hT]; field_simp; ring
  rw [b2]
  have b3 : ((J2 + ε) * sq2 P + (J3 + ε) * sqp P) / k = (J2 * sq2 P + J3 * sqp P + ε * (sq2 P + sqp P)) / k := by ring
  have b4 : (1 / π * I2 * sq2 P + 1 / π * I3 * sqp P + ε * (Ex fun x => P x ^ 2)) / k = (1 / π * I2 * sq2 P + 1 / π * I3 * sqp P) / k + ε * (Ex fun x => P x ^ 2) / k := by ring
  rw [b3]; rw [b4] at a5
  linarith

end
end Halfspace.Erasure.Wide

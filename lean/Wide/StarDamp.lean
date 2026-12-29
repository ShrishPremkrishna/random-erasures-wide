import Common.Pert

/-! # The damping by convexity (Lemma 7.4): `μ ≥ (1 - cos u) / b`, `u = t √b ≤ 2π`

`2 (1 - cos x) / x²` is, as a function of `y = x²` up to `4π²`, a product of the squares `(1 - y / (4π² j²))²`, all convex and decreasing. So the product, extended by zero, is convex. -/
namespace Halfspace.Erasure.Wide
open Real Finset OP Filter Topology
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- One factor. -/
def qf (j : ℕ) (y : ℝ) : ℝ := max (1 - y * (4 * π ^ 2 * ((j : ℝ) + 1) ^ 2)⁻¹) 0 ^ 2

def Qf (N : ℕ) (y : ℝ) : ℝ := ∏ j ∈ range N, qf j y

theorem qf_nn (j : ℕ) (y : ℝ) : 0 ≤ qf j y := sq_nonneg _

theorem qf_anti (j : ℕ) : Antitone (qf j) := fun x y h => by
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_right h (by positivity)) _)) 2

theorem qf_convex (j : ℕ) : ConvexOn ℝ Set.univ (qf j) := by
  have h1 : ConvexOn ℝ Set.univ fun y : ℝ => 1 - y * (4 * π ^ 2 * ((j : ℝ) + 1) ^ 2)⁻¹ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]; linear_combination -hab
  exact (h1.sup (convexOn_const 0 convex_univ)).pow (fun y _ => le_max_right _ _) 2

theorem Qf_all (N : ℕ) : ConvexOn ℝ Set.univ (Qf N) ∧ Antitone (Qf N) ∧ ∀ y, 0 ≤ Qf N y := by
  induction N with
  | zero => exact ⟨by rw [show Qf 0 = fun _ => (1 : ℝ) from funext fun _ => by simp [Qf]]; exact convexOn_const 1 convex_univ, fun _ _ _ => by simp [Qf], fun _ => by simp [Qf]⟩
  | succ N ih =>
    have e : Qf (N + 1) = Qf N * qf N := by funext y; simp [Qf, prod_range_succ]
    rw [e]
    refine ⟨ih.1.mul (qf_convex N) (fun y _ => ih.2.2 y) (fun y _ => qf_nn N y) ((ih.2.1.monovary (qf_anti N)).monovaryOn _), fun x y h => ?_, fun y => mul_nonneg (ih.2.2 y) (qf_nn N y)⟩
    exact mul_le_mul (ih.2.1 h) (qf_anti N h) (qf_nn N y) (ih.2.2 x)

theorem Qf_lim {x : ℝ} (hx : 0 ≤ x) : ∃ L, Tendsto (fun N => Qf N (x ^ 2)) atTop (𝓝 L) ∧ L * x ^ 2 ≤ 2 * (1 - cos x) ∧ (x ≤ 2 * π → L * x ^ 2 = 2 * (1 - cos x)) := by
  rcases le_or_gt x (2 * π) with h | h
  · rcases hx.eq_or_lt with h0 | h0
    · refine ⟨1, ?_, by rw [← h0]; simp, fun _ => by rw [← h0]; simp⟩
      refine tendsto_const_nhds.congr fun N => ?_
      rw [← h0]; simp [Qf, qf]
    · have hz : π * (x / (2 * π)) ≠ 0 := by positivity
      have h1 := ((tendsto_euler_sin_prod (x / (2 * π))).div_const (π * (x / (2 * π)))).pow 2
      have e : 2 * (1 - cos x) = (sin (π * (x / (2 * π))) / (π * (x / (2 * π)))) ^ 2 * x ^ 2 := by
        rw [show π * (x / (2 * π)) = x / 2 by field_simp, div_pow, sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]; field_simp
      refine ⟨_, h1.congr fun N => ?_, e.ge, fun _ => e.symm⟩
      rw [mul_div_cancel_left₀ _ hz, ← prod_pow]
      refine prod_congr rfl fun j _ => ?_
      rw [qf, max_eq_left]
      · congr 2; field_simp; ring
      · have h2 : x ^ 2 ≤ 4 * π ^ 2 * ((j : ℝ) + 1) ^ 2 := by
          have h3 : x ^ 2 ≤ (2 * π) ^ 2 := by gcongr
          have h4 : 1 ≤ ((j : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
          nlinarith [sq_nonneg π]
        rw [sub_nonneg, ← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 h2
  · refine ⟨0, ?_, by rw [zero_mul]; linarith [cos_le_one x], fun h' => absurd h' (not_le.2 h)⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine (prod_eq_zero (mem_range.2 hN) ?_).symm
    have h2 : (2 * π) ^ 2 < x ^ 2 := by have := pi_pos; gcongr
    rw [qf, max_eq_right]
    · simp
    · rw [sub_nonpos, ← div_eq_mul_inv, one_le_div (by positivity)]; norm_num; linarith

/-- The damping up to the first period. -/
theorem damp_ge (hp : 0 < p) (hp1 : p ≤ 1 / 2) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (pos : ∀ i, 0 ≤ v i) (hb : 0 < B4 v / p) {t : ℝ} (ht : 0 ≤ t) (hu : t * √(B4 v / p) ≤ 2 * π) :
    (1 - cos (t * √(B4 v / p))) / (B4 v / p) ≤ damp p v t := by
  set b := B4 v / p with hbd
  set u := t * √b with hud
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = t ^ 2 * b := by rw [hud, mul_pow, sq_sqrt hb.le]
  have hd := sqrt_pos.2 hp
  set x : Fin n → ℝ := fun i => t * v i / √p with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (mul_nonneg ht (pos i)) hd.le
  have x2 : ∀ i, p * x i ^ 2 = t ^ 2 * v i ^ 2 := fun i => by rw [hx]; simp only; rw [div_pow, sq_sqrt hp.le]; field_simp
  choose L hL using fun i => Qf_lim (x0 i)
  obtain ⟨M, hM, -, hM2⟩ := Qf_lim hu0
  have jensen : M ≤ ∑ i, v i ^ 2 * L i := by
    refine le_of_tendsto_of_tendsto' hM (tendsto_finsetSum univ fun i _ => (hL i).1.const_mul (v i ^ 2)) fun N => ?_
    have h1 := (Qf_all N).1.map_sum_le (t := univ) (w := fun i => v i ^ 2) (p := fun i => x i ^ 2) (fun i _ => sq_nonneg _) hv (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [hu2, hbd, B4, sum_div, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := x2 i
    field_simp; linarith [show v i ^ 2 * (p * x i ^ 2) = v i ^ 2 * (t ^ 2 * v i ^ 2) by rw [this]]
  have h2 : ∀ i, t ^ 2 / 2 * (v i ^ 2 * L i) ≤ 1 - |ph p (t * v i)| := fun i => by
    have h3 := neg_one_le_cos (x i)
    have h4 := cos_le_one (x i)
    have h5 : ph p (t * v i) = 1 - p * (1 - cos (x i)) := rfl
    have h6 : p * (1 - cos (x i)) ≤ 1 / 2 * 2 := mul_le_mul hp1 (by linarith) (by linarith) (by norm_num)
    rw [h5, abs_of_nonneg (by linarith)]
    have h7 := mul_le_mul_of_nonneg_left (hL i).2.1 (by positivity : 0 ≤ p / 2)
    have h8 : p / 2 * (L i * x i ^ 2) = L i / 2 * (p * x i ^ 2) := by ring
    rw [h8, x2] at h7; linarith
  refine le_trans ?_ (sum_le_sum fun i _ => h2 i)
  rw [← mul_sum, div_le_iff₀ hb]
  have h9 := hM2 hu
  rw [hu2] at h9
  have := mul_le_mul_of_nonneg_left jensen (by positivity : 0 ≤ t ^ 2 * b / 2)
  linarith

end
end Halfspace.Erasure.Wide

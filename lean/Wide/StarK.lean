import Common.CaseQ

/-! # The multiplier `k`, in the paper `ψ`, of the extremal majorant (Lemma 7.2): its size

`k(2 x) = x² (sin x + (π - x) cos x) / (π sin² x)` for `0 < x < π`. Bounds by Taylor polynomials on the two halves. -/
namespace Halfspace.Erasure.Wide
open Real OP
noncomputable section

/-! ## Taylor polynomials -/

theorem mono0 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [interior_Ici] at hx; rw [(hd x).deriv]; exact h x (le_of_lt hx)
  have := hm (Set.mem_Ici.2 le_rfl) hx hx
  rwa [h0] at this

theorem sin_lo3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · exact (sin_gt_sub_cube h).le

theorem sin_up5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := mono0 (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (fun x => by
    refine (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120) |>.sub (hasDerivAt_sin x)).congr_deriv ?_
    push_cast; ring) (by simp) (fun x _ => by linarith [cos_upper4 x]) hx
  linarith

theorem sin_lo7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := mono0 (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (fun x => by
    refine ((hasDerivAt_sin x).sub (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120) |>.sub ((hasDerivAt_pow 7 x).div_const 5040))).congr_deriv ?_
    push_cast; ring) (by simp) (fun x _ => by linarith [cos_lower6 x]) hx
  linarith

theorem cos_up8 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := mono0 (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - cos x) (f' := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (fun x => by
    refine ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24) |>.sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320) |>.sub (hasDerivAt_cos x)).congr_deriv ?_
    push_cast; ring) (by simp) (fun x h => by linarith [sin_lo7 h]) hx
  linarith

theorem hasDerivAt_sc (x : ℝ) : HasDerivAt (fun x => sin x - x * cos x) (x * sin x) x :=
  ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).congr_deriv (by simp only [id]; ring)

theorem sc_up {x : ℝ} (hx : 0 ≤ x) : sin x - x * cos x ≤ x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 := by
  have := mono0 (f := fun x => x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 - (sin x - x * cos x)) (f' := fun x => x * (x - x ^ 3 / 6 + x ^ 5 / 120 - sin x)) (fun x => by
    refine ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 5 x).div_const 30)).add ((hasDerivAt_pow 7 x).div_const 840) |>.sub (hasDerivAt_sc x)).congr_deriv ?_
    push_cast; ring) (by simp) (fun x h => mul_nonneg h (by linarith [sin_up5 h])) hx
  linarith

theorem sc_lo {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 3 - x ^ 5 / 30 ≤ sin x - x * cos x := by
  have := mono0 (f := fun x => sin x - x * cos x - (x ^ 3 / 3 - x ^ 5 / 30)) (f' := fun x => x * (sin x - (x - x ^ 3 / 6))) (fun x => by
    refine ((hasDerivAt_sc x).sub (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 5 x).div_const 30))).congr_deriv ?_
    push_cast; ring) (by simp) (fun x h => mul_nonneg h (by linarith [sin_lo3 h])) hx
  linarith

/-! ## Polynomials: Bernstein coefficients -/

theorem pK3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1571 / 1000) : 0 ≤ (1 / 12) * x ^ 0 + (-31831 / 300000) * x ^ 1 + (11 / 360) * x ^ 2 + (31831 / 3000000) * x ^ 3 + (-83 / 15120) * x ^ 4 + (-31831 / 84000000) * x ^ 5 + (227 / 604800) * x ^ 6 + (-53 / 3628800) * x ^ 8 + (1 / 3175200) * x ^ 10 + (-1 / 304819200) * x ^ 12 := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1571 / 1000 - x := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have e : ((1 / 12) * x ^ 0 + (-31831 / 300000) * x ^ 1 + (11 / 360) * x ^ 2 + (31831 / 3000000) * x ^ 3 + (-83 / 15120) * x ^ 4 + (-31831 / 84000000) * x ^ 5 + (227 / 604800) * x ^ 6 + (-53 / 3628800) * x ^ 8 + (1 / 3175200) * x ^ 10 + (-1 / 304819200) * x ^ 12) * (1571 / 1000) ^ 12 = 1 / 12 * x ^ 0 * w ^ 12 + 249993499 / 300000000 * x ^ 1 * w ^ 11 + 6735313189 / 1800000000 * x ^ 2 * w ^ 10 + 89646640384203623 / 9000000000000000 * x ^ 3 * w ^ 9 + 6606229576545281419 / 378000000000000000 * x ^ 4 * w ^ 8 + 16066682251831226170262371 / 756000000000000000000000 * x ^ 5 * w ^ 7 + 18472917012564734137437241 / 1008000000000000000000000 * x ^ 6 * w ^ 6 + 17029173325491854277915587 / 1512000000000000000000000 * x ^ 7 * w ^ 5 + 17706996795621430632842246298667 / 3628800000000000000000000000000 * x ^ 8 * w ^ 4 + 1312015528160926336199480298667 / 907200000000000000000000000000 * x ^ 9 * w ^ 3 + 875515526960744905855641459048346201 / 3175200000000000000000000000000000000 * x ^ 10 * w ^ 2 + 47103365590646988750542913713846201 / 1587600000000000000000000000000000000 * x ^ 11 * w ^ 1 + 384659198288594002530316480741152961487759 / 304819200000000000000000000000000000000000000 * x ^ 12 * w ^ 0 := by rw [hw]; ring
  have h2 : 0 ≤ 1 / 12 * x ^ 0 * w ^ 12 + 249993499 / 300000000 * x ^ 1 * w ^ 11 + 6735313189 / 1800000000 * x ^ 2 * w ^ 10 + 89646640384203623 / 9000000000000000 * x ^ 3 * w ^ 9 + 6606229576545281419 / 378000000000000000 * x ^ 4 * w ^ 8 + 16066682251831226170262371 / 756000000000000000000000 * x ^ 5 * w ^ 7 + 18472917012564734137437241 / 1008000000000000000000000 * x ^ 6 * w ^ 6 + 17029173325491854277915587 / 1512000000000000000000000 * x ^ 7 * w ^ 5 + 17706996795621430632842246298667 / 3628800000000000000000000000000 * x ^ 8 * w ^ 4 + 1312015528160926336199480298667 / 907200000000000000000000000000 * x ^ 9 * w ^ 3 + 875515526960744905855641459048346201 / 3175200000000000000000000000000000000 * x ^ 10 * w ^ 2 + 47103365590646988750542913713846201 / 1587600000000000000000000000000000000 * x ^ 11 * w ^ 1 + 384659198288594002530316480741152961487759 / 304819200000000000000000000000000000000000000 * x ^ 12 * w ^ 0 := by positivity
  rw [← e] at h2
  exact nonneg_of_mul_nonneg_left h2 (by norm_num)

theorem pK2a {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1571 / 1000) : 0 ≤ (1061 / 10000) * x ^ 1 + (-7 / 120) * x ^ 2 + (-1061 / 100000) * x ^ 3 + (19 / 2160) * x ^ 4 + (-23 / 43200) * x ^ 6 + (1 / 86400) * x ^ 8 := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1571 / 1000 - x := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have e : ((1061 / 10000) * x ^ 1 + (-7 / 120) * x ^ 2 + (-1061 / 100000) * x ^ 3 + (19 / 2160) * x ^ 4 + (-23 / 43200) * x ^ 6 + (1 / 86400) * x ^ 8) * (1571 / 1000) ^ 8 = 1666831 / 10000000 * x ^ 1 * w ^ 7 + 122737517 / 120000000 * x ^ 2 * w ^ 6 + 259539267751929 / 100000000000000 * x ^ 3 * w ^ 5 + 7608086988384271 / 2160000000000000 * x ^ 4 * w ^ 4 + 297806493956021 / 108000000000000 * x ^ 5 * w ^ 3 + 53693539231316801562817 / 43200000000000000000000 * x ^ 6 * w ^ 2 + 6384746860991721562817 / 21600000000000000000000 * x ^ 7 * w ^ 1 + 2383062587230055922088937761 / 86400000000000000000000000000 * x ^ 8 * w ^ 0 := by rw [hw]; ring
  have h2 : 0 ≤ 1666831 / 10000000 * x ^ 1 * w ^ 7 + 122737517 / 120000000 * x ^ 2 * w ^ 6 + 259539267751929 / 100000000000000 * x ^ 3 * w ^ 5 + 7608086988384271 / 2160000000000000 * x ^ 4 * w ^ 4 + 297806493956021 / 108000000000000 * x ^ 5 * w ^ 3 + 53693539231316801562817 / 43200000000000000000000 * x ^ 6 * w ^ 2 + 6384746860991721562817 / 21600000000000000000000 * x ^ 7 * w ^ 1 + 2383062587230055922088937761 / 86400000000000000000000000000 * x ^ 8 * w ^ 0 := by positivity
  rw [← e] at h2
  exact nonneg_of_mul_nonneg_left h2 (by norm_num)

theorem pK4 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1571 / 1000) : 0 ≤ (7 / 2500) * x ^ 0 + (1 / 6) * x ^ 1 + (-15083 / 60000) * x ^ 2 + (1 / 10) * x ^ 3 + (60611 / 3000000) * x ^ 4 + (-5 / 252) * x ^ 5 + (184507 / 252000000) * x ^ 6 + (1 / 630) * x ^ 7 + (-353 / 2016000) * x ^ 8 + (-41 / 604800) * x ^ 9 + (61 / 6048000) * x ^ 10 + (1 / 604800) * x ^ 11 + (-1 / 3456000) * x ^ 12 + (-1 / 50803200) * x ^ 13 + (1 / 254016000) * x ^ 14 := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1571 / 1000 - x := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have e : ((7 / 2500) * x ^ 0 + (1 / 6) * x ^ 1 + (-15083 / 60000) * x ^ 2 + (1 / 10) * x ^ 3 + (60611 / 3000000) * x ^ 4 + (-5 / 252) * x ^ 5 + (184507 / 252000000) * x ^ 6 + (1 / 630) * x ^ 7 + (-353 / 2016000) * x ^ 8 + (-41 / 604800) * x ^ 9 + (61 / 6048000) * x ^ 10 + (1 / 604800) * x ^ 11 + (-1 / 3456000) * x ^ 12 + (-1 / 50803200) * x ^ 13 + (1 / 254016000) * x ^ 14) * (1571 / 1000) ^ 14 = 7 / 2500 * x ^ 0 * w ^ 14 + 9031 / 30000 * x ^ 1 * w ^ 13 + 60764179199 / 20000000000 * x ^ 2 * w ^ 12 + 28769673521 / 2000000000 * x ^ 3 * w ^ 11 + 41127211449459207697 / 1000000000000000000 * x ^ 4 * w ^ 10 + 61967558464182872317 / 787500000000000000 * x ^ 5 * w ^ 9 + 26735509144283285538361274947 / 252000000000000000000000000 * x ^ 6 * w ^ 8 + 3261770715541247774595219497 / 31500000000000000000000000 * x ^ 7 * w ^ 7 + 149248745349282127522344153498367 / 2016000000000000000000000000000 * x ^ 8 * w ^ 6 + 3351432747924309985857295569619547 / 86400000000000000000000000000000 * x ^ 9 * w ^ 5 + 89152883605895046522868496724168818261 / 6048000000000000000000000000000000000 * x ^ 10 * w ^ 4 + 2399486676512058313951409501185439936171 / 604800000000000000000000000000000000000 * x ^ 11 * w ^ 3 + 17473225871407615375554399036552177734934313 / 24192000000000000000000000000000000000000000 * x ^ 12 * w ^ 2 + 4105508553402363088226388394751706793713383989 / 50803200000000000000000000000000000000000000000 * x ^ 13 * w ^ 1 + 361893203298364026314670065873731782176186411627 / 84672000000000000000000000000000000000000000000000 * x ^ 14 * w ^ 0 := by rw [hw]; ring
  have h2 : 0 ≤ 7 / 2500 * x ^ 0 * w ^ 14 + 9031 / 30000 * x ^ 1 * w ^ 13 + 60764179199 / 20000000000 * x ^ 2 * w ^ 12 + 28769673521 / 2000000000 * x ^ 3 * w ^ 11 + 41127211449459207697 / 1000000000000000000 * x ^ 4 * w ^ 10 + 61967558464182872317 / 787500000000000000 * x ^ 5 * w ^ 9 + 26735509144283285538361274947 / 252000000000000000000000000 * x ^ 6 * w ^ 8 + 3261770715541247774595219497 / 31500000000000000000000000 * x ^ 7 * w ^ 7 + 149248745349282127522344153498367 / 2016000000000000000000000000000 * x ^ 8 * w ^ 6 + 3351432747924309985857295569619547 / 86400000000000000000000000000000 * x ^ 9 * w ^ 5 + 89152883605895046522868496724168818261 / 6048000000000000000000000000000000000 * x ^ 10 * w ^ 4 + 2399486676512058313951409501185439936171 / 604800000000000000000000000000000000000 * x ^ 11 * w ^ 3 + 17473225871407615375554399036552177734934313 / 24192000000000000000000000000000000000000000 * x ^ 12 * w ^ 2 + 4105508553402363088226388394751706793713383989 / 50803200000000000000000000000000000000000000000 * x ^ 13 * w ^ 1 + 361893203298364026314670065873731782176186411627 / 84672000000000000000000000000000000000000000000000 * x ^ 14 * w ^ 0 := by positivity
  rw [← e] at h2
  exact nonneg_of_mul_nonneg_left h2 (by norm_num)

theorem pK2b {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1571 / 1000) : 0 ≤ (15476089 / 24000000) * x ^ 0 + (-51476089 / 72000000) * x ^ 2 + (63079 / 180000) * x ^ 3 + (21476089 / 540000000) * x ^ 4 + (-154307 / 2700000) * x ^ 5 + (16174637 / 2880000000) * x ^ 6 + (6283 / 2160000) * x ^ 7 + (-48174637 / 115200000000) * x ^ 8 + (-6283 / 86400000) * x ^ 9 + (1 / 86400) * x ^ 10 := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1571 / 1000 - x := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have e : ((15476089 / 24000000) * x ^ 0 + (-51476089 / 72000000) * x ^ 2 + (63079 / 180000) * x ^ 3 + (21476089 / 540000000) * x ^ 4 + (-154307 / 2700000) * x ^ 5 + (16174637 / 2880000000) * x ^ 6 + (6283 / 2160000) * x ^ 7 + (-48174637 / 115200000000) * x ^ 8 + (-6283 / 86400000) * x ^ 9 + (1 / 86400) * x ^ 10) * (1571 / 1000) ^ 10 = 15476089 / 24000000 * x ^ 0 * w ^ 10 + 15476089 / 2400000 * x ^ 1 * w ^ 9 + 1962226916828351 / 72000000000000 * x ^ 2 * w ^ 8 + 1292461540506721 / 20000000000000 * x ^ 3 * w ^ 7 + 51711955916622783769609 / 540000000000000000000 * x ^ 4 * w ^ 6 + 251441630359000426621013 / 2700000000000000000000 * x ^ 5 * w ^ 5 + 522200178048913439947907434031 / 8640000000000000000000000000 * x ^ 6 * w ^ 4 + 6994753375078480983597763273 / 270000000000000000000000000 * x ^ 7 * w ^ 3 + 2421643913577434331106968260398696729 / 345600000000000000000000000000000000 * x ^ 8 * w ^ 2 + 61696144547828074728332143920124061 / 57600000000000000000000000000000000 * x ^ 9 * w ^ 1 + 7933564010251603262695331836144147 / 115200000000000000000000000000000000 * x ^ 10 * w ^ 0 := by rw [hw]; ring
  have h2 : 0 ≤ 15476089 / 24000000 * x ^ 0 * w ^ 10 + 15476089 / 2400000 * x ^ 1 * w ^ 9 + 1962226916828351 / 72000000000000 * x ^ 2 * w ^ 8 + 1292461540506721 / 20000000000000 * x ^ 3 * w ^ 7 + 51711955916622783769609 / 540000000000000000000 * x ^ 4 * w ^ 6 + 251441630359000426621013 / 2700000000000000000000 * x ^ 5 * w ^ 5 + 522200178048913439947907434031 / 8640000000000000000000000000 * x ^ 6 * w ^ 4 + 6994753375078480983597763273 / 270000000000000000000000000 * x ^ 7 * w ^ 3 + 2421643913577434331106968260398696729 / 345600000000000000000000000000000000 * x ^ 8 * w ^ 2 + 61696144547828074728332143920124061 / 57600000000000000000000000000000000 * x ^ 9 * w ^ 1 + 7933564010251603262695331836144147 / 115200000000000000000000000000000000 * x ^ 10 * w ^ 0 := by positivity
  rw [← e] at h2
  exact nonneg_of_mul_nonneg_left h2 (by norm_num)

/-! ## The multiplier -/

/-- `k (2 x)`. -/
def kk (x : ℝ) : ℝ := x ^ 2 * (sin x + (π - x) * cos x) / (π * sin x ^ 2)

theorem kk_refl (v : ℝ) : kk (π - v) = (π - v) ^ 2 * (sin v - v * cos v) / (π * sin v ^ 2) := by
  rw [kk, sin_pi_sub, cos_pi_sub]; congr 2; ring

variable {x : ℝ}

theorem half_le (h : x ≤ π / 2) : x ≤ 1571 / 1000 := by linarith [pi_lt_d4]

theorem kk_up (h0 : 0 < x) (h1 : x ≤ π / 2) : kk x ≤ 1 - x ^ 2 / 12 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [kk, div_le_iff₀ (by positivity)]
  have p := pK3 h0.le (half_le h1)
  have hx := half_le h1
  have x2 : x ^ 2 ≤ 2.4681 := by nlinarith
  set s := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 with hsd
  have s0 : 0 ≤ s := by
    have e : s = x * (1 - x ^ 2 / 6 + (x ^ 2) ^ 2 / 120 * (1 - x ^ 2 / 42)) := by rw [hsd]; ring
    rw [e]; have : 0 ≤ (x ^ 2) ^ 2 / 120 * (1 - x ^ 2 / 42) := mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg h0.le (by linarith)
  have hs2 : s ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ s0 (sin_lo7 h0.le) 2
  have hg := sc_up h0.le
  have hc := cos_up8 h0.le
  have g0 : 0 ≤ x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 := by
    have : x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 = x ^ 3 * (1 / 3 - x ^ 2 / 30) + x ^ 7 / 840 := by ring
    rw [this]; have : 0 ≤ x ^ 3 * (1 / 3 - x ^ 2 / 30) := mul_nonneg (by positivity) (by linarith)
    positivity
  have hpi : 1 ≤ π * 0.31831 := by linarith [pi_gt_d6]
  have a1 : sin x - x * cos x ≤ π * (0.31831 * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840)) := hg.trans (by nlinarith)
  have a2 : sin x + (π - x) * cos x ≤ π * (0.31831 * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840) + (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)) := by
    have := mul_le_mul_of_nonneg_left hc pi_pos.le; linarith
  have a3 : x ^ 2 * (0.31831 * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840) + (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)) ≤ s ^ 2 * (1 - x ^ 2 / 12) := by
    have := mul_nonneg (by positivity : 0 ≤ x ^ 4) p
    rw [hsd]; linarith
  have a4 : s ^ 2 * (1 - x ^ 2 / 12) ≤ sin x ^ 2 * (1 - x ^ 2 / 12) := mul_le_mul_of_nonneg_right hs2 (by linarith)
  have a5 := mul_le_mul_of_nonneg_left a2 (sq_nonneg x)
  have a6 := mul_le_mul_of_nonneg_left (a3.trans a4) pi_pos.le
  linarith

theorem kk_lo (h0 : 0 < x) (h1 : x ≤ π / 2) : 1 - x ^ 2 / 6 ≤ kk x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [kk, le_div_iff₀ (by positivity)]
  have p := pK2a h0.le (half_le h1)
  have hx := half_le h1
  have x2 : x ^ 2 ≤ 2.4681 := by nlinarith
  have hs2 : sin x ^ 2 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2 := pow_le_pow_left₀ hs.le (sin_up5 h0.le) 2
  have hg := sc_lo h0.le
  have hc := cos_lower6 x
  have g0 : 0 ≤ x ^ 3 / 3 - x ^ 5 / 30 := by
    have : x ^ 3 / 3 - x ^ 5 / 30 = x ^ 3 * (1 / 3 - x ^ 2 / 30) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have hpi : π * 0.3183 ≤ 1 := by linarith [pi_lt_d4]
  have a1 : π * (0.3183 * (x ^ 3 / 3 - x ^ 5 / 30)) ≤ sin x - x * cos x := le_trans (by nlinarith) hg
  have a2 : π * (0.3183 * (x ^ 3 / 3 - x ^ 5 / 30) + (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) ≤ sin x + (π - x) * cos x := by
    have := mul_le_mul_of_nonneg_left hc pi_pos.le; linarith
  have a3 : (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2 * (1 - x ^ 2 / 6) ≤ x ^ 2 * (0.3183 * (x ^ 3 / 3 - x ^ 5 / 30) + (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) := by
    have := mul_nonneg (by positivity : 0 ≤ x ^ 4) p
    linarith
  have a4 : sin x ^ 2 * (1 - x ^ 2 / 6) ≤ _ := mul_le_mul_of_nonneg_right hs2 (by linarith : 0 ≤ 1 - x ^ 2 / 6)
  have a5 := mul_le_mul_of_nonneg_left a2 (sq_nonneg x)
  have a6 := mul_le_mul_of_nonneg_left (a4.trans a3) pi_pos.le
  linarith

/-- Near the end of the band, `v = π - x`. -/
theorem kk_up' (h0 : 0 < x) (h1 : x ≤ π / 2) : kk (π - x) ≤ 1.05 * x - x ^ 2 / 2 + x ^ 3 / 10 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [kk_refl, div_le_iff₀ (by positivity)]
  have p := pK4 h0.le (half_le h1)
  have hx := half_le h1
  have x2 : x ^ 2 ≤ 2.4681 := by nlinarith
  set s := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 with hsd
  have s0 : 0 ≤ s := by
    have e : s = x * (1 - x ^ 2 / 6 + (x ^ 2) ^ 2 / 120 * (1 - x ^ 2 / 42)) := by rw [hsd]; ring
    rw [e]; have : 0 ≤ (x ^ 2) ^ 2 / 120 * (1 - x ^ 2 / 42) := mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg h0.le (by linarith)
  have hs2 : s ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ s0 (sin_lo7 h0.le) 2
  have hg := sc_up h0.le
  have g0 : 0 ≤ x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 := by
    have : x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 = x ^ 3 * (1 / 3 - x ^ 2 / 30) + x ^ 7 / 840 := by ring
    rw [this]; have : 0 ≤ x ^ 3 * (1 / 3 - x ^ 2 / 30) := mul_nonneg (by positivity) (by linarith)
    positivity
  have hq : (π - x) ^ 2 ≤ π * (3.1416 - 2 * x + 0.31831 * x ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_right (by linarith [pi_gt_d6] : 1 ≤ π * 0.31831) (sq_nonneg x)
    have h3 := mul_le_mul_of_nonneg_left pi_lt_d4.le pi_pos.le
    linarith
  have hE : 0 ≤ 1.05 * x - x ^ 2 / 2 + x ^ 3 / 10 := by
    have : 1.05 * x - x ^ 2 / 2 + x ^ 3 / 10 = x * (1.05 - x / 2 + x ^ 2 / 10) := by ring
    rw [this]; exact mul_nonneg h0.le (by nlinarith)
  have a3 : (3.1416 - 2 * x + 0.31831 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840) ≤ s ^ 2 * (1.05 * x - x ^ 2 / 2 + x ^ 3 / 10) := by
    have := mul_nonneg (by positivity : 0 ≤ x ^ 3) p
    rw [hsd]; linarith
  calc _ ≤ π * (3.1416 - 2 * x + 0.31831 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840) := by
        refine mul_le_mul hq hg ?_ (mul_nonneg pi_pos.le (by nlinarith))
        have := sc_lo h0.le
        have e : x ^ 3 / 3 - x ^ 5 / 30 = x ^ 3 * (1 / 3 - x ^ 2 / 30) := by ring
        rw [e] at this; exact le_trans (mul_nonneg (by positivity) (by linarith)) this
    _ = π * ((3.1416 - 2 * x + 0.31831 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840)) := by ring
    _ ≤ π * (s ^ 2 * (1.05 * x - x ^ 2 / 2 + x ^ 3 / 10)) := by gcongr
    _ ≤ π * (sin x ^ 2 * (1.05 * x - x ^ 2 / 2 + x ^ 3 / 10)) := by gcongr
    _ = _ := by ring

theorem kk_lo' (h0 : 0 < x) (h1 : x ≤ π / 2) : 1 - (π - x) ^ 2 / 6 ≤ kk (π - x) := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [kk_refl, le_div_iff₀ (by positivity)]
  have p := pK2b h0.le (half_le h1)
  have hx := half_le h1
  have x2 : x ^ 2 ≤ 2.4681 := by nlinarith
  have hg := sc_lo h0.le
  have g0 : 0 ≤ x ^ 3 / 3 - x ^ 5 / 30 := by
    have : x ^ 3 / 3 - x ^ 5 / 30 = x ^ 3 * (1 / 3 - x ^ 2 / 30) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have hR : 0 ≤ (π - x) ^ 2 * (sin x - x * cos x) := mul_nonneg (sq_nonneg _) (g0.trans hg)
  rcases le_or_gt (1 - (π - x) ^ 2 / 6) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans hR
  have hs2 : sin x ^ 2 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2 := pow_le_pow_left₀ hs.le (sin_up5 h0.le) 2
  have hq : π * (3.1415 - 2 * x + 0.3183 * x ^ 2) ≤ (π - x) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (by linarith [pi_lt_d4] : π * 0.3183 ≤ 1) (sq_nonneg x)
    have h3 := mul_le_mul_of_nonneg_left pi_gt_d4.le pi_pos.le
    linarith
  have h4 : 1 - (π - x) ^ 2 / 6 ≤ 1 - (3.1415 - x) ^ 2 / 6 := by nlinarith [pi_gt_d4]
  have a3 : (1 - (3.1415 - x) ^ 2 / 6) * (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2 ≤ (3.1415 - 2 * x + 0.3183 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30) := by
    have := mul_nonneg (by positivity : 0 ≤ x ^ 2) p
    linarith
  calc (1 - (π - x) ^ 2 / 6) * (π * sin x ^ 2) ≤ (1 - (3.1415 - x) ^ 2 / 6) * (π * (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2) := by
        refine mul_le_mul h4 (by gcongr) (by positivity) (h.le.trans h4)
    _ = π * ((1 - (3.1415 - x) ^ 2 / 6) * (x - x ^ 3 / 6 + x ^ 5 / 120) ^ 2) := by ring
    _ ≤ π * ((3.1415 - 2 * x + 0.3183 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30)) := by gcongr
    _ = π * (3.1415 - 2 * x + 0.3183 * x ^ 2) * (x ^ 3 / 3 - x ^ 5 / 30) := by ring
    _ ≤ (π - x) ^ 2 * (sin x - x * cos x) := mul_le_mul hq hg g0 (sq_nonneg _)

theorem kk_nonneg (h0 : 0 < x) (h1 : x < π) : 0 ≤ kk x := by
  rcases le_total x (π / 2) with h | h
  · have hs := sin_nonneg_of_nonneg_of_le_pi h0.le h1.le
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
    have : 0 ≤ π - x := by linarith
    unfold kk; positivity
  · have e : x = π - (π - x) := by ring
    rw [e, kk_refl]
    set v := π - x
    have v0 : 0 ≤ v := by simp only [v]; linarith
    have v1 := half_le (x := v) (by simp only [v]; linarith)
    have := sc_lo v0
    have h2 : v ^ 3 / 3 - v ^ 5 / 30 = v ^ 3 * (1 / 3 - v ^ 2 / 30) := by ring
    have h3 : 0 ≤ v ^ 3 * (1 / 3 - v ^ 2 / 30) := mul_nonneg (by positivity) (by nlinarith)
    have h4 : 0 ≤ sin v - v * cos v := by linarith
    positivity

theorem kk_le_one (h0 : 0 < x) (h1 : x < π) : kk x ≤ 1 := by
  rcases le_total x (π / 2) with h | h
  · exact (kk_up h0 h).trans (by have := sq_nonneg x; linarith)
  · have h2 := kk_up' (x := π - x) (by linarith) (by linarith)
    rw [show π - (π - x) = x by ring] at h2
    have v0 : 0 ≤ π - x := by linarith
    have v1 := half_le (x := π - x) (by linarith)
    refine h2.trans ?_
    set v := π - x
    have : v ^ 3 ≤ 1.571 * v ^ 2 := by rw [show v ^ 3 = v * v ^ 2 by ring]; gcongr; linarith
    nlinarith [sq_nonneg (v - 1.5)]

theorem kk_quad (h0 : 0 < x) (h1 : x < π) : 1 - x ^ 2 / 6 ≤ kk x := by
  rcases le_total x (π / 2) with h | h
  · exact kk_lo h0 h
  · have h2 := kk_lo' (x := π - x) (by linarith) (by linarith)
    rwa [show π - (π - x) = x by ring] at h2

end
end Halfspace.Erasure.Wide

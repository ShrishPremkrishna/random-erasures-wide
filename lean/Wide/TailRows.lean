import Wide.Tail

/-! # (5.8) for all ranges -/
namespace Halfspace.Erasure.Wide
open Real Finset Noise OP
noncomputable section

theorem hcsO : rowO.cs ≤ k0 * (rowO.a4 - 3 * rowO.a6) := by have := k0_gt; norm_num [rowO]; linarith
theorem hcsB : rowB.cs ≤ k0 * (rowB.a4 - 3 * rowB.a6) := by have := k0_gt; norm_num [rowB]; linarith

theorem dO : √rowO.p0 ≤ 0.22361 := by rw [sqrt_le_left (by norm_num)]; norm_num [rowO]
theorem dB : √rowB.p0 ≤ 0.141422 := by rw [sqrt_le_left (by norm_num)]; norm_num [rowB]

section odd
variable (C : Char rowO) (S : Sparse rowO)
include C S

theorem tailO1 : Tail rowO O1 := by
  refine tail_of (q := 1.3417) (r := 0.3) (E := 0.045) (E' := 0.0015) C S hcsO (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [O1]) dO (by norm_num [rowO, O1])
    ?_ ?_ (by norm_num [O1]) (by norm_num [rowO, O1]) (exp_neg_le 64 (x := 3.21) (by norm_num) (by norm_num) (by norm_num [O1]) (by norm_num))
    (exp_neg_le 128 (x := 6.77) (by norm_num) (by norm_num) (by norm_num [rowO, O1]) (by norm_num)) (by norm_num [rowO, O1])
  · rw [sqrt_le_left (by norm_num)]; norm_num [O1]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowO, O1]

theorem tailO2 : Tail rowO O2 := by
  refine tail_of (q := 0.633) (r := 0.142) (E := 0.00001) (E' := 0.00001) C S hcsO (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [O2]) dO (by norm_num [rowO, O2])
    ?_ ?_ (by norm_num [O2]) (by norm_num [rowO, O2]) (exp_neg_le 64 (x := 14.4) (by norm_num) (by norm_num) (by norm_num [O2]) (by norm_num))
    (exp_neg_le 64 (x := 30) (by norm_num) (by norm_num) (by norm_num [rowO, O2]) (by norm_num)) (by norm_num [rowO, O2])
  · rw [sqrt_le_left (by norm_num)]; norm_num [O2]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowO, O2]

theorem tailO3 : Tail rowO O3 := by
  refine tail_of (q := 0.425) (r := 0.095) (E := 0.00001) (E' := 0.00001) C S hcsO (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [rowO]) (by norm_num [O3]) dO (by norm_num [rowO, O3])
    ?_ ?_ (by norm_num [O3]) (by norm_num [rowO, O3]) (exp_neg_le 64 (x := 32) (by norm_num) (by norm_num) (by norm_num [O3]) (by norm_num))
    (exp_neg_le 64 (x := 60) (by norm_num) (by norm_num) (by norm_num [rowO, O3]) (by norm_num)) (by norm_num [rowO, O3])
  · rw [sqrt_le_left (by norm_num)]; norm_num [O3]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowO, O3]
end odd

section mean_zero
variable (C : Char rowB) (S : Sparse rowB)
include C S

theorem tailB0 : Tail rowB B0 := by
  refine tail_of (q := 1.41422) (r := 0.2) (E := 0.058) (E' := 0.00001) C S hcsB (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [B0]) dB (by norm_num [rowB, B0])
    ?_ ?_ (by norm_num [B0]) (by norm_num [rowB, B0]) (exp_neg_le 128 (x := 2.89) (by norm_num) (by norm_num) (by norm_num [B0]) (by norm_num))
    (exp_neg_le 64 (x := 15.2) (by norm_num) (by norm_num) (by norm_num [rowB, B0]) (by norm_num)) (by norm_num [rowB, B0])
  · rw [sqrt_le_left (by norm_num)]; norm_num [B0]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowB, B0]

theorem tailB1 : Tail rowB B1 := by
  refine tail_of (q := 1.225) (r := 0.174) (E := 0.03) (E' := 0.00001) C S hcsB (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [B1]) dB (by norm_num [rowB, B1])
    ?_ ?_ (by norm_num [B1]) (by norm_num [rowB, B1]) (exp_neg_le 64 (x := 3.8) (by norm_num) (by norm_num) (by norm_num [B1]) (by norm_num))
    (exp_neg_le 64 (x := 20) (by norm_num) (by norm_num) (by norm_num [rowB, B1]) (by norm_num)) (by norm_num [rowB, B1])
  · rw [sqrt_le_left (by norm_num)]; norm_num [B1]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowB, B1]

theorem tailB2 : Tail rowB B2 := by
  refine tail_of (q := 1) (r := 0.142) (E := 0.0035) (E' := 0.00001) C S hcsB (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [B2]) dB (by norm_num [rowB, B2])
    ?_ ?_ (by norm_num [B2]) (by norm_num [rowB, B2]) (exp_neg_le 256 (x := 5.78) (by norm_num) (by norm_num) (by norm_num [B2]) (by norm_num))
    (exp_neg_le 64 (x := 30) (by norm_num) (by norm_num) (by norm_num [rowB, B2]) (by norm_num)) (by norm_num [rowB, B2])
  · rw [sqrt_le_left (by norm_num)]; norm_num [B2]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowB, B2]

theorem tailB3 : Tail rowB B3 := by
  refine tail_of (q := 0.71) (r := 0.101) (E := 0.0001) (E' := 0.00001) C S hcsB (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [B3]) dB (by norm_num [rowB, B3])
    ?_ ?_ (by norm_num [B3]) (by norm_num [rowB, B3]) (exp_neg_le 64 (x := 11.5) (by norm_num) (by norm_num) (by norm_num [B3]) (by norm_num))
    (exp_neg_le 64 (x := 60) (by norm_num) (by norm_num) (by norm_num [rowB, B3]) (by norm_num)) (by norm_num [rowB, B3])
  · rw [sqrt_le_left (by norm_num)]; norm_num [B3]
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowB, B3]

theorem tailB4 : Tail rowB B4' := by
  refine tail_of (q := 0.425) (r := 0.061) (E := 0.00001) (E' := 0.00001) C S hcsB (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [rowB]) (by norm_num [B4']) dB (by norm_num [rowB, B4'])
    ?_ ?_ (by norm_num [B4']) (by norm_num [rowB, B4']) (exp_neg_le 64 (x := 32) (by norm_num) (by norm_num) (by norm_num [B4']) (by norm_num))
    (exp_neg_le 64 (x := 160) (by norm_num) (by norm_num) (by norm_num [rowB, B4']) (by norm_num)) (by norm_num [rowB, B4'])
  · rw [sqrt_le_left (by norm_num)]; norm_num [B4']
  · rw [sqrt_le_left (by norm_num)]; norm_num [rowB, B4']
end mean_zero

end
end Halfspace.Erasure.Wide

import Mathlib
import XXZ.Step34MomentSlater
import XXZ.Step34Walls
import XXZ.Step34Physical
import XXZ.Step22Rate

/-! Step 36. The weighted count from a real-axis count that does not label the branches.

The old route (`Step33Real.RealData`, `Step34Weighted.Curve`) followed each eigenvalue branch
along a compactified half-axis and needed a global labelling, the lifts to the normalized
curve and the degree identity. Here the only real-axis input is `AxisData`: an orthonormal
eigenbasis of the hopping matrix in which every equal-energy block of the wall matrix is
diagonal, and for every non-exceptional level `s` the inequality

  2 #{w : s < walls w} ≤ 2 #{w : s ≤ free w} + weightedTotal n.

This is the count (♣) of `axis_route.md`, section 6. Everything below it is arithmetic that was
already in `Step33Real` and `Step33Bound`; the second moment is taken over one copy of the free
slopes instead of two. `dimR`, `lengthR` and `weightedTotal` are the original definitions. -/
noncomputable section
open Finset Filter Topology
namespace XXZ.Step36
open Step33 Step34 Step22

variable {n : ℕ}

/-- Real-axis input for the pencil `hopping n + z • W n`.

* `frame`, `energy`: an orthonormal eigenbasis of `hopping n` and its eigenvalues;
* `block`: inside every eigenspace the compressed wall matrix is diagonal, with entries `free`.
  These entries are the slopes at `z = 0` of the eigenvalue branches, in some order;
* `cross`: outside a finite set of levels, the branches whose slope at infinity exceeds `s`
  either have slope at least `s` at `z = 0` or are paid for by the weighted count. The factor 2
  is the two real half-axes. -/
structure AxisData (n : ℕ) where
  energy : Word n → ℝ
  free : Word n → ℝ
  frame : Matrix (Word n) (Word n) ℝ
  ortho : frame.transpose * frame = 1
  eigen : hopping n * frame = frame * Matrix.diagonal energy
  block : ∀ i j, energy i = energy j →
    (frame.transpose * W n * frame) i j = if i = j then free j else 0
  exceptional : Finset ℝ
  cross : ∀ s ∉ exceptional,
    2 * (∑ w : Word n, if s < (domainWallCount w : ℝ) then (1:ℝ) else 0) ≤
      2 * (∑ w : Word n, if s ≤ free w then (1:ℝ) else 0) + weightedTotal n

/-- The second moment of the free slopes, one copy. The frame of `AxisData` may differ from
the Slater frame inside degenerate eigenspaces; `single_change` absorbs the difference. -/
theorem moment (d : AxisData n) (hn : 1 ≤ n) (h : SlaterData (hopping n)) :
    (∑ w, (d.free w - n)^2) ≤ 24 * dimR n := by
  obtain ⟨p,hp⟩ := single_change _ (free_of_slater hn h)
  exact one_moment hn p d.free (hp d.free d.energy d.frame d.ortho d.eigen d.block)

theorem few_free (d : AxisData n) {B r s : ℝ}
    (hm : (∑ w, (d.free w - n)^2) ≤ B * dimR n) (hr : 0 < r) (hs : (n:ℝ)+r < s) :
    (∑ w : Word n, if s ≤ d.free w then (1:ℝ) else 0) ≤ B * dimR n / r^2 := by
  have hi (w : Word n) :
      (if s ≤ d.free w then (1:ℝ) else 0) ≤ (d.free w - n)^2 / r^2 := by
    have nn : 0 ≤ (d.free w - n)^2 / r^2 := by positivity
    split_ifs with hc
    · rw [le_div_iff₀ (by positivity : 0 < r^2), one_mul]
      exact pow_le_pow_left₀ hr.le (by linarith) _
    · exact nn
  have hsum := sum_le_sum (s := univ) (fun w _ => hi w)
  rw [← sum_div] at hsum
  exact hsum.trans (div_le_div_of_nonneg_right hm (sq_nonneg r))

/-- The finite-size estimate before optimizing the threshold. Same conclusion as
`Step33.weighted_lower`. -/
theorem weighted_lower (d : AxisData n) {B cap : ℝ}
    (hm : (∑ w, (d.free w - n)^2) ≤ B * dimR n)
    (hw : Walls n cap) {r : ℝ} {m : ℕ} (hr : 0 < r) (hlt : r < m) :
    dimR n ≤ weightedTotal n + 2 * m * cap + 2 * B * dimR n / r^2 := by
  obtain ⟨s,⟨lo,hi⟩,hs⟩ :=
    (Set.Ioo_infinite (show (n:ℝ) + r < (n:ℝ) + m by linarith)).exists_notMem_finset
      d.exceptional
  have hray : (∑ i : Ray n, if s < (domainWallCount i.2 : ℝ) then (1:ℝ) else 0) =
      2 * ∑ w : Word n, if s < (domainWallCount w : ℝ) then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  have h1 := many_walls hw m hi
  rw [hray] at h1
  have h2 := d.cross s hs
  have h3 := few_free d hm hr lo
  have e : 2 * B * dimR n / r^2 = 2 * (B * dimR n / r^2) := by ring
  linarith

private theorem balance (d : AxisData n) {B C r : ℝ} (hc : 0 ≤ C) (hr : 1 ≤ r)
    (hm : (∑ w, (d.free w - n)^2) ≤ B * dimR n) (hw : Walls n (C * dimR n / r^3)) :
    dimR n * (1 - (6*C + 2*B) / r^2) ≤ weightedTotal n := by
  let m := ⌈r⌉₊ + 1
  have rp : 0 < r := by linarith
  have ma : (m:ℝ) = (⌈r⌉₊:ℝ)+1 := by simp [m]
  have gt : r < m := by linarith [Nat.le_ceil r]
  have le : (m:ℝ) ≤ 3*r := by linarith [Nat.ceil_lt_add_one rp.le]
  have dc : 0 ≤ C * dimR n / r^3 := by unfold dimR; positivity
  have lim := weighted_lower d hm hw rp gt
  have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 2)) dc
  have eq : dimR n * (1 - (6*C + 2*B) / r^2) =
      dimR n - 2 * (3*r) * (C * dimR n / r^3) - 2 * B * dimR n / r^2 := by
    field_simp
    ring
  linarith

/-- The balance of `Step33.weighted_rate`, with the axis data in place of `Step33.Inputs`. -/
theorem rate_of_axis {B C : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ C) (d : AxisData n)
    (hm : (∑ w, (d.free w - n)^2) ≤ B * dimR n)
    (hw : Walls n (C * dimR n / Real.sqrt (lengthR n))) :
    dimR n * (1 - (6*C + 2*B) / lengthR n ^ (1/3:ℝ)) ≤ weightedTotal n := by
  have hl : 1 ≤ lengthR n := by
    unfold lengthR
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have nn : 0 ≤ lengthR n := by linarith
  let r := lengthR n ^ (1/6:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hl (by norm_num)
  have r2 : r^2 = lengthR n ^ (1/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast nn]
    norm_num
  have r3 : r^3 = Real.sqrt (lengthR n) := by
    unfold r
    rw [← Real.rpow_mul_natCast nn,Real.sqrt_eq_rpow]
    norm_num
  rw [← r2]
  exact balance d hc hr hm (by rwa [r3])

/-- The conclusion of `Step34.weighted_rate`, word for word. The hypothesis `Nonempty (Curve n)`
of the old route is replaced by `Nonempty (AxisData n)`. -/
theorem weighted_rate (n : ℕ) (hn : 1 ≤ n) (h : SlaterData (hopping n))
    (a : Nonempty (AxisData n)) :
    dimR n * (1 - 144 / lengthR n ^ (1/3:ℝ)) ≤ weightedTotal n := by
  obtain ⟨d⟩ := a
  simpa only [show (6:ℝ)*16+2*24=144 by norm_num] using
    rate_of_axis hn (by norm_num : (0:ℝ) ≤ 16) d (moment d hn h) (walls_all n hn)

theorem weighted_eventually
    (h : ∀ᶠ n in atTop, SlaterData (hopping n) ∧ Nonempty (AxisData n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, dimR n * (1-ε) ≤ weightedTotal n := by
  have ht : Tendsto (fun n => (144:ℝ) / lengthR n ^ (1/3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp length_tendsto)
  filter_upwards [h,eventually_ge_atTop 1,ht.eventually_le_const he] with n hi hn hε
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) (states_pos n).le).trans
    (weighted_rate n hn hi.1 hi.2)

end XXZ.Step36

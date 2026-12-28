import AnnalsGibbs.MedianPair
import AnnalsGibbs.BondOrder

/-! For one cut, the product of the two diagonal entries is invariant
under the swap in the decoupled state. Compare before and after the swap. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}


def diagProb (K : Physical n) (x : Bits n) := (state K x x).re

theorem diag_nonneg {K : Physical n} (h : IsSelfAdjoint K) (x : Bits n) :
    0 ≤ diagProb K x :=
  (Complex.nonneg_iff.mp ((state_pos h).posSemidef.diag_nonneg (i:=x))).1

theorem diag_sum {K : Physical n} (h : IsSelfAdjoint K) : ∑ x, diagProb K x = 1 := by
  simpa only [diagProb,Matrix.trace,diag_apply,Complex.re_sum] using state_trace h

theorem diagonal_bound {X Y : Physical n} {a : ℝ} (h : X ≤ (a:ℂ) • Y) (x : Bits n) :
    (X x x).re ≤ a * (Y x x).re := by
  have hd := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i:=x))).1
  simpa [sub_nonneg] using hd

theorem splice_first (x y : Bits (n+l)) :
    first false n l (splice n x y) = first false n l y := by
  funext i
  change splice n x y (i.castAdd l) = y (i.castAdd l)
  simp [splice]

theorem splice_last (x y : Bits (n+l)) :
    last false n l (splice n x y) = last false n l x := by
  funext i
  change splice n x y (i.natAdd n) = x (i.natAdd n)
  simp [splice]

def cutPrice (C : ℝ) := ((Real.exp (uniformCost C/2))^2)^2

theorem splice_compare (b z Δ : ℝ) {C : ℝ} (hc : 16*size b z Δ ≤ C)
    (k : ℕ) (hk : k ≤ n) (x y : Bits n) :
    let p := diagProb (freeExponent b z Δ n)
    p x * p y ≤ cutPrice C ^ 4 * (p (splice k x y) * p (splice k y x)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  let K := freeExponent b z Δ
  let Y := join false (state (K k)) (state (K d))
  let p := diagProb (K (k+d))
  let q := fun v => (Y v v).re
  have h₀ := free_self b z Δ (k+d)
  have h₁ := split_self b z Δ false k d
  have h := relative_bound (half_sq h₀) (half_sq h₁) (partition_pos h₀) (partition_pos h₁)
    (relative_single (free_cut b z Δ false k d hc))
  rw [exp_split,join_normalized _ _ _ (free_self b z Δ k).exp_nonneg] at h
  have hq (v) : q v = diagProb (K k) (first false k d v) * diagProb (K d) (last false k d v) := by
    have hi := (Complex.nonneg_iff.mp ((state_pos (free_self b z Δ k)).posSemidef.diag_nonneg
      (i:=first false k d v))).2
    simp [q,Y,join,diagProb,Complex.mul_re,K,hi.symm]
  have eq : q x * q y = q (splice k x y) * q (splice k y x) := by
    simp only [hq,splice_first,splice_last]
    ring
  have hl (v) : p v ≤ cutPrice C * q v := diagonal_bound h.1 v
  have hr (v) : q v ≤ cutPrice C * p v := diagonal_bound h.2 v
  have hp (v) : 0 ≤ p v := diag_nonneg h₀ v
  have hn (v) : 0 ≤ q v := by
    rw [hq]
    exact mul_nonneg (diag_nonneg (free_self _ _ _ _) _) (diag_nonneg (free_self _ _ _ _) _)
  have hs : 0 ≤ cutPrice C := sq_nonneg _
  calc
    p x * p y ≤ (cutPrice C * q x) * (cutPrice C * q y) :=
      mul_le_mul (hl _) (hl _) (hp _) ((hp _).trans (hl _))
    _ = cutPrice C ^ 2 * (q x * q y) := by ring
    _ ≤ cutPrice C ^ 2 * ((cutPrice C * p (splice k x y)) * (cutPrice C * p (splice k y x))) := by
      rw [eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hr _) (hr _) (hn _) (mul_nonneg hs (hp _))) (sq_nonneg _)
    _ = cutPrice C ^ 4 * (p (splice k x y) * p (splice k y x)) := by ring

#print axioms splice_compare

end XXZ.AnnalsGibbs.Gibbs.Bond
end

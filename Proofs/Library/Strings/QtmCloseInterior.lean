import StringsIX.QtmClosePeriod

/-! Restrict the ordered column to interior heights. Scale the input
and output coordinates before canceling the diagonal weight at a
trace index. This also treats s=2, where neither interior transition
is available. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {ι : Type} [DecidableEq ι]

structure Linked (d : ℂ) (e f : Aux ι) : Prop where
  low : ∀ x, e 0 x = 0
  high : ∀ x, e c.s x = 0
  inside : ∀ k, k ≤ c.s-2 → ∀ x, e (k+1) x*d = Spin.p (c.eta 0) (k+1)*f k x

omit [DecidableEq ι] in
theorem link_slot (w : SpinAmplitudes ι) (k : ℕ) (hk : k ≤ c.s-2) :
    Linked c (Spin.p (c.eta 0) (k+1)) (slot (k+1) w) (slot k w) where
  low := by intro x; simp [slot]
  high := by
    have hs := c.two_le
    intro x
    simp [slot,show c.s ≠ k+1 by omega]
  inside := by
    intro j _ x
    by_cases hj : j = k
    · simp [slot,hj,mul_comm]
    simp [slot,hj]

namespace Linked
variable {c} {d : ℂ} {e f : Aux ι} (h : Linked c d e f)
include h

omit [DecidableEq ι] in
theorem down (k : ℕ) (hk : k ≤ c.s-2) (x : ι → Bool) :
    (sinh ((k+1:ℕ)*c.eta 0)*e k x)*d =
      Spin.p (c.eta 0) (k+1) *
        (if 0 < k then sinh (k*c.eta 0)*f (k-1) x else 0) := by
  rw [mul_assoc]
  cases k with
  | zero => simp [h.low]
  | succ k =>
    rw [h.inside k (by omega)]
    simp [Spin.p]

omit [DecidableEq ι] in
theorem up (k : ℕ) (hk : k ≤ c.s-2) (x : ι → Bool) :
    (if k+1 < c.s then sinh ((c.s-(k+1):ℕ)*c.eta 0)*e (k+1+1) x else 0)*d =
      Spin.p (c.eta 0) (k+1) *
        (if k < c.s-2 then sinh ((c.s-2-k:ℕ)*c.eta 0)*f (k+1) x else 0) := by
  have hs := c.two_le
  rw [ite_eq_left (show k+1 < c.s by omega)]
  by_cases h' : k < c.s-2
  · rw [ite_eq_left h',mul_assoc,h.inside (k+1) (by omega)]
    change Spin.p (c.eta 0) (c.s-(k+1)) * (Spin.p (c.eta 0) (k+1+1)*f (k+1) x) =
      Spin.p (c.eta 0) (k+1) * (Spin.p (c.eta 0) (c.s-2-k)*f (k+1) x)
    rw [show c.s-2-k = c.s-(k+1+1) by omega,c.p_mirror (k+1) (by omega),
      c.p_mirror (k+1+1) (by omega)]
    ring
  rw [ite_eq_right h',show k+1+1 = c.s by omega,h.high,mul_zero,zero_mul,mul_zero]

theorem single (v : ℂ) (i : ι) :
    Linked c d (localAction sinh c.s (c.eta 0) v i e)
      (localAction sinh (c.s-2) (c.eta 0) (v+c.eta 0) i f) where
  low := by
    intro x
    change localAction _ _ _ _ _ _ (height c false) x = _
    rw [end_step,show height c false = 0 from rfl,h.low,mul_zero]
  high := by
    intro x
    change localAction _ _ _ _ _ _ (height c true) x = _
    rw [end_step,show height c true = c.s from rfl,h.high,mul_zero]
  inside := by
    intro k hk x
    have hs := c.two_le
    have hdiag (j : ℕ) : v+((j+1:ℕ):ℂ)*c.eta 0 = v+c.eta 0+j*c.eta 0 := by
      push_cast
      ring
    cases hx : x i
    · simp only [localAction,hx,Bool.false_eq_true,ite_false,
        ite_eq_left (Nat.succ_pos k),Nat.add_sub_cancel]
      rw [add_mul,h.down k hk,mul_assoc,h.inside k hk,
        show c.s-(k+1) = c.s-2-k+1 by omega,hdiag]
      ring
    simp only [localAction,hx,ite_true]
    rw [add_mul,h.up k hk,mul_assoc,h.inside k hk,hdiag]
    ring

theorem product (v : ι → ℂ) (a : List ι) :
    Linked c d (ordered sinh c.s (c.eta 0) v a e)
      (ordered sinh (c.s-2) (c.eta 0) (fun i => v i+c.eta 0) a f) := by
  induction a with
  | nil => exact h
  | cons i a ih => exact ih.single (v i) i

end Linked

theorem diagonal (hp : c.p.Coprime c.s) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (k : ℕ) (hk : k ≤ c.s-2) (x : ι → Bool) :
    ordered sinh c.s (c.eta 0) v a (slot (k+1) w) (k+1) x =
    ordered sinh (c.s-2) (c.eta 0) (fun i => v i + c.eta 0) a (slot k w) k x := by
  have hn : Spin.p (c.eta 0) (k+1) ≠ 0 := c.midWeight_ne hp ⟨k,by omega⟩
  apply mul_right_cancel₀ hn
  rw [((link_slot c w k hk).product v a).inside k hk,mul_comm]

#print axioms XXZ.StringsIX.QtmClose.link_slot
#print axioms XXZ.StringsIX.QtmClose.Linked.single
#print axioms XXZ.StringsIX.QtmClose.Linked.product
#print axioms XXZ.StringsIX.QtmClose.diagonal
end XXZ.StringsIX.QtmClose
end

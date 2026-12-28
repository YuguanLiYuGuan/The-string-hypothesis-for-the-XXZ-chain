import AFOElimDirect
import AFOElimLimit
import AFOElimBounds

/-! Right-to-left induction on runs. Only the next run is used when
bounding the effective end operator, via the exact elimination identity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
  [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E]
  {α : ℝ} {Λ : ℕ∞} {J r t j ℓ : ℕ} (R : Rows E J)


structure EndEstimate (α : ℝ) (t : ℕ) : Prop where
  pos : Pos (R.P (J-t) t)
  bound : ‖R.P (J-t) t‖ ≤ if (row α t).sw then 1/2 else 0
  upper : ∀ g : E, 0 ≤ g → R.q t (R.s t g + R.P (J-t) t (R.V t g)) ≤ R.V t g

/-- At a switch use D - sW. The sign and the upper bound follow
from the comparison already proved in the run immediately to the right. -/
theorem end_switch (ht : 1 ≤ t) (hj : t < J) (hs : R.sw t) (ha : (row α t).sw)
    (hw : Pos (R.W (J-(t+1)) (t+1))) (hv : Pos (R.V (t+1) - R.W (J-(t+1)) (t+1))) :
    EndEstimate R α t := by
  have heq : R.P (J-t) t = R.D t - R.s (t+1) * R.W (J-(t+1)) (t+1) := by
    rw [show J-t = J-(t+1)+1 by omega, R.P_succ, ite_eq_left hs]
  have hp : Pos (R.P (J-t) t) := by
    rw [heq, Rows.D, ← mul_sub]; exact (R.s_pos _).mul hv
  have hd : Pos (R.D t - R.P (J-t) t) := by
    rw [heq, sub_sub_cancel]; exact (R.s_pos _).mul hw
  exact ⟨hp, by rw [ite_eq_left ha]; exact (hp.opNorm_le hd).trans (R.D_norm _),
    super_of_D R ht hj hp hd⟩

variable (hL : IsLen α Λ) (hJ : (J:ℕ∞) ≤ Λ)
    (hs : ∀ j, R.sw j ↔ (row α j).sw)
    (hq : ∀ j, 1 ≤ j → j ≤ J → ‖R.q j‖ ≤ mr α j)
include hL hJ hs hq

theorem limit_on_run (hr : 1 ≤ r) (ht : r ≤ t) (hj : t ≤ J)
    (hseg : ∀ j, r ≤ j → j < t → ¬ (row α j).sw)
    (hp : EndEstimate R α t) {f : E} (hf : 0 ≤ f) :
    ∃ H : ℕ → E, H r = R.W (J-r) r f ∧
      ∀ j, r ≤ j → j ≤ t → Tendsto (fun n => iterateRun R r t f n j) atTop (𝓝 (H j)) ∧
        0 ≤ H j ∧ H j ≤ upperRun R r f j := by
  obtain ⟨H,h0,hH⟩ := fixed_from_end R hr ht hj (fun j a b h => hseg j a b ((hs j).mp h))
    (hp.bound.trans (by split <;> norm_num)) f
  refine ⟨H,h0,fun j a b => ?_⟩
  let i : Fin (t-r+1) := ⟨j-r,by omega⟩
  have hi : r+(i:ℕ) = j := Nat.add_sub_of_le a
  have ht' : (t:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast hj : (t:ℕ∞) ≤ J) hJ
  have ht'' : r+(t-r+1)-1 = t := by omega
  have Hlim := iterate_limit R hL hr ht'' ht' hseg (fun k a b => hq k (hr.trans a) (b.trans hj)) hp.bound f hH i
  rw [hi] at Hlim
  have Hb := fun n => iterate_bounds R hr ht hj hp.pos hp.upper hf n j a b
  exact ⟨Hlim, ge_of_tendsto Hlim (Eventually.of_forall fun n => (Hb n).1),
    le_of_tendsto Hlim (Eventually.of_forall fun n => (Hb n).2)⟩

/-- Starting at any row, find the next switch and bound the response
by simultaneous positive iteration. No upper bound on W is a premise. -/
theorem compare_runs (hbase : EndEstimate R α J) :
    ∀ k r, 1 ≤ r → r+k = J → Pos (R.W k r) ∧ Pos (R.V r - R.W k r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hr hk
    have hex : ∃ t, r ≤ t ∧ t ≤ J ∧ ((row α t).sw ∨ t = J) := ⟨J, by omega, le_rfl, Or.inr rfl⟩
    let t := Nat.find hex
    obtain ⟨ht,hj,he⟩ := Nat.find_spec hex
    change r ≤ t at ht
    change t ≤ J at hj
    change (row α t).sw ∨ t = J at he
    have hseg : ∀ j, r ≤ j → j < t → ¬ (row α j).sw := fun j a b h =>
      Nat.find_min hex b ⟨a,b.le.trans hj,Or.inl h⟩
    have hp : EndEstimate R α t := by
      rcases hj.eq_or_lt with h|h
      · rw [h]; exact hbase
      · obtain ⟨hw,hv⟩ := ih (J-(t+1)) (by omega) (t+1) (by omega) (by omega)
        have hsw := he.resolve_right h.ne
        exact end_switch R (by omega) h ((hs t).mpr hsw) hsw hw hv
    have hbound : ∀ f : E, 0 ≤ f → 0 ≤ R.W k r f ∧ R.W k r f ≤ R.V r f := by
      intro f hf
      obtain ⟨H,h0,Hlim⟩ := limit_on_run R hL hJ hs hq hr ht hj hseg hp hf
      have hem := (Hlim r le_rfl ht).2
      rw [h0, show J-r = k by omega, upper_step R hr le_rfl, upper_start R hr] at hem
      exact hem
    exact ⟨fun f hf => (hbound f hf).1, fun f hf => sub_nonneg.mpr (hbound f hf).2⟩

#print axioms end_switch
#print axioms limit_on_run
#print axioms compare_runs
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end

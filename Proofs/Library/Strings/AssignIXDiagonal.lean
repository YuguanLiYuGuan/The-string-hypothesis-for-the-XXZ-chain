import StringsIX.GridIXDiagonal
import StringsIX.AssignIXDemand

/-! One deterministic mesh schedule for a changing family of layouts,
including the loss of zero and infinite roots. Both the refinement
index and the integer-rounding error depend only on chain length. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open MeasureTheory Filter Set
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 770000

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {w : Prob.Weights ι}
  {T C : ℕ → Type} [∀ n, Fintype (T n)]
  (A : ∀ n, Layout (T n) (C n)) (δ : ℕ → ℝ)


def requested (n L : ℕ) : ℕ :=
  Fintype.card ((A n).Member ((A n).request (δ n) L))

def rounding (n L : ℕ) : ℝ :=
  (∑ i, ((A n).len i:ℝ)) / L

theorem schedule {P : ℕ → Sigma ι → Prop}
    (hp : ∀ n, ∀ᶠ y in Prob.large w, P n y) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun L => rounding A (q L) L) atTop (𝓝 0) ∧
      ∀ᶠ y in Prob.large w, P (q y.1) y := by
  let ε := fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)
  have hr (k : ℕ) : ∀ᶠ L in atTop, rounding A k L ≤ ε k := by
    have he : 0 < ε k := by unfold ε; positivity
    have h : Tendsto (rounding A k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (h.eventually (gt_mem_nhds he)).mono fun _ h => h.le
  let F := fun k => { y : Sigma ι | P k y ∧ rounding A k y.1 ≤ ε k }
  obtain ⟨q,hq,h⟩ := GridIX.threshold (w:=w) (G:=F)
    fun k => (hp k).and ((Prob.length w).eventually (hr k))
  refine ⟨q,hq,?_,h.mono (fun _ h => h.1)⟩
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he.comp hq)
    (Eventually.of_forall fun _ => by unfold rounding; positivity) ?_
  have hx := (Prob.eventually_iff w _).mp h
  filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one),w.total] with L hL hw
  by_contra hh
  change ¬ rounding A (q L) L ≤ ε (q L) at hh
  have hfail : Prob.fail w {y | y ∈ F (q y.1)} L = 1 := by
    simp [Prob.fail,F,hh,hw]
  exact (ne_of_lt hL) hfail

#print axioms schedule
end XXZ.StringsIX.Assign
end

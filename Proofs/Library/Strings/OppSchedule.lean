import StringsIX.OppStrictThermal
import StringsIX.PathTable

/-! A single choice of Q and a spin frame at all lengths and in all
sectors, including resonances. Changing the sector along an auxiliary
path keeps the same table. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion Selection
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}


structure Frames (per : Bool) (t a g : ℝ) where
  V : ∀ L (k : Fin (L+1)), Frame L k
  F : ∀ L (k : Fin (L+1)), Selection.Values L k
  Q : ∀ L (k : Fin (L+1)), Coeff L k
  fixed : ∀ L (k : Fin (L+1)), Fixed per L k t a g (V L k) (F L k) (Q L k)

namespace Frames
variable (G : Frames per t a g)

theorem select (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (per : Bool) (a g : ℝ) (p s : ℕ) (hs : 0 < s) :
    ∃ G : Frames per t a g, ∀ L (k : Fin (L+1)),
      Prescribed per L k p s t a g (G.V L k) (G.F L k) (G.Q L k) := by
  choose V F Q h using fun L k => prescribe (hr L k) hn hs per p a g
  exact ⟨⟨V,F,Q,fun L k => (h L k).fixed hn⟩,h⟩

def table : Table where
  basis L k := spinBasis (G.V L k)
  eigen L i := G.F L i.1 i.2
  coeff L i := G.Q L i.1 i.2

theorem opens (G : Frames false t a g) : G.table.Open (Ends.mk t a g) :=
  fun L x => ⟨(G.fixed L x.1).open_line x.2,(G.fixed L x.1).analytic x.2,
    ((G.fixed L x.1) x.2).2⟩

theorem twisted (G : Frames true t a g) : G.table.Periodic t a :=
  fun L x => ⟨(G.fixed L x.1).periodic_line x.2,(G.fixed L x.1).analytic x.2,
    ((G.fixed L x.1) x.2).2⟩

def energy := G.table.energy (Real.cos t) (if per then 0 else a)
  (if per then 0 else g) (if per then a else 0) per

variable (d : Schedule T) (r : T)

def activeWeights := d.weights G.energy r

def chosen : Weights (fun L => Sector L (d.m r L)) := by
  let : ∀ L, Nonempty (Sector L (d.m r L)) :=
    fun L => sector_index_nonempty (d.le (fun _ => r) L)
  exact law (m:=fun L => d.m r L) per t a g (fun L => G.V L (d.m r L)) (d.coupling r)

theorem push_eq (L : ℕ) (u : Index L → ℝ) :
    ∑ i, (G.activeWeights d r).p L i * u i =
      ∑ j, (G.chosen d r).p L j * u (d.label r L j) := by
  rw [activeWeights,d.push]
  cases per <;> rfl

def inject (x : Sigma (fun L => Sector L (d.m r L))) : Sigma Index :=
  ⟨x.1,d.label r x.1 x.2⟩

theorem large_eq :
    large (G.activeWeights d r) = Filter.map (inject d r) (large (G.chosen d r)) := by
  ext S
  change Tendsto (Prob.fail (G.activeWeights d r) S) atTop (𝓝 0) ↔
    Tendsto (Prob.fail (G.chosen d r) (inject d r ⁻¹' S)) atTop (𝓝 0)
  suffices Prob.fail (G.activeWeights d r) S = Prob.fail (G.chosen d r) (inject d r ⁻¹' S)
    by rw [this]
  funext L
  simpa only [Prob.fail,Set.mem_preimage,inject,mul_ite,mul_zero,mul_one] using
    G.push_eq d r L (fun i => if (⟨L,i⟩ : Sigma Index) ∈ S then 0 else 1)

#print axioms select
#print axioms opens
#print axioms twisted
#print axioms large_eq
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end

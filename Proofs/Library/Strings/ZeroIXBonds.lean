import StringsIX.ZeroIXSite

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

def part (Δ : ℝ) (U : Finset (Fin R)) := ∑ i ∈ U, unitTerm Δ i

theorem part_support (Δ : ℝ) (U : Finset (Fin R)) (hU : U.biUnion sites ⊆ S) :
    supported S (part Δ U) := by
  intro k hk a b
  refine Commute.sum_left _ _ _ fun i hi => unitTerm_away Δ i k ?_ a b
  intro h
  exact hk (hU (mem_biUnion.mpr ⟨i,hi,h⟩))

theorem time_support (Δ : ℝ) (U : Finset (Fin R)) (x : ℂ) (hU : U.biUnion sites ⊆ S) :
    supported S (NormedSpace.exp (x • part Δ U)) :=
  fun i hi a b => ((part_support Δ U hU i hi a b).smul_left x).exp_left

variable {U V : Finset (Fin R)}
theorem distant (h : Disjoint U V) (h' : Disjoint (U.biUnion (touching sites)) V) :
    V.biUnion sites ⊆ (U.biUnion sites)ᶜ := by
  intro k hk
  obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hk
  apply mem_compl.mpr
  intro hk'
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hk'
  refine disjoint_left.mp h' (mem_biUnion.mpr ⟨i,hi,?_⟩) hj
  exact mem_filter.mpr ⟨mem_univ _,fun he => disjoint_left.mp h hi (he ▸ hj),
    fun hd => disjoint_left.mp hd ht hs⟩

theorem commute (Δ : ℝ) (h : Disjoint U V) (h' : Disjoint (U.biUnion (touching sites)) V) :
    Commute (part Δ U) (part Δ V) := by
  have hs := part_support Δ V (distant h h')
  refine Commute.symm (Commute.sum_right _ _ _ fun i hi => ?_)
  have ha := hs i (by simp only [mem_compl,not_not];exact mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩)
  have hb := hs (finRotate R i) (by
    simp only [mem_compl,not_not]
    exact mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩)
  exact (((Commute.one_right _).smul_right Δ).add_right (ha.pair_comm hb 1 Δ 0)).smul_right _

#print axioms commute
end XXZ.StringsIX.FiniteDifference
end

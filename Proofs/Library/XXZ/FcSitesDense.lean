import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Principal open sets of complex site coefficients are dense in the
ordinary topology. The same argument works on a neighbourhood of zero. -/

open Filter Metric
open scoped Topology
namespace XXZ.Step37

variable {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℂ}

/-- A polynomial vanishing on a ball would vanish on a product of
infinite sets, so it would be the zero polynomial. -/
theorem fc_dense_nonzero (hp : p ≠ 0) :
    Dense {y : ι → ℂ | MvPolynomial.eval y p ≠ 0} := by
  intro x
  apply mem_closure_iff_frequently.mpr
  intro h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  rw [ball_pi x hr] at hs
  apply hp
  apply MvPolynomial.funext_set (fun i => ball (x i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds (x i) hr))
  intro y hy
  exact (not_not.mp (hs hy)).trans (map_zero _).symm

/-- The closure after restriction to a neighbourhood of zero still
contains a neighbourhood, as required in the homogeneous specialization. -/
theorem fc_closure_nonzero_mem_nhds (hp : p ≠ 0) {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 0) :
    closure (U ∩ {y : ι → ℂ | MvPolynomial.eval y p ≠ 0}) ∈ 𝓝 0 := by
  obtain ⟨V,hV,ho,h0⟩ := _root_.mem_nhds_iff.mp hU
  exact Filter.mem_of_superset (ho.mem_nhds h0)
    (((fc_dense_nonzero hp).open_subset_closure_inter ho).trans
      (closure_mono (Set.inter_subset_inter hV Set.Subset.rfl)))

end XXZ.Step37

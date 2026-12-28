import StringsIX.ThermoSector
import StringsIX.ThermoPress
import StringsIX.ThermoConvex
import Mathlib.Analysis.Convex.Continuous

/-! The pressure is convex in the field by its actual spin probabilities. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Finset Product Step61.Site.Fusion.Spin.Pass Bethe Filter
open scoped Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable (b Δ : ℝ)

theorem field_convex (L : ℕ) : ConvexOn ℝ Set.univ (fun z => freeLog b z Δ L) := by
  refine StringsIX.Thermo.convex_log
    (w:=fun x : Bits L => (NormedSpace.exp (freeExponent b 0 Δ L) x x).re)
    (v:=fun x => (numberDown x:ℝ)-L/2) ?_ (fun z => tilt_expectation b Δ z L)
  intro i
  obtain ⟨A,_,h⟩ := free_diagonal b Δ
  exact (Real.exp_pos _).le.trans (h L i 0).1

theorem pressure_convex : ConvexOn ℝ Set.univ (pressure b Δ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a d ha hd had
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (free_pressure b Δ (a*x+d*y))
    (((free_pressure b Δ x).const_mul a).add ((free_pressure b Δ y).const_mul d)) ?_
  intro n
  have h := (field_convex b Δ n).2 (Set.mem_univ x) (Set.mem_univ y) ha hd had
  simp only [smul_eq_mul] at h
  simpa only [Pi.add_apply,add_div,mul_div_assoc] using
    div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)

theorem pressure_continuous : Continuous (pressure b Δ) :=
  continuousOn_univ.mp ((pressure_convex b Δ).continuousOn isOpen_univ)

theorem local_minimum {Z : ℝ} (hz : 0 ≤ Z) (ρ : ℝ) :
    ∃ z ∈ Set.Icc (-Z) Z, ∀ u ∈ Set.Icc (-Z) Z,
      pressure b Δ z - z * ρ ≤ pressure b Δ u - u * ρ := by
  have h : Continuous (fun z => pressure b Δ z - z * ρ) :=
    (pressure_continuous _ _).sub (continuous_id.mul continuous_const)
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -Z ≤ Z by linarith)) h.continuousOn
  exact ⟨w,hw,fun _ hu => hm hu⟩

#print axioms pressure_convex
#print axioms pressure_continuous
#print axioms local_minimum
end XXZ.AnnalsGibbs.Gibbs.Bond
end

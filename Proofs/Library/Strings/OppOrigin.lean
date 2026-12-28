import StringsIX.OppIXVarLimitSite
import StringsIX.PathTrace
import StringsIX.OppBulk

/-! Identification of the opposite shift limit at infinite temperature
and half filling with the one-site insertion used at the beginning of
the path in Lemma 5.1. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond


open Complex Segment.Plane

theorem bulk_origin (M : ℕ) (η v : ℂ) (hg : Spin.scalar M η v ≠ 0) :
    BulkTrace.value M η v = Origin.insertion M η v := by
  rw [Origin.insertion_eq M η v hg]
  have hw : sinh (Origin.endpoint M η v) * sinh v ≠ 0 := hg
  have ha : sinh (Origin.endpoint M η v) ≠ 0 := left_ne_zero_of_mul hw
  have hb : sinh v ≠ 0 := right_ne_zero_of_mul hw
  have hc : (M:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  have h : sinh ((M+1:ℂ)*η) = sinh (Origin.endpoint M η v) * cosh v -
      cosh (Origin.endpoint M η v) * sinh v := by
    rw [← sinh_sub]
    simp [Origin.endpoint]
  rw [BulkTrace.value,h,show Spin.scalar M η v =
    sinh (Origin.endpoint M η v) * sinh v from rfl,Nat.cast_succ]
  field_simp
  ring

theorem centre_origin (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (Δ : ℝ) :
    centre hp u 0 Δ 0 = Origin.insertion M η u :=
  (response_value hp hg Δ).trans (bulk_origin M η u hg)

#print axioms bulk_origin
#print axioms centre_origin
end XXZ.StringsIX.Resonance.Opp
end

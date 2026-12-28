import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNRow
import AFRUCycle
import Bridge.StepsRate
import AFNWeights

set_option maxHeartbeats 1150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

open Inversion.Reorder.Fusion.Selection (Fixed periodic_levels)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.Resonance.Opp (twistW)
open StringsIX.Resonance.Opp.General (stripProduct strip_off residual residual_action open_bound periodic_bound
  start_local_bounds strip_difference stripFactor stripDen BothBounds)
variable {M : ℕ} {ph : Bool} {t δ : ℝ}

open Inversion Inversion.Reorder Product.PassNorm Product.ScalarQuotient
open Twisted
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)

include h0 h1 hj hj2 in
theorem plane_product (per : Bool) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (π * (Plane.row α j).c) {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ L,
      ‖pMat per (dimR α j-2) L (π*α) a g (rowShift (dimR α j-2) α j ζ)‖ ≤ C := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  rw [hM,Nat.add_sub_cancel]
  cases per
  · obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
    let : CompactSpace W := isCompact_iff_compactSpace.mp hw
    let l : Boxes β W → ℝ := fun s => s.2.1.val
    let g₀ : Boxes β W → ℝ := fun s => s.2.2.val
    have hl : Continuous l := by unfold l; fun_prop
    have hg₀ : Continuous g₀ := by unfold g₀; fun_prop
    let v := fun s : Boxes β W => rowShift M α j s.1.val
    let r := fun s : Boxes β W => 2*(v s).re
    let y := fun s : Boxes β W => Twisted.height M (parityD α j) (π*α) (v s)
    have hv : Continuous v := by unfold v; exact (rowShift_continuous M j α).comp (by fun_prop)
    have hr : Continuous r := by unfold r; fun_prop
    have hy : Continuous y := by unfold y Twisted.height; fun_prop
    have hn (s : Boxes β W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.1.property)).1
    have had (s : Boxes β W) : Admissible (M+1) (parityD α j) (π*α) (y s) :=
      Gibbs.Bond.admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.1.property)).2
    have hrec (s : Boxes β W) : Line.point (M+1) (parityD α j) (π*α) (r s) (y s) = v s :=
      Twisted.recover_point _ _ _ _
    have hne (s : Boxes β W) : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
    have hη : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Twisted.sinh_ne hp
    let e (s : Boxes β W) := Ends.mk (π*α) (l s) (g₀ s)
    have hfamily := EndWeights.plane_family hη hl hg₀ hv hne (M+1) (M+1) (M+2)
    obtain ⟨D,hD⟩ := interior_product hfamily (fun _ => rfl)
      (continuous_const (y:=π*α)) hr hy had hn (fun s => (e s).coordinates)
      (fun s => (hrec s).symm)
    refine ⟨D,fun a g ha ζ hζ L => ?_⟩
    let s : Boxes β W := (⟨ζ,interior_subset (hk hζ)⟩,⟨a,abs_le.mp (ha rfl).1⟩,⟨g,abs_le.mp (ha rfl).2⟩)
    exact hD s L
  · have hn := Twisted.sinh_ne hp
    obtain ⟨ν, m, hν, hν', hm, hn', -⟩ := AxPass.exists_density 0 0 (Real.cos (π*α))
    have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
    choose V f hV using fun L => exists_joint true L (m L) (π*α) 0 0
    choose q hF using fun L => (hV L).fixed
    have hl := periodic_levels hn hF
    have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
    obtain ⟨_,_,h₀,_,⟨C,hC⟩,_⟩ := (Twisted.on_compact_for_basis hl (J:=-2) (by norm_num) 0 0 hm
      (Gibbs.Bond.interior_of_limit hν hν' hn') hp hd).2 _ (hK.image h2)
      (((maps_phase (parityD α j) (π * (Plane.row α j).c)).mono_left hKU).image_subset)
    exact ⟨C,fun a g _ ζ hζ L => hC _ (h₀ (mem_image_of_mem _ hζ)) L a⟩

#print axioms plane_product
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

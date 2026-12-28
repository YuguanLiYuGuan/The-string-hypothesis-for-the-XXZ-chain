import StringsIX.OppScheduleBorel

/-! Borel measurability of the integrated rate follows by taking the
union of open sets in the spectral plane. No measurability of a
choice of a strip, an integer lift or its width is needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open Segment.Plane.Origin MeasureTheory
variable {p q : Point} {M : ℕ} {b z : ℝ}
namespace Cut
def raw (t : ℝ) (M : ℕ) (b z : ℝ) (p : Point) :=
  if h : Nonempty (Cut t p M) then h.some.primitive b z h.some.w else 0

theorem raw_value (X : Cut t p M) (b z : ℝ) :
    raw t M b z p = X.primitive b z X.w := by
  have h : Nonempty (Cut t p M) := ⟨X⟩
  obtain ⟨hs,_,hw⟩ := same h.some X
  simp only [raw,dite_eq_left h,primitive,hs,hw]

def allowed (t : ℝ) (M : ℕ) : Set ℂ :=
  ⋃ (q : Point) (X : Cut t q M), X.here

theorem allowed_open (t : ℝ) (M : ℕ) : IsOpen (allowed t M) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun X => X.here_open

theorem allowed_iff : Segment.Plane.spectral p ∈ allowed t M ↔ Nonempty (Cut t p M) := by
  simp only [allowed,Set.mem_iUnion]
  exact ⟨fun ⟨_,X,hX⟩ => ⟨X.transport hX⟩,fun ⟨X⟩ => ⟨p,X,X.here_mem⟩⟩

theorem measurable_raw (M : ℕ) (hc : uniformBulk b z (Real.cos t)) :
    Measurable (raw t M b z) := by
  apply measurable_of_isOpen
  intro S hS
  let V := ⋃ (q : Point) (X : Cut t q M), X.here ∩
    ((X.primitive b z) ∘ X.back) ⁻¹' S
  have hV : IsOpen V := by
    refine isOpen_iUnion fun q => isOpen_iUnion fun X => ?_
    have hcont : Continuous X.back := by unfold back; fun_prop
    exact ((X.primitive_cont hc).comp hcont.continuousOn (fun _ h => h)).isOpen_inter_preimage
      X.here_open hS
  have he : (raw t M b z) ⁻¹' S =
      Segment.Plane.spectral ⁻¹' V ∪
      (Segment.Plane.spectral ⁻¹' (allowed t M)ᶜ ∩ { _p : Point | (0:ℝ) ∈ S}) := by
    ext p
    simp only [V,Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Function.comp_apply,
      Set.mem_union,Set.mem_compl_iff,Set.mem_ofPred_eq,allowed_iff]
    constructor
    · intro h
      by_cases hx : Nonempty (Cut t p M)
      · left
        refine ⟨p,hx.some,hx.some.here_mem,?_⟩
        rw [raw_value hx.some] at h
        simpa [back,hx.some.lift_eq] using h
      exact Or.inr ⟨hx,by simpa [raw,hx] using h⟩
    rintro (⟨q,X,hv,hu⟩|⟨hx,hu⟩)
    · rw [raw_value (X.transport hv)]
      exact hu
    simpa [raw,hx] using hu
  rw [he]
  exact (hV.measurableSet.preimage spectral_measurable).union
    (((allowed_open _ _).measurableSet.compl.preimage spectral_measurable).inter (MeasurableSet.const _))

end Cut

theorem physicalRate_of_bulk (d : Schedule T) (f : T → ℝ) (D : ℕ) (r : T)
    (hc : uniformBulk (d.coupling r) (f r) (Real.cos t)) :
    Measurable (physicalRate t d f D r) := by
  have hm (k : ℕ) : Measurable (fun p : Point => H t p k) := by
    unfold H Segment.edgeHeight
    exact (((measurable_fst.cosh.sub (measurable_snd.add measurable_const).norm.cos).div
      measurable_const).sqrt).log
  let M := D-2
  let S := {p : Point | Nonempty (Cut t p M)}
  have hS : MeasurableSet S := by
    have he : S = Segment.Plane.spectral ⁻¹' Cut.allowed t M :=
      Set.ext fun _ => Cut.allowed_iff.symm
    exact he.symm ▸ (Cut.allowed_open _ _).measurableSet.preimage spectral_measurable
  let F := fun p : Point => (H t p (M+2) - H t p 0)/2 +
    Cut.raw t M (d.coupling r) (f r) p
  have hF : Measurable F := (((hm (M+2)).sub (hm 0)).div measurable_const).add
    (Cut.measurable_raw M hc)
  have he : physicalRate t d f D r = S.indicator F := by
    ext p
    by_cases h : Nonempty (Cut t p M)
    · rw [Set.indicator_of_mem (show p ∈ S from h)]
      unfold F
      rw [Cut.raw_value h.some]
      simp only [physicalRate,show D-2 = M from rfl,dite_eq_left h]
      rfl
    rw [Set.indicator_of_notMem (show p ∉ S from h)]
    simp only [physicalRate,show D-2 = M from rfl,dite_eq_right h]
  exact he.symm ▸ hF.indicator hS

theorem physicalRate_measurable (d : Schedule T) (f : T → ℝ) (D : ℕ) (r : T)
    (hc : BergamaschiChen (linkTemperature (d.coupling r) (f r) (Real.cos t))) :
    Measurable (physicalRate t d f D r) :=
  physicalRate_of_bulk d f D r (bulk_cited_at hc)

#print axioms physicalRate_of_bulk
#print axioms Cut.measurable_raw
#print axioms physicalRate_measurable
end XXZ.StringsIX.Resonance.Opp.General
end

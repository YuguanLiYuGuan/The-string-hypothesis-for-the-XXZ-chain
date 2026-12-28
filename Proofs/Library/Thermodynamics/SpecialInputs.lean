import XXZ.PhaseFourSpecialLaw
import XXZ.PhaseFourSiteCompanion
import XXZ.PhaseFourDetCritical

/-! Remaining inputs after specializing homogeneous eigenbranches.
No counting or transversality hypotheses are needed in addition to
the scalar recovery and inhomogeneous physical point conditions. -/
noncomputable section
open Polynomial Complex Filter Finset
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Site Step65.Det

variable {n m d : ℕ}
theorem responses_of_recovery (hm : 2 ≤ m) (hd : d.Coprime m)
    (hq : ∀ j : Fin n, Known n (fun x => x (.inl j))) (hp : PhysicalPoints n m d) :
    Responses n m d := by
  obtain ⟨U,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨P,hP⟩ := Known.recovers hq hm hd
  exact ⟨U,H,A,B,τ,h,h.variation_of_scalar hm hd hP hp⟩

theorem determinant_of_recovery (hq : ∀ j : Fin n, Known n (fun x => x (.inl j)))
    (hp : ∀ m ∈ Icc 2 n, ∀ d ∈ Step65.Angle.numerators m, PhysicalPoints n m d)
    (he : AtPositive n) (hu : ∀ α, Pivots n α → Critical n α) :
    ∃ c : ℂ, c ≠ 0 ∧ Step65.Det.poly n = C c * Step65.Angle.corrected n := by
  refine factorization_of_critical n ?_ he hu
  intro m hm d hd
  have hm' := (mem_Icc.mp hm).1
  have hd' := (Step65.Angle.valid hm' hd).2.2.symm
  exact (responses_of_recovery hm' hd' hq (hp m hm d hd)).interior hm' hd'

end XXZ.Step61.Specialize

import XXZ.PhaseFourHardyMetric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Minimal representatives in the metric induced by |J|. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}


theorem project {T : Op} (hu : IsUnit T)
    (N : Submodule ℂ H) (hc : IsClosed (N : Set H)) (x : H) :
    ∃ v ∈ N, ∀ y ∈ N, ⟪T y, T (x-v)⟫ = 0 := by
  let V := N.map T.toLinearMap
  have hV : IsClosed (V : Set H) := by
    obtain ⟨L,hL⟩ := hu.exists_left_inv
    have hm : (V : Set H) = L ⁻¹' (N : Set H) := by
      ext y
      obtain ⟨z,rfl⟩ := (unit_bijective hu).2 y
      have he : L (T z)=z := by
        change (L*T) z=z
        rw [hL]
        rfl
      change T z ∈ V ↔ L (T z) ∈ N
      rw [he]
      exact ⟨fun ⟨w,hw,h⟩ => (unit_bijective hu).1 (show T w = T z from h) ▸ hw,
        fun hz => ⟨z,hz,rfl⟩⟩
    rw [hm]
    exact hc.preimage L.continuous
  let : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨u,⟨v,hv,rfl⟩,w,hw,he⟩ := V.exists_add_mem_mem_orthogonal (T x)
  refine ⟨v,hv,fun y hy => ?_⟩
  change T x = T v + w at he
  rw [map_sub,he,add_sub_cancel_left]
  exact (V.mem_orthogonal w).mp hw _ ⟨y,hy,rfl⟩

end XXZ.Step65.Hardy
end

import AnnalsGibbs.NormScalarEntry
import AnnalsGibbs.NormScalarDual

/-! Relate the quotient by the scalar matrices to the trace-zero
representatives of Paper117B.Periodic. The trace comparison applies
at every spectral parameter without dividing by a quantum integer. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 850000

variable {m n : ℕ} {η v : ℂ}

def traceCoords (m : ℕ) : traceless m →ₗ[ℂ] (Coord m → ℂ) :=
  coords m ∘ₗ (traceless m).subtype

theorem traceCoords_project (G : EndSpace m) : traceCoords m (project m G) = coords m G := by
  change coords m (residue G) = _
  have h₁ := (coords_zero (1 : EndSpace m)).mpr ⟨1,(one_smul _ _).symm⟩
  rw [residue,map_sub,map_smul,h₁,smul_zero,sub_zero]

theorem traceCoords_bijective (m : ℕ) : Function.Bijective (traceCoords m) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro G hz
    obtain ⟨c,hc⟩ := (coords_zero G.val).mp hz
    rw [← project_eq G,hc,map_smul,project_one,smul_zero]
  · intro f
    exact ⟨project m (lift f),by rw [traceCoords_project,coords_lift]⟩

theorem trace_entry (m : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (x y : Bits n) :
    (∑ i, entry m η v p i i) x y =
      ((scalar m η v)^n)⁻¹ * LinearMap.trace ℂ _
        (induced m η v (words p x) (words p y)) := by
  let A := Matrix.of fun i j => entry m η v p i j x y
  have ht : (∑ i, entry m η v p i i) x y = A.trace := by rw [Matrix.sum_apply]; rfl
  have he : LinearMap.trace ℂ _ A.toLin' =
      LinearMap.trace ℂ _ (((scalar m η v)^n)⁻¹ •
        induced m η v (words p x) (words p y)) := by
    refine trace_of_intertwiner (traceCoords m) (traceCoords_bijective m) ?_
    intro G
    rw [Matrix.toLin'_apply, LinearMap.smul_apply, map_smul]
    change (Matrix.of fun i j => entry m η v p i j x y) *ᵥ coords m G.val =
      _ • traceCoords m (project m (word m η v (words p x) (words p y) G.val))
    rw [entry_action, traceCoords_project, action, map_smul]
  rw [ht,← Matrix.trace_toLin'_eq,he,map_smul,smul_eq_mul]

/-- Both orientations of the physical pass use the same map pack. -/
theorem packed_action (hp : Interior m η) (v : ℂ) (p : Equiv.Perm (Fin n))
    (x y : Bits n) (G : EndSpace m) :
    (((scalar m η v)^n)⁻¹ • combined m m η v (words p x) (words p y)) *ᵥ pack m η G =
      pack m η (action m η v (words p x) (words p y) G) := by
  rw [Matrix.smul_mulVec, combined_pack_interior hp, action, map_smul]

#print axioms traceCoords_project
#print axioms traceCoords_bijective
#print axioms trace_entry
#print axioms packed_action
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end

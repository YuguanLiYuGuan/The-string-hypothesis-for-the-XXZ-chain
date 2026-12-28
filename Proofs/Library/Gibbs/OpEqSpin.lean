import AnnalsGibbs.ThermalBasis
import AnnalsGibbs.GenericSpin
import XXZ.Step34WallsHistogram

/-! Coordinates for the Gibbs sector. At site i a true bit means a
down spin, i.e. membership of i in the finite subset. The vector
index remains the one chosen in the joint orthonormal basis. -/
noncomputable section
open Matrix Complex WithLp
namespace XXZ.AnnalsGibbs.Q.Generic
open Gibbs.Bond Step33.WallCount
variable {L M : ℕ} {J : Type} [Fintype J]

theorem sector_index_nonempty (h : M ≤ L) : Nonempty (Sector L M) := by
  have hh : M ≤ (Finset.univ : Finset (Fin L)).card := by simpa using h
  obtain ⟨s,hs⟩ := Finset.powersetCard_nonempty.mpr hh
  exact ⟨⟨s,(Finset.mem_powersetCard.mp hs).2⟩⟩

theorem numberDown_bits (s : Finset (Fin L)) :
    Bethe.numberDown (bits L s) = s.card := by
  simp [Bethe.numberDown,bits]

def sectorEquiv (L M : ℕ) : Sector L M ≃ SectorWords L M :=
  Equiv.subtypeEquiv (bits L) fun s => by rw [numberDown_bits]

theorem sectorEquiv_apply (s : Sector L M) :
    (sectorEquiv L M s).val = Bethe.sectorBits s := rfl

def spinCoords (L M : ℕ) :
    EuclideanSpace ℂ (Sector L M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SectorWords L M) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sectorEquiv L M)

theorem spinCoords_apply (v : EuclideanSpace ℂ (Sector L M)) (s : Sector L M) :
    spinCoords L M v (sectorEquiv L M s) = v s := by
  change v ((sectorEquiv L M).symm (sectorEquiv L M s)) = _
  rw [Equiv.symm_apply_apply]

def spinBasis (B : OrthonormalBasis J ℂ (EuclideanSpace ℂ (Sector L M))) :
    SectorBasis J L M :=
  B.map (spinCoords L M)

theorem lift_spinCoords (v : EuclideanSpace ℂ (Sector L M)) (s : Finset (Fin L)) :
    liftVector (spinCoords L M v) (bits L s) =
      if h : s.card = M then v ⟨s,h⟩ else 0 := by
  by_cases h : s.card = M
  · rw [dite_eq_left h]
    have hs := (numberDown_bits s).trans h
    rw [liftVector,ofLp_toLp,dite_eq_left hs]
    exact spinCoords_apply v ⟨s,h⟩
  rw [dite_eq_right h,liftVector,ofLp_toLp,dite_eq_right (by rwa [numberDown_bits])]

theorem lift_spinBasis (B : OrthonormalBasis J ℂ (EuclideanSpace ℂ (Sector L M)))
    (i : J) (s : Finset (Fin L)) :
    liftVector (spinBasis B i) (bits L s) =
      if h : s.card = M then B i ⟨s,h⟩ else 0 := by
  rw [spinBasis,OrthonormalBasis.map_apply,lift_spinCoords]

def spinMatrix (A : Op L) : Matrix (Bits L) (Bits L) ℂ :=
  A.submatrix (bits L).symm (bits L).symm

theorem spinMatrix_apply (A : Op L) (s t : Finset (Fin L)) :
    spinMatrix A (bits L s) (bits L t) = A s t := by
  simp only [spinMatrix,submatrix_apply,Equiv.symm_apply_apply]

theorem spinMatrix_action (A : Op L) (y : Bits L → ℂ) (s : Finset (Fin L)) :
    (spinMatrix A *ᵥ y) (bits L s) = (A *ᵥ fun t => y (bits L t)) s := by
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (bits L)]
  simp only [spinMatrix_apply]

/-- A full matrix acting separately in each particle sector has the
same eigenvalue on the zero extension in spin coordinates. -/
theorem lift_eigenvalue (A : Op L)
    (T : ∀ N, Matrix (Sector L N) (Sector L N) ℂ)
    (hr : ∀ N w (s : Sector L N), (T N *ᵥ fun j => w j.val) s = (A *ᵥ w) s.val)
    {v : EuclideanSpace ℂ (Sector L M)} {a : ℂ}
    (hv : T M *ᵥ v.ofLp = a • v.ofLp) :
    spinMatrix A *ᵥ (liftVector (spinCoords L M v)).ofLp =
      a • (liftVector (spinCoords L M v)).ofLp := by
  let w := fun s => liftVector (spinCoords L M v) (bits L s)
  have hw (s) : w s = if h : s.card = M then v ⟨s,h⟩ else 0 := lift_spinCoords v s
  funext x
  obtain ⟨s,rfl⟩ := (bits L).surjective x
  rw [spinMatrix_action,Pi.smul_apply]
  change (A *ᵥ w) s = a • w s
  by_cases h : s.card = M
  · have hs : (fun i : Sector L M => w i.val) = v.ofLp := by
      funext i
      rw [hw,dite_eq_left i.property]
    rw [← hr M w ⟨s,h⟩,hs,hv,Pi.smul_apply,hw,dite_eq_left h]
  have hz : (fun i : Sector L s.card => w i.val) = 0 := by
    funext i
    rw [hw,dite_eq_right (by rwa [i.property])]
    rfl
  rw [← hr s.card w ⟨s,rfl⟩,hz,mulVec_zero,hw,dite_eq_right h,smul_zero]
  rfl

#print axioms sector_index_nonempty
#print axioms numberDown_bits
#print axioms sectorEquiv_apply
#print axioms spinCoords_apply
#print axioms lift_spinCoords
#print axioms lift_spinBasis
#print axioms spinMatrix_apply
#print axioms spinMatrix_action
#print axioms lift_eigenvalue
end XXZ.AnnalsGibbs.Q.Generic

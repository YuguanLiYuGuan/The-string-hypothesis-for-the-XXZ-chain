import StringsIX.AxisAction
import AnnalsGibbs.OVIIIMatrix

/-! Compress each of the actual fused transfer matrices to the sector
used by the angle variation. The complete frame identifies the
matrix, with no condition on evaluations of the Baxter polynomial. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open Gibbs.Bond Q.Generic WithLp
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection

abbrev Full := Product.Physical c.L

def wordAt (i : c.Site) : Bits c.L := (sectorEquiv c.L c.N i).val
def sectorPart (T : c.Full) : c.Mat := T.submatrix c.wordAt c.wordAt

theorem word_down (i : c.Site) : Bethe.numberDown (c.wordAt i) = c.N :=
  (sectorEquiv c.L c.N i).property

theorem sectorPart_apply (T : c.Full) (i j : c.Site) :
    c.sectorPart T i j = T (c.wordAt i) (c.wordAt j) := rfl

theorem sectorPart_smul (t : ℂ) (T : c.Full) :
    c.sectorPart (t • T) = t • c.sectorPart T := rfl

theorem sectorPart_sub (X Y : c.Full) :
    c.sectorPart (X-Y) = c.sectorPart X - c.sectorPart Y := rfl

theorem lifted_value (V : c.Basis) (i j : c.Site) :
    liftVector (spinBasis V i) (c.wordAt j) = V i j := by
  rw [wordAt,spinBasis,OrthonormalBasis.map_apply,liftVector,ofLp_toLp,
    dite_eq_left (sectorEquiv c.L c.N j).property]
  exact spinCoords_apply (V i) j

theorem project_eigen {V : c.Basis} {T : c.Full} {r : ℂ} {i : c.Site}
    (he : Inversion.Reorder.op T (liftVector (spinBasis V i)) =
      r • liftVector (spinBasis V i)) :
    c.sectorPart T *ᵥ (V i).ofLp = r • (V i).ofLp := by
  have hv : T *ᵥ (liftVector (spinBasis V i)).ofLp = r • (liftVector (spinBasis V i)).ofLp :=
    congrArg WithLp.ofLp he
  funext j
  have h := congrFun hv (c.wordAt j)
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at h ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits c.L => Bethe.numberDown w = c.N),
      add_comm,Finset.sum_eq_zero (fun k _ => by simp [liftVector,k.property]),zero_add] at h
  rw [← Equiv.sum_comp (sectorEquiv c.L c.N)] at h
  change (∑ k : c.Site, T (c.wordAt j) (c.wordAt k) * liftVector (spinBasis V i) (c.wordAt k)) =
    r * liftVector (spinBasis V i) (c.wordAt j) at h
  simp only [c.lifted_value] at h
  exact h

def fullFusion (r : ℝ) (v : ℂ) (i m : ℕ) : c.Full :=
  if c.per then Twisted.fused r c.b c.L (c.x v) i m
  else (c.ends r).fused c.L (c.x v) i m

variable {r : ℝ} {v : ℂ} {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem fullFusion_action (h : Fixed c.per c.L c.N r c.b c.d V f a) (hv : (c.x v).re ≠ 0)
    (i m : ℕ) (l : c.Site) :
    Inversion.Reorder.op (c.fullFusion r v i m) (liftVector (spinBasis V l)) =
      c.spec r (f l) v i (m+1) • liftVector (spinBasis V l) := by
  unfold fullFusion spec
  cases hp : c.per with
  | false =>
    rw [hp] at h
    exact (c.ends r).fused_eigen hv (h.open_line l) i m ((c.ends r).initial hv c.L i)
      (fun j _ => (c.ends r).full_step hv c.L i j)
  | true =>
    rw [hp] at h
    exact Twisted.fused_eigen hv (h.periodic_line l) i m

theorem physical_fusion (h : Fixed c.per c.L c.N r c.b c.d V f a) (hv : (c.x v).re ≠ 0)
    (i m : ℕ) :
    c.sectorPart (c.fullFusion r v i m) = c.fused (c.atW r v) i (m+1) := by
  have hh : (c.sectorPart (c.fullFusion r v i m)).mulVecLin =
      (c.fused (c.atW r v) i (m+1)).mulVecLin := by
    apply LinearMap.ext_on (c.basis_span V)
    rintro _ ⟨l,rfl⟩
    have he (j : ℕ) : c.T (c.atW r v) j *ᵥ (V l).ofLp =
        (f l ∘ (c.ends r).u (c.x v)) j • (V l).ofLp := by
      rw [c.T_at]; exact (h l).1 _
    rw [mulVecLin_apply,mulVecLin_apply,c.project_eigen (c.fullFusion_action h hv i m l),
      c.action he,c.spec_value]
  exact Matrix.mulVec_injective (congrArg DFunLike.coe hh)

#print axioms XXZ.StringsIX.Resonance.Model.project_eigen
#print axioms XXZ.StringsIX.Resonance.Model.fullFusion_action
#print axioms XXZ.StringsIX.Resonance.Model.physical_fusion
end XXZ.StringsIX.Resonance.Model
end

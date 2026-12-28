import StringsIX.NodeShiftIXU

/-! Full spin-space expression for the normalized derivative term.
An eigenbasis of lifted sector vectors implies vanishing of every
matrix entry from that sector to its complement. This also holds
for the derivative, so compression respects the product B* A'. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
variable {τ : ℂ → ℂ} {v : ℂ}

open Step61.Site.Fusion.Spin.Pass
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic WithLp
open scoped InnerProductSpace

theorem node_columns {T : c.Full}
    (V : c.Basis) (he : ∀ i, ∃ z : ℂ,
      Inversion.Reorder.op T (liftVector (spinBasis V i)) =
        z • liftVector (spinBasis V i))
    (x : Bits c.L) (hx : Bethe.numberDown x ≠ c.N) (j : c.Site) :
    T x (c.wordAt j) = 0 := by
  let u := fun k => T x (c.wordAt k)
  have h (v : c.Site → ℂ)
      (hv : v ∈ Submodule.span ℂ (Set.range (fun i => (V i).ofLp))) :
      u ⬝ᵥ v = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      obtain ⟨z,hz⟩ := he i
      have ht : T *ᵥ (liftVector (spinBasis V i)).ofLp =
          z • (liftVector (spinBasis V i)).ofLp := congrArg WithLp.ofLp hz
      have h0 : (T *ᵥ (liftVector (spinBasis V i)).ofLp) x = 0 := by
        rw [ht,Pi.smul_apply]
        simp [liftVector,hx]
      simp only [mulVec,dotProduct] at h0
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits c.L => Bethe.numberDown w = c.N),
        add_comm,Finset.sum_eq_zero (fun k _ => by simp [liftVector,k.property]),zero_add] at h0
      rw [← Equiv.sum_comp (sectorEquiv c.L c.N)] at h0
      change (∑ k : c.Site, T x (c.wordAt k) * liftVector (spinBasis V i) (c.wordAt k)) = 0 at h0
      simp only [c.lifted_value] at h0
      exact h0
    | zero => simp
    | add v w _ _ hv hw => rw [dotProduct_add,hv,hw,add_zero]
    | smul b v _ hv => rw [dotProduct_smul,hv,smul_zero]
  have hu := h (Pi.single j 1) (by rw [c.basis_span]; exact Submodule.mem_top)
  rw [dotProduct_single_one] at hu
  exact hu

theorem node_sector_mul (T X : c.Full)
    (hx : ∀ x, Bethe.numberDown x ≠ c.N → ∀ j, X x (c.wordAt j) = 0) :
    c.sectorPart (T*X) = c.sectorPart T * c.sectorPart X := by
  ext i j
  simp only [sectorPart_apply,Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits c.L => Bethe.numberDown w = c.N),
    add_comm,Finset.sum_eq_zero (fun k _ => by rw [hx k k.property j,mul_zero]),zero_add]
  rw [← Equiv.sum_comp (sectorEquiv c.L c.N)]
  rfl

def nodeFullA (z : ℂ) := c.fullFusion c.t z 0 (c.s-1)
def nodeFullB := c.fullFusion c.t 0 1 (c.s-1)
def nodeFullU := (c.h 0 0*c.h 0 c.s)⁻¹ • (c.nodeFullB * derivM c.nodeFullA)

theorem node_fullA_at (hv : (c.x v).re ≠ 0) :
    c.sectorPart (c.nodeFullA v) = c.A v := by
  rw [nodeFullA,c.compress_fusion c.t hv,show c.s-1+1 = c.s by have := c.hs; omega,
    A,atW,c.arc_zero]

theorem node_fullB_at : c.sectorPart c.nodeFullB = c.Bstar := by
  rw [nodeFullB,c.compress_fusion c.t c.x0_off,
    show c.s-1+1 = c.s by have := c.hs; omega,Bstar,c.atW0]

theorem node_dFullA :
    c.sectorPart (derivM c.nodeFullA) = derivM c.A := by
  ext i j
  have he : (fun z => c.nodeFullA z (c.wordAt i) (c.wordAt j)) =ᶠ[𝓝 (0:ℂ)]
      (fun z => c.A z i j) :=
    c.x_ne.mono fun _ hv => congrArg (fun T : c.Mat => T i j) (c.node_fullA_at hv)
  exact he.deriv_eq

theorem node_dFullA_outside (x : Bits c.L) (hx : Bethe.numberDown x ≠ c.N) (j : c.Site) :
    derivM c.nodeFullA x (c.wordAt j) = 0 := by
  obtain ⟨W,g,q,hw⟩ := c.physical_frame c.t
  have he : (fun z => c.nodeFullA z x (c.wordAt j)) =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    filter_upwards [c.x_ne] with z hz
    exact c.node_columns (T:=c.nodeFullA z) W
      (fun i => ⟨_,c.fullFusion_action hw hz 0 (c.s-1) i⟩) x hx j
  exact he.deriv_eq.trans (deriv_const _ _)

theorem node_sector_U : c.sectorPart c.nodeFullU = c.nodeU := by
  rw [nodeFullU,sectorPart_smul,c.node_sector_mul _ _ c.node_dFullA_outside,
    c.node_fullB_at,c.node_dFullA,nodeU]

theorem nodeFullU_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i (c.sectorPart c.nodeFullU) = c.auxU (f i) := by
  rw [c.node_sector_U,c.nodeU_element hf]

theorem auxU_full (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.auxU (f i) =
      ⟪liftVector (spinBasis V i), Inversion.Reorder.op c.nodeFullU
        (liftVector (spinBasis V i))⟫_ℂ := by
  rw [← c.element_full, c.nodeFullU_element hf]

#print axioms XXZ.StringsIX.Resonance.Model.node_columns
#print axioms XXZ.StringsIX.Resonance.Model.node_sector_mul
#print axioms XXZ.StringsIX.Resonance.Model.node_dFullA
#print axioms XXZ.StringsIX.Resonance.Model.node_dFullA_outside
#print axioms XXZ.StringsIX.Resonance.Model.node_sector_U
#print axioms XXZ.StringsIX.Resonance.Model.nodeFullU_element
#print axioms XXZ.StringsIX.Resonance.Model.auxU_full
end XXZ.StringsIX.Resonance.Model
end

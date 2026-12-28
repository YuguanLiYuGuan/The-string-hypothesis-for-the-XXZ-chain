import StringsIX.OppIXOpenPair
import AnnalsGibbs.NormScalarPass

/-! The scalar line and its normalized trace dual in the two-pass coordinates.
The contraction estimate uses the traceless residual only, also when [M+1]=0. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


def unitLine (M : ℕ) (η : ℂ) := pack M η 1

def dualLine (hp : Interior M η) : Before M →ₗ[ℂ] ℂ where
  toFun v := ((Inversion.Reorder.Interior.changeOfBasis hp).symm v).trace / ((M:ℂ)+1)
  map_add' v w := by simp only [map_add,trace_add,add_div]
  map_smul' z v := by
    simp only [map_smul,trace_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc]

theorem dualLine_apply (hp : Interior M η) (G : EndSpace M) :
    dualLine hp (pack M η G) = G.trace / ((M:ℂ)+1) := by
  let e := Inversion.Reorder.Interior.changeOfBasis hp
  change (e.symm (e G)).trace / _ = _
  rw [e.symm_apply_apply]

theorem dual_unit (hp : Interior M η) : dualLine hp (unitLine M η) = 1 := by
  rw [unitLine,dualLine_apply,trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact div_self (by exact_mod_cast (show M+1 ≠ 0 by omega))

def embedding (hp : Interior M η) : (Coord M → ℂ) →ₗ[ℂ] Before M :=
  pack M η ∘ₗ (traceless M).subtype ∘ₗ
    (LinearEquiv.ofBijective (traceCoords M) (traceCoords_bijective M)).symm.toLinearMap

theorem embedding_eq (hp : Interior M η) (F : Before M) :
    embedding hp (fromPair hp F) = F - dualLine hp F • unitLine M η := by
  obtain ⟨G,rfl⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 F
  let e := LinearEquiv.ofBijective (traceCoords M) (traceCoords_bijective M)
  rw [fromPair_pack,dualLine_apply,← traceCoords_project]
  change pack M η (e.symm (e (project M G))).val = _
  rw [e.symm_apply_apply]
  change pack M η (residue G) = _
  rw [residue,map_sub,map_smul,unitLine]

def bare (M : ℕ) (η u : ℂ) : Data M M := ⟨η,u,Spin.scalar M η u,0,0,0⟩
abbrev pass0 (M : ℕ) (η u : ℂ) (σ : Equiv.Perm (Fin n)) :=
  (bare M η u).pair σ

theorem pass0_eq (M : ℕ) (η u : ℂ) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M M) :
    pass0 M η u σ i j = Opp.pair M n η u (Spin.scalar M η u) 0 σ i j :=
  (pair_data (bare M η u) σ i j).symm

theorem unit_pass (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (σ : Equiv.Perm (Fin n)) (x y : Bits n) :
    (Matrix.of fun i j => pass0 M η u σ i j x y) *ᵥ unitLine M η =
      (1 : Physical n) x y • unitLine M η := by
  have e : (Matrix.of fun i j => pass0 M η u σ i j x y) =
      (((Spin.scalar M η u)^n)⁻¹ • combined M M η u (words σ x) (words σ y)) := by
    ext i j
    rw [Matrix.of_apply,pass0,Data.pair,Matrix.smul_apply,paired]
    rfl
  have hs := scalar_invariant hg (words σ x) (words σ y) 1
  simp only [one_smul,Matrix.one_apply,(words σ).injective.eq_iff] at hs
  rw [e,unitLine,packed_action hp,hs,map_smul,Matrix.one_apply]

theorem expand_vector {I : Type} [Fintype I] [DecidableEq I] (v : I → ℂ) :
    ∑ i, v i • Pi.single i (1:ℂ) = v := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem expand_coeff {I J : Type} [Fintype I] [DecidableEq I]
    (A : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (v : I → ℂ) (j : J) :
    A v j = ∑ i, v i * A (Pi.single i 1) j := by
  conv => lhs; rw [← expand_vector v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem dual_sum (hp : Interior M η) (v : Before M) :
    dualLine hp v = ∑ i, dualLine hp (Pi.single i 1) * v i := by
  conv => lhs; rw [← expand_vector v]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

#print axioms dual_unit
#print axioms embedding_eq
#print axioms pass0_eq
#print axioms unit_pass
#print axioms dual_sum
end XXZ.StringsIX.Resonance.Opp
end

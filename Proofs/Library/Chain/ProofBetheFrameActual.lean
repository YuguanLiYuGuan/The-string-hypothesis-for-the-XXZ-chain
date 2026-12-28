import ProofBetheFrameField
import ProofCutFull

/-! The witnesses for specialization record both the root variables and
the creation vectors. The open-chain ratios use physical real fields. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA Separate
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)}

def periodicRoots (l : List (Fin L)) (z : ℂ) (θ : Fin L → ℂ) (t b : ℝ)
    (w : Roots L M) : Roots L M :=
  fun s => (family l).argument s ((z*(I*t),z • θ,Q.twist b),w s)

def openRoots (l : List (Fin L)) (z : ℂ) (θ : Fin L → ℂ) (t : ℝ) (p q : ℂ)
    (w : Roots L M) : Roots L M :=
  fun s => (Open.family l).argument s ((z*(I*t),z • θ,p*z⁻¹,q*z⁻¹),w s)

def Actual (per : Bool) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z : ℂ)
    (θ : Fin L → ℂ) (t b d : ℝ) (B : Frame L M) (τ : Values L M) (c : Coeff L M) : Prop :=
  z ≠ 0 ∧ (conj z = z ∨ conj z = -z) ∧ SiteAdjoint.RealSites θ ∧
  Ready per l z θ t b d B τ c ∧
  if per then
    ∃ w : Roots L M, Coordinate.PerFull hl hall (z*(I*t),z • θ,Q.twist b) w ∧
      ∀ i, let v := periodicRoots l z θ t b w i;
           B i = unitVector (perVector l (z*(I*t)) (z • θ) i v) ∧
           ∀ u, (perEq M z θ (I*t) (Q.twist b) (τ i)).eval (c i) (2*u+I*t) =
             ∏ j, sinh (z*u - v j)
  else
    let p := Limit.ratio z t b
    let q := Limit.ratio z t d
    ∃ w : Roots L M, Coordinate.OpFull hl hall (z*(I*t),z • θ,p*z⁻¹,q*z⁻¹) w ∧
      ∀ i, let v := openRoots l z θ t p q w i;
           B i = unitVector (opVector l (z*(I*t)) (z • θ) (q*z⁻¹) i v) ∧
           ∀ u, (opEq M z θ (I*t) p q (τ i)).eval (c i) (2*u+I*t) =
             Open.poly (z*(I*t)) v Finset.univ (z*u)

theorem Actual.ready {per : Bool} {hl : l.Nodup} {hall : ∀ i, i ∈ l} {z : ℂ}
    {θ : Fin L → ℂ} {t b d : ℝ} {B : Frame L M} {τ : Values L M} {c : Coeff L M}
    (h : Actual per hl hall z θ t b d B τ c) : Ready per l z θ t b d B τ c :=
  h.2.2.2.1

theorem make_basis (w : Sector L M → Sector L M → ℂ)
    (ho : Orthonormal ℂ (fun i => unitVector (w i))) :
    ∃ B : Frame L M, ∀ i, B i = unitVector (w i) := by
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  exact ⟨OrthonormalBasis.mk ho hs.ge,fun i => by rw [OrthonormalBasis.coe_mk]⟩

theorem unit_eigen {J : Type} [Fintype J] {w : J → ℂ} {A : Matrix J J ℂ} {r : ℂ}
    (he : A *ᵥ w = r • w) : A *ᵥ (unitVector w).ofLp = r • (unitVector w).ofLp := by
  change A *ᵥ ((‖toLp 2 w‖ : ℂ)⁻¹ • w) = r • ((‖toLp 2 w‖ : ℂ)⁻¹ • w)
  rw [mulVec_smul,he,smul_comm]

#print axioms make_basis
#print axioms unit_eigen
end XXZ.Annals55.BetheFrame

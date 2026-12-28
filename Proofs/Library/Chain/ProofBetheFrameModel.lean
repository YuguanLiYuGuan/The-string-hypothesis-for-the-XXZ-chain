import ProofBetheFrameActual
import ProofBetheFrameTQ
import ProofBetheFrameCoeff

/-! The same physical Bethe vectors and root polynomials satisfy the
joint eigenvalue equations and the shifted scaled TQ equations. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA Separate
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate
set_option maxHeartbeats 780000

variable {L M : ℕ} {l : List (Fin L)} {z : ℂ} {θ : Fin L → ℂ}

theorem periodic (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    (t b d : ℝ) (w : Roots L M)
    (h : Coordinate.PerFull hl hall (z*(I*t),z • θ,Q.twist b) w) :
    ∃ (B : Frame L M) (τ : Values L M) (c : Coeff L M),
      Actual true hl hall z θ t b d B τ c := by
  let v := periodicRoots l z θ t b w
  obtain ⟨he,hg,hi,hcross,hr⟩ := h
  have hs := tables (Y:=perY) (v:=v) hcross
  have hv : ∀ i, PerRegular l (z*(I*t)) (z • θ) (Q.twist b) i (v i) := fun i => (hr i).1
  have ho := periodic_orthonormal hl hall hz hz' hθ t b he hM hg v hv hs
  obtain ⟨B,hB⟩ := make_basis _ ho
  obtain ⟨f,_,hf⟩ := periodic_distinct hl hall he hM hg v hv hs
  let τ : Values L M := fun i u => (z⁻¹)^L * f i (z*u)
  choose c hc hq using fun i : Sector L M =>
    per_coeff hz ((Fintype.card_coe i.val).trans i.property) (v i) θ (I*t) (Q.twist b) (τ i)
  refine ⟨B,τ,c,hz,hz',hθ,?_,?_⟩
  · intro i
    refine ⟨fun u => ?_,hc i,per_solve hz (hf i).2 (hq i)⟩
    change SiteAdjoint.Scale.per M l z (I*t) θ (Q.twist b) u *ᵥ (B i).ofLp =
      τ i u • (B i).ofLp
    rw [hB,SiteAdjoint.Scale.per_scale hz,Limit.length_sites hl hall,smul_mulVec,
      unit_eigen ((hf i).1 _),smul_smul]
  simp only [ite_true]
  exact ⟨w,⟨he,hg,hi,hcross,hr⟩,fun i => ⟨hB i,hq i⟩⟩

theorem open_chain (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    (t : ℝ) (p q : ℂ) (hp : conj p = -p) (hq : conj q = -q) (w : Roots L M)
    (h : Coordinate.OpFull hl hall (z*(I*t),z • θ,p*z⁻¹,q*z⁻¹) w) :
    ∃ (B : Frame L M) (τ : Values L M) (c : Coeff L M),
      Actual false hl hall z θ t (field z t p) (field z t q) B τ c := by
  let v := openRoots l z θ t p q w
  obtain ⟨he,hg,hi,hcross,hr⟩ := h
  have hs := tables (Y:=opY (z*(I*t))) (v:=v) hcross
  have hv : ∀ i, OpRegular l (z*(I*t)) (z • θ) (p*z⁻¹) (q*z⁻¹) i (v i) :=
    fun i => (hr i).1
  have ho := open_orthonormal hl hall hz hz' hθ t hp hq he hM hg v hv hs
  obtain ⟨B,hB⟩ := make_basis _ ho
  obtain ⟨f,_,hf⟩ := open_distinct hl hall he hM hg v hv hs
  let τ : Values L M := fun i u => (z⁻¹)^(2*L) * f i (z*u)
  choose c hc hQ using fun i : Sector L M =>
    op_coeff hz ((Fintype.card_coe i.val).trans i.property) (v i) θ (I*t) p q (τ i)
  have hn : Limit.s z (I*t) ≠ 0 := nonzero hz he
  have h₁ := ratio_field hz' hn hp
  have h₂ := ratio_field hz' hn hq
  refine ⟨B,τ,c,hz,hz',hθ,?_,?_⟩
  · intro i
    simp only [transfer,equation,Bool.false_eq_true,ite_false,h₁,h₂]
    refine ⟨fun u => ?_,hc i,op_solve hz (hf i).2 (hQ i)⟩
    rw [hB,SiteAdjoint.Scale.op_scale hz,Limit.length_sites hl hall,smul_mulVec,
      unit_eigen ((hf i).1 _),smul_smul]
  simp only [Bool.false_eq_true,ite_false,h₁,h₂]
  exact ⟨w,⟨he,hg,hi,hcross,hr⟩,fun i => ⟨hB i,hQ i⟩⟩

#print axioms periodic
#print axioms open_chain
end XXZ.Annals55.BetheFrame

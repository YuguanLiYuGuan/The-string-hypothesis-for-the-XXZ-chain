import ProofSeparateABA
import ProofSiteAdjointScale

/-! The actual normalized Bethe frame is orthonormal on the physical
locus with simple joint spectrum, also for every nonzero real or purely
imaginary scale. We use adjoint closure of the full transfer family,
so there is no need to restrict the spectral parameter to a line. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Matrix Complex WithLp
open AnnalsGibbs.Q AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped ComplexConjugate InnerProductSpace ComplexOrder
set_option maxHeartbeats 650000

variable {J : Type} [Fintype J]

def unitVector (v : J → ℂ) : EuclideanSpace ℂ J :=
  (‖toLp 2 v‖ : ℂ)⁻¹ • toLp 2 v

theorem orthogonal_of_adjoint {T : ℂ → Matrix J J ℂ} {f : J → ℂ → ℂ}
    {w : J → J → ℂ} (ha : ∀ u, ∃ v c : ℂ, (T u)ᴴ = c • T v)
    (hw : ∀ i, w i ≠ 0) (hf : Function.Injective f)
    (he : ∀ i u, T u *ᵥ w i = f i u • w i) :
    Orthonormal ℂ (fun i => unitVector (w i)) := by
  refine ⟨fun i => ?_,?_⟩
  · have hn : (toLp 2 (w i) : EuclideanSpace ℂ J) ≠ 0 :=
      fun h => hw i (congrArg WithLp.ofLp h)
    exact norm_smul_inv_norm (𝕜 := ℂ) hn
  intro i j hij
  obtain ⟨u,hu⟩ := Function.ne_iff.mp (hf.ne hij)
  obtain ⟨v,c,hc⟩ := ha u
  have h (k : J) : star (f k u) * (star (w k) ⬝ᵥ w j) =
      (c * f j v) * (star (w k) ⬝ᵥ w j) := by
    change star (f k u) • (star (w k) ⬝ᵥ w j) =
      (c * f j v) • (star (w k) ⬝ᵥ w j)
    rw [← smul_dotProduct,← star_smul,← he,star_mulVec,← dotProduct_mulVec,
      hc,smul_mulVec,he,smul_smul,dotProduct_smul]
  have h₁ := mul_right_cancel₀ (fun hz => hw j (dotProduct_star_self_eq_zero.mp hz)) (h j)
  have h₂ : star (w i) ⬝ᵥ w j = 0 := by
    by_contra hn
    exact hu (star_injective ((mul_right_cancel₀ hn (h i)).trans h₁.symm))
  change ⟪unitVector (w i),unitVector (w j)⟫_ℂ = 0
  unfold unitVector
  rw [inner_smul_left,inner_smul_right,
    EuclideanSpace.inner_toLp_toLp,dotProduct_comm,h₂,mul_zero,mul_zero]

theorem orthogonal_scaled {T H : ℂ → Matrix J J ℂ} {f : J → ℂ → ℂ}
    {w : J → J → ℂ} {d z : ℂ}
    (hd : d ≠ 0) (hz : z ≠ 0) (hs : ∀ u, T u = d • H (z*u))
    (ha : ∀ u, ∃ v c : ℂ, (T u)ᴴ = c • T v)
    (hw : ∀ i, w i ≠ 0) (hf : Function.Injective f)
    (he : ∀ i u, H u *ᵥ w i = f i u • w i) :
    Orthonormal ℂ (fun i => unitVector (w i)) := by
  refine orthogonal_of_adjoint (f:=fun i u => d * f i (z*u)) ha hw ?_ ?_
  · intro i j h
    apply hf
    funext u
    have hv := mul_left_cancel₀ hd (congrFun h (u/z))
    simpa only [mul_div_cancel₀ _ hz] using hv
  intro i u
  rw [hs,smul_mulVec,he,smul_smul]

variable {L M : ℕ} {l : List (Fin L)} {z p q : ℂ} {θ : Fin L → ℂ}

theorem periodic_orthonormal (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    (a φ : ℝ) (he : sinh (z * (I*a)) ≠ 0)
    (hM : M ≤ L) (hg : PerGood L M (z * (I*a)) (twist φ))
    (v : Roots L M) (hv : ∀ s, PerRegular l (z * (I*a)) (z • θ) (twist φ) s (v s))
    (hs : Function.Injective fun s => table perY (v s)) :
    Orthonormal ℂ (fun s => unitVector (perVector l (z * (I*a)) (z • θ) s (v s))) := by
  obtain ⟨f,hf,ht⟩ := periodic_distinct hl hall he hM hg v hv hs
  refine orthogonal_scaled (pow_ne_zero _ (inv_ne_zero hz)) hz
    (SiteAdjoint.Scale.per_scale hz M l (I*a) θ (twist φ)) ?_
    (fun s => (hv s).2.2) hf (fun s => (ht s).1)
  intro u
  refine ⟨conj u - I*a,(twist φ)⁻¹,?_⟩
  simpa using SiteAdjoint.Scale.per_adjoint M hl hz' hθ a φ (conj u - I*a)

theorem open_orthonormal (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    (a : ℝ) (hp : conj p = -p) (hq : conj q = -q) (he : sinh (z * (I*a)) ≠ 0)
    (hM : M ≤ L) (hg : OpGood L M (z * (I*a)) (p*z⁻¹) (q*z⁻¹))
    (v : Roots L M) (hv : ∀ s, OpRegular l (z * (I*a)) (z • θ) (p*z⁻¹) (q*z⁻¹) s (v s))
    (hs : Function.Injective fun s => table (opY (z * (I*a))) (v s)) :
    Orthonormal ℂ (fun s => unitVector (opVector l (z * (I*a)) (z • θ) (q*z⁻¹) s (v s))) := by
  obtain ⟨f,hf,ht⟩ := open_distinct hl hall he hM hg v hv hs
  refine orthogonal_scaled (pow_ne_zero _ (inv_ne_zero hz)) hz
    (SiteAdjoint.Scale.op_scale hz M l (I*a) θ p q) ?_
    (fun s => (hv s).2.2.2.2) hf (fun s => (ht s).1)
  intro u
  refine ⟨-conj u,1,?_⟩
  rw [one_smul]
  exact SiteAdjoint.Scale.op_adjoint M l hz' hθ (by simp) hp hq u

#print axioms orthogonal_scaled
#print axioms periodic_orthonormal
#print axioms open_orthonormal
end XXZ.Annals55.Separate

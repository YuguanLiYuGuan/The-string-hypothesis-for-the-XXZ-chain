import XXZ.FcMapDegree
import XXZ.FcPhysical
import XXZ.FcSites
import XXZ.FcPairingPhysical

/-! Passage from generic shifts to the homogeneous free-end sector.
The finite map, multiplicity-free generic lower bound, exceptional-set
projection, choice of shifts and both descending recurrences are proved.
The hypotheses below concern the physical transfer matrices. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open Step33 FcWronskian

structure FcDescent (n : ℕ) (η : ℝ) where
  A : (Index n → ℂ) → FcParameter → FcMat n
  diff : ∀ᶠ y in 𝓝 (0 : Index n → ℂ), ∀ u, DifferentiableAt ℂ (fun a => A a u) y
  homogeneous : ∀ u, A 0 u = Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u.val
  frame : ∀ᶠ θ in 𝓝 (0 : Fin (2*n) → ℂ), ∃ S : FcMat n, IsUnit S ∧
    ∀ u, A (fcSiteCoordinates n θ) u * S =
      S * Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val

def FcPhysical (n : ℕ) (η : ℝ) : Prop :=
  ∃ p : MvPolynomial (Index n) ℂ, p ≠ 0 ∧
    ∀ᶠ θ in 𝓝 (0 : Fin (2*n) → ℂ), ∀ x : Index n → ℂ,
      mapCoeff n (Complex.cosh η) x = fcSiteCoordinates n θ →
      MvPolynomial.eval x p ≠ 0 →
      ∃ τ : FcParameter → ℂ,
        (∀ u : FcParameter, τ u * betheDenominator n x η u.val =
          betheNumerator n x η u.val) ∧
        ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ u : FcParameter,
          Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ v = τ u • v

namespace FcDescent
variable {n : ℕ} {η : ℝ} (A : FcDescent n η)

include A in
theorem sites (hη : 0 < η) (h : FcPhysical n η) :
    ∃ H : SiteData n η, H.transferIdentity := by
  classical
  obtain ⟨p,hp,hw⟩ := h
  obtain ⟨b,hb,hsol⟩ := regular_solutions n hη hp
  obtain ⟨U,hU,hgood⟩ := eventually_iff_exists_mem.mp (A.frame.and hw)
  let good := {y : Index n → ℂ | fcSiteShifts n y ∈ U ∧ MvPolynomial.eval y b ≠ 0}
  have hw' (y : Index n → ℂ) (hy : y ∈ good) (x : Index n → ℂ)
      (hx : mapCoeff n (Complex.cosh η) x = y) :=
    (hgood _ hy.1).2 x (hx.trans (fcSiteCoordinates_shifts _ _).symm) ((hsol y hy.2).2 x hx)
  have ht (y x : Index n → ℂ) : ∃ τ : FcParameter → ℂ,
      y ∈ good → mapCoeff n (Complex.cosh η) x = y →
      (∀ u : FcParameter, τ u * betheDenominator n x η u.val =
        betheNumerator n x η u.val) ∧
      ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ u : FcParameter,
        Bethe.inhomogeneousSectorTransfer (2*n) n η (fcSiteShifts n y) u.val *ᵥ v = τ u • v := by
    by_cases hxy : y ∈ good ∧ mapCoeff n (Complex.cosh η) x = y
    · obtain ⟨τ,hτ⟩ := hw' y hxy.1 x hxy.2
      exact ⟨τ,fun _ _ => hτ⟩
    exact ⟨0,fun hy hx => False.elim (hxy ⟨hy,hx⟩)⟩
  choose τ hτ using ht
  let e : Word n ≃ Fin ((2*n).choose n) := Fintype.equivFinOfCardEq (sector_card _ _)
  have hf : ∀ y ∈ good, ∃ w : Word n → Index n → ℂ, Function.Injective w ∧
      ∀ i, mapCoeff n (Complex.cosh η) (w i) = y := by
    intro y hy
    obtain ⟨w,hw,he⟩ := (hsol y hy.2).1
    exact ⟨w ∘ e,hw.comp e.injective,fun i => he (e i)⟩
  have frame : ∀ y ∈ good, ∃ S : FcMat n, IsUnit S ∧
      ∀ u, A.A y u * S = S * Bethe.inhomogeneousSectorTransfer (2*n) n η
        (fcSiteShifts n y) u.val := by
    intro y hy
    have h := (hgood _ hy.1).1
    rwa [fcSiteCoordinates_shifts] at h
  refine ⟨⟨good,fcSiteShifts_closure_mem_nhds hb hU,fcSiteShifts n,
    fun y _ => fcSiteCoordinates_shifts n y,hf,A.A,A.diff,A.homogeneous,frame,τ,?_⟩,?_⟩
  · exact fun y hy x hx => (hτ y x hy (hx.trans (fcSiteCoordinates_shifts n y))).2
  · exact fun a => (hτ _ _ a.property.1 a.property.2).1

include A in
theorem fullRank (hη : 0 < η) (h : FcPhysical n η) : FullRank n := by
  obtain ⟨H,hH⟩ := A.sites hη h
  exact H.fullRank_of_transfer hη hH

end FcDescent
end XXZ.Step37

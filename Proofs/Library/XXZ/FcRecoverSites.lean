import XXZ.FcGenericPhysical
import XXZ.FcSiteAnalyticDense

/-! Simultaneous recovery on the space of shifts. Unlike an inverse choice
of the roots of a site polynomial this parametrization has no singularity
at coincident sites. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open FcWronskian Step33

abbrev FcSite (n : ℕ) := Fin (2*n) → ℂ
abbrev FcRead (n : ℕ) := Index n → FcExpr (Index n ⊕ FcParameter)
def fcInput (n : ℕ) (η : ℝ) (θ : FcSite n) : Index n ⊕ FcParameter → FcMat n :=
  Sum.elim (fun i => fcSiteCoordinates n θ i • 1)
    (fun u => Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val)
def fcRead (n : ℕ) (η : ℝ) (p : FcRead n) (θ : FcSite n) (j : Index n) :=
  (p j).matrix (fcInput n η θ)
def fcReadGood (n : ℕ) (η : ℝ) (p : FcRead n) (θ : FcSite n) : Prop :=
  fcSiteCoordinates n θ ∈
    fcRegular (mapCoeff n (Complex.cosh η)) (fun _ => fcRead n η p θ)

def fcReadEigen (n : ℕ) (η : ℝ) (p : FcRead n) (θ : FcSite n) : Prop :=
  ∃ (v : Word n → Word n → ℂ) (w : Word n → Index n → ℂ) (τ : Word n → FcParameter → ℂ),
    (∀ i, v i ≠ 0) ∧ Function.Injective w ∧
    (∀ i, mapCoeff n (Complex.cosh η) (w i) = fcSiteCoordinates n θ) ∧
    (∀ i, ∀ u : FcParameter, τ i u * betheDenominator n (w i) η u.val =
      betheNumerator n (w i) η u.val) ∧
    (∀ i, ∀ u : FcParameter, Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ v i =
      τ i u • v i) ∧
    ∀ i j, fcRead n η p θ j *ᵥ v i = w i j • v i

theorem fc_read_eigen_at_sites {n : ℕ} {η : ℝ} (hη : 0 < η) (h : FcPhysical n η) :
    ∃ p : FcRead n, closure {θ | fcReadEigen n η p θ} ∈ 𝓝 0 := by
  classical
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨U,hU,hs⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨b,hb,hsol⟩ := regular_solutions n hη ha
  let T := {z : FcSite n × (Index n → ℂ) // z.1 ∈ U ∧
      MvPolynomial.eval (fcSiteCoordinates n z.1) b ≠ 0 ∧
      mapCoeff n (Complex.cosh η) z.2 = fcSiteCoordinates n z.1}
  let θ : T → FcSite n := fun z => z.val.1
  let x : T → Index n → ℂ := fun z => z.val.2
  let y : T → Index n → ℂ := fun z => fcSiteCoordinates n (θ z)
  have he (z : T) : mapCoeff n (Complex.cosh η) (x z) = y z := z.property.2.2
  choose τ ht hv using fun z : T => hs _ z.property.1 (x z) (he z)
    ((hsol _ z.property.2.1).2 (x z) (he z))
  have hft := HasFiniteSpan.eigenvalue
    (fun u z => Bethe.inhomogeneousSectorTransfer (2*n) n η (θ z) u.val)
    (fun u z => τ z u) (HasFiniteSpan.entry η θ) hv
  have hrec : FcRecursions η (fun z => Sum.elim (y z) (τ z)) x := by
    refine ⟨transfer_compare hη he hft ht,fun j => ⟨tExpr (Complex.cosh η) j,?_⟩⟩
    intro z
    rw [tExpr_eval _ _ _ _ _ (he z)]
    have hh := reduce_trunc (Complex.cosh η) n (remainderT j (x z)) j
      (remainderT_high j (x z))
    rw [remainderT_at] at hh
    exact divided_pivot j hη _ _ _ hh (reduce_head _ n 1 _)
  obtain ⟨p,hp⟩ := fc_recover hη hrec
  refine ⟨p,?_⟩
  have hm : ∀ φ ∈ U, MvPolynomial.eval (fcSiteCoordinates n φ) b ≠ 0 →
      fcReadEigen n η p φ := by
    intro φ hφ hb'
    obtain ⟨w,hw,hw'⟩ := (hsol _ hb').1
    let e : Word n ≃ Fin ((2*n).choose n) := Fintype.equivFinOfCardEq (sector_card _ _)
    let z : Word n → T := fun i => ⟨(φ,w (e i)),hφ,hb',hw' _⟩
    choose v hn hve using fun i => hv (z i)
    refine ⟨v,w ∘ e,τ ∘ z,hn,hw.comp e.injective,fun i => hw' _,fun i => ht (z i),hve,?_⟩
    intro i j
    have ht' (k) : fcInput n η φ k *ᵥ v i = Sum.elim (y (z i)) (τ (z i)) k • v i := by
      cases k with
      | inl l => simp [fcInput,y,θ,z,smul_mulVec]
      | inr u => exact hve i u
    have he' := ((p j).eigen (l := 0) (by intro; simp) ht').2
    rw [hp] at he'
    exact he'
  have hden := fcSiteCoordinates_dense hb
  filter_upwards [interior_mem_nhds.mpr hU] with φ hφ
  refine mem_closure_iff.mpr fun W hW hφW => ?_
  obtain ⟨q,⟨hq,hq'⟩,hb'⟩ := hden.inter_open_nonempty (W ∩ interior U)
    (hW.inter isOpen_interior) ⟨φ,hφW,hφ⟩
  exact ⟨q,hq,hm q (interior_subset hq') hb'⟩

theorem fc_recover_at_sites {n : ℕ} {η : ℝ} (hη : 0 < η) (h : FcPhysical n η) :
    ∃ p : FcRead n, closure {θ | fcReadGood n η p θ} ∈ 𝓝 0 := by
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hη h
  refine ⟨p,Filter.mem_of_superset hp (closure_mono ?_)⟩
  rintro θ ⟨v,w,τ,hv,hw,hs,_,_,he⟩
  exact ⟨v,w,hv,hw,hs,he⟩

end XXZ.Step37

import XXZ.Paper93BHSFill
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Varying η with the spectral parameter fixed gives a finite-dimensional
space of entire functions of the ordered sites. Evaluations on any open
set of sites therefore suffice to recover an arbitrary coordinate. -/
noncomputable section
open Complex Filter Set
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS
open Step33 Step37 Step37.FcWronskian Step61.Site Bethe

variable {n : ℕ} {I : Type} [DecidableEq I] {E : Type}

private theorem divisor (v : E → ℂ) :
    HasFiniteSpan (fun (z : ℂ) x => sinh (v x) / sinh z) := by
  simp only [div_eq_inv_mul]
  exact HasFiniteSpan.separated _ _

private theorem vertex (i j : I) (v : E → ℂ) (w : ℂ → E → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun z θ => w z θ x)) (x : I → Bool) :
    HasFiniteSpan (fun z θ => localR i j z (v θ) (w z θ) x) := by
  by_cases h : x i = x j
  · simp only [localR,ite_eq_left h]
    have hv : HasFiniteSpan (fun z θ => sinh (v θ + z) / sinh z) := by
      have he : (fun (z : ℂ) θ => sinh (v θ + z) / sinh z) =
          fun z θ => (cosh z / sinh z) * sinh (v θ) + (sinh z / sinh z) * cosh (v θ) := by
        funext z θ
        rw [sinh_add]
        ring
      rw [he]
      exact (HasFiniteSpan.separated _ _).add (HasFiniteSpan.separated _ _)
    exact hv.mul (hw x)
  simp only [localR,ite_eq_right h,swapSpin]
  exact ((divisor v).mul (hw x)).add (hw _)

private theorem row (i : I) (δ : E → I → ℂ) (bs : List I)
    (u : ℂ) (w : ℂ → E → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun z θ => w z θ x)) (x : I → Bool) :
    HasFiniteSpan (fun z θ => inhomogeneousSpinRow i z (δ θ) bs u (w z θ) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let v := fun z θ => localR i j z (u + δ θ j) (w z θ)
    have hv := vertex i j (fun θ => u + δ θ j) w hw
    exact vertex i j (fun θ => u - δ θ j)
      (fun z θ => inhomogeneousSpinRow i z (δ θ) bs u (v z θ)) (ih v hv) x

theorem transfer_span (n : ℕ) (u : ℂ) (s t : Word n) :
    HasFiniteSpan (fun z θ => inhomogeneousSectorTransfer (2*n) n z θ u s t) := by
  have h (b : Bool) := row none (fun θ : FcSite n => Option.elim' 0 θ)
    ((List.ofFn (id : Fin (2*n) → Fin (2*n))).map some) u
    (fun _ _ => auxKet b (basisAmplitude t)) (fun _ => HasFiniteSpan.fixed _)
    (addAux b (sectorBits s))
  exact (h false).add (h true)

theorem applied_span (q : FcExpr (Step61.Site.Symbol n)) (s t : Word n) :
    HasFiniteSpan (fun z θ => applied q z θ s t) := by
  induction q generalizing s t with
  | const c => exact HasFiniteSpan.fixed (fun _ => (c • (1:FcMat n)) s t)
  | var k =>
    rcases k with f|i|u
    · exact HasFiniteSpan.separated f.val (fun _ => (1:FcMat n) s t)
    · exact HasFiniteSpan.fixed (fun θ => (fcSiteCoordinates n θ i • (1:FcMat n)) s t)
    exact transfer_span n u s t
  | add p q hp hq => exact (hp s t).add (hq s t)
  | mul p q hp hq =>
    change HasFiniteSpan (fun z θ => (applied p z θ * applied q z θ) s t)
    simp only [Matrix.mul_apply]
    exact HasFiniteSpan.sum Finset.univ
      (fun k z θ => applied p z θ s k * applied q z θ k t)
      (fun k => (hp s k).mul (hq k t))

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E → ℂ} {α : ℂ}

theorem span_entire (ha : ∀ z, AnalyticOnNhd ℂ (F z) Set.univ)
    {g : E → ℂ} (hg : g ∈ Submodule.span ℂ (Set.range F)) :
    AnalyticOnNhd ℂ g Set.univ := by
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z,rfl⟩ := hv
    exact ha z
  | zero => exact fun _ _ => analyticAt_const
  | add u v _ _ hu hv => exact fun x hx => (hu x hx).add (hv x hx)
  | smul c v _ hv => exact fun x hx => analyticAt_const.mul (hv x hx)

theorem coordinate {V : Submodule ℂ (E → ℂ)} [FiniteDimensional ℂ V]
    (ha : ∀ v : V, AnalyticOnNhd ℂ v.val Set.univ)
    (y : ℂ → V) {T : Set E} (hT : T ∈ 𝓝 0)
    (ht : ∀ θ ∈ T, ∃ g : ℂ → ℂ, AnalyticAt ℂ g α ∧
      (fun z => (y z).val θ) =ᶠ[𝓝[≠] α] g)
    (l : V →ₗ[ℂ] ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g α ∧ (fun z => l (y z)) =ᶠ[𝓝[≠] α] g := by
  let ev (θ : T) : V →ₗ[ℂ] ℂ := (LinearMap.proj θ.val).comp V.subtype
  have hl : l ∈ Submodule.span ℂ (Set.range ev) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hz : v.val =ᶠ[𝓝 0] 0 := by
      filter_upwards [hT] with θ hθ
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv ⟨θ,hθ⟩)
    have he : v = 0 := Subtype.ext ((ha v).eq_of_eventuallyEq analyticOnNhd_const hz)
    rw [he]
    exact Submodule.zero_mem _
  induction hl using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨θ,rfl⟩ := hv
    exact ht θ θ.property
  | zero => exact ⟨fun _ => 0,analyticAt_const,EventuallyEq.rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨g,hg,eg⟩ := hu
    obtain ⟨h,hh,eh⟩ := hv
    exact ⟨_,hg.add hh,eg.add eh⟩
  | smul c v _ hv =>
    obtain ⟨g,hg,eg⟩ := hv
    refine ⟨fun z => c * g z,analyticAt_const.mul hg,?_⟩
    exact eg.mono (fun _ h => congrArg (c * ·) h)

end XXZ.Paper93B.HS
end

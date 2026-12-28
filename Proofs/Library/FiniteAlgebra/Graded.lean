import XXZ.PhaseThreeResidueSpan
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The coefficient of the Hilbert series of a weighted homogeneous
quotient is the dimension of the image of the homogeneous piece. -/
open MvPolynomial Module Submodule
noncomputable section
namespace XXZ.Step37.WeightedMap.Graded
variable {σ : Type}
local notation "A" => MvPolynomial σ ℂ

theorem image_formula {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] (u : Submodule ℂ U) [FiniteDimensional ℂ u]
    (T : U →ₗ[ℂ] V) :
    finrank ℂ (u.map T) + finrank ℂ ↥(u ⊓ LinearMap.ker T) = finrank ℂ u := by
  have he := (T.comp u.subtype).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (T.comp u.subtype) =
      comap u.subtype (u ⊓ LinearMap.ker T) := by
    ext x
    simp [mem_comap]
  rw [LinearMap.range_comp,range_subtype,hk,
    (comapSubtypeEquivOfLe (show u ⊓ LinearMap.ker T ≤ u from inf_le_left)).finrank_eq] at he
  exact he

def pieceAt (w : σ → ℕ) (I : Ideal (A)) (m : ℕ) :=
  (weightedHomogeneousSubmodule ℂ w m).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

theorem pieceAt_mem {w : σ → ℕ} {I : Ideal (A)} {m : ℕ} {a : (A) ⧸ I} :
    a ∈ pieceAt w I m ↔ ∃ p, IsWeightedHomogeneous w p m ∧ Ideal.Quotient.mk I p = a :=
  Iff.rfl

theorem pieceAt_finite [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    (I : Ideal (A)) (m : ℕ) : FiniteDimensional ℂ (pieceAt w I m) := by
  have hb := (weightedHomogeneousSubmodule_fg ℂ w (fun i => (hw i).ne') m)
  exact Module.Finite.iff_fg.mpr (hb.map _)

def series (w : σ → ℕ) (I : Ideal (A)) : PowerSeries ℤ :=
  PowerSeries.mk (fun m => (finrank ℂ (pieceAt w I m) : ℤ))

def Closed (w : σ → ℕ) (I : Ideal (A)) : Prop :=
  ∀ p ∈ I, ∀ k, weightedHomogeneousComponent w k p ∈ I

theorem closed_bot (w : σ → ℕ) : Closed w ⊥ := by
  intro p hp m
  rw [Ideal.mem_bot] at hp
  simp [hp]

theorem decompose {w : σ → ℕ} {I : Ideal (A)} (hi : Closed w I) {q : A} {n : ℕ}
    (hq : IsWeightedHomogeneous w q n) {p : A} (hp : p ∈ I ⊔ Ideal.span {q}) (m : ℕ) :
    if n ≤ m then ∃ a, IsWeightedHomogeneous w a (m-n) ∧
      weightedHomogeneousComponent w m p - q*a ∈ I
    else weightedHomogeneousComponent w m p ∈ I := by
  obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ht
  rw [map_add,mul_comm q]
  split
  next h =>
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hq h]
    refine ⟨weightedHomogeneousComponent w (m-n) b,weightedHomogeneousComponent_isWeightedHomogeneous _ _,?_⟩
    rw [mul_comm q,add_sub_cancel_right]
    exact hi v hv m
  next h =>
    rw [component_mul_high hq b (lt_of_not_ge h),add_zero]
    exact hi v hv m

theorem Closed.next {w : σ → ℕ} {I : Ideal (A)} (hi : Closed w I) {q : A} {n : ℕ}
    (hq : IsWeightedHomogeneous w q n) : Closed w (I ⊔ Ideal.span {q}) := by
  intro p hp m
  have hh := decompose hi hq hp m
  split at hh
  · obtain ⟨a,_,ha⟩ := hh
    exact Submodule.mem_sup.mpr ⟨_,ha,q*a,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,
      sub_add_cancel _ _⟩
  exact (show I ≤ I ⊔ Ideal.span {q} from le_sup_left) hh

end XXZ.Step37.WeightedMap.Graded

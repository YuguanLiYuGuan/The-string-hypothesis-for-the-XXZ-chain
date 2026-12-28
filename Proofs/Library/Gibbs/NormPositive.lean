import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Connected.Clopen

/-! The weight in the change of basis may be transported over a
preconnected space of invertible Hermitian matrices. Local positivity
is tested in coordinates in which the reference weight is the identity.
The matrix order, continuous functional calculus and closed cone are from
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0. -/
noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
namespace XXZ.AnnalsGibbs.Product.PassNorm

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- The inverse of the positive square root changes A to the identity. -/
theorem normalize_posDef (h : A.PosDef) : ∃ C : Matrix I I ℂ, IsUnit C ∧ C * A * Cᴴ = 1 := by
  have hu := (CFC.isUnit_sqrt_iff A h.posSemidef.nonneg).mpr h.isUnit
  let C := (↑(hu.unit⁻¹) : Matrix I I ℂ)
  have hc : C * CFC.sqrt A = 1 := hu.unit.inv_mul
  have hs : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hd : CFC.sqrt A * Cᴴ = 1 := by
    simpa only [conjTranspose_mul,hs,conjTranspose_one] using congrArg Matrix.conjTranspose hc
  refine ⟨C,(hu.unit⁻¹).isUnit,?_⟩
  calc C * A * Cᴴ = C * (CFC.sqrt A * CFC.sqrt A) * Cᴴ := by
        rw [CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg]
    _ = 1 := by rw [← Matrix.mul_assoc,hc,Matrix.one_mul,hd]

theorem posSemidef_near_one (h : A.IsHermitian) (hn : ‖1 - A‖ < 1) : A.PosSemidef := by
  rcases isEmpty_or_nonempty I with hI|hI
  · rw [Subsingleton.elim A 0]
    exact .zero
  have he : IsSelfAdjoint (1 - A) := (isHermitian_one.sub h).isSelfAdjoint
  have hl : 1 - A ≤ 1 := by
    apply CFC.le_one (R := ℝ) _ he
    intro t ht
    exact (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hn.le)
  exact ((sub_le_self_iff _).mp hl).posSemidef

variable {X : Type} [TopologicalSpace X] {T : X → Matrix I I ℂ} {x₀ : X}

theorem eventually_posSemidef (hc : ContinuousAt T x₀) (hh : ∀ x, (T x).IsHermitian)
    (h : (T x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (T x).PosSemidef := by
  obtain ⟨C,hu,he⟩ := normalize_posDef h
  have hn : ContinuousAt (fun x => ‖1 - C * T x * Cᴴ‖) x₀ :=
    (continuousAt_const.sub ((continuousAt_const.mul hc).mul continuousAt_const)).norm
  have ha : ‖1 - C * T x₀ * Cᴴ‖ < 1 := by simp [he]
  filter_upwards [hn.eventually (gt_mem_nhds ha)] with x hx
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu).mp
    (posSemidef_near_one (isHermitian_mul_mul_conjTranspose C (hh x)) hx)

theorem posDef_of_preconnected [PreconnectedSpace X] (hc : Continuous T)
    (hu : ∀ x, IsUnit (T x)) (hh : ∀ x, (T x).IsHermitian) (h : (T x₀).PosDef) :
    ∀ x, (T x).PosDef := by
  let s := {x | (T x).PosSemidef}
  have hs : IsClopen s := by
    refine ⟨isClosed_setOfPred_posSemidef.preimage hc,isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    have hx' : (T x).PosSemidef := hx
    exact eventually_posSemidef hc.continuousAt hh (hx'.posDef_iff_isUnit.mpr (hu x))
  have he := hs.eq_univ ⟨x₀,h.posSemidef⟩
  intro x
  have hx : (T x).PosSemidef := show x ∈ s by rw [he]; exact Set.mem_univ _
  exact hx.posDef_iff_isUnit.mpr (hu x)

theorem posDef_on_preconnected {U : Set X} (hU : IsPreconnected U) (hc : ContinuousOn T U)
    (hu : ∀ x ∈ U, IsUnit (T x)) (hh : ∀ x ∈ U, (T x).IsHermitian)
    (hx : x₀ ∈ U) (h : (T x₀).PosDef) : ∀ x ∈ U, (T x).PosDef := by
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  exact fun x hxs => posDef_of_preconnected (T := fun z : U => T z) (x₀ := ⟨x₀,hx⟩)
    (continuousOn_iff_continuous_domRestrict.mp hc) (fun z => hu z z.property)
    (fun z => hh z z.property) h ⟨x,hxs⟩

#print axioms normalize_posDef
#print axioms posSemidef_near_one
#print axioms eventually_posSemidef
#print axioms posDef_of_preconnected
#print axioms posDef_on_preconnected
end XXZ.AnnalsGibbs.Product.PassNorm

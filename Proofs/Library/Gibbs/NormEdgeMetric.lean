import AnnalsGibbs.NormEdge
import AnnalsGibbs.NormUniform
import AnnalsGibbs.ProductStrict

/-! At D=s the final sine may vanish. Only the interior weights are needed.
Approximation is on the parameter of the local matrices, before any
estimate in the length of a word. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}
open Filter Line Step61.Site.Fusion.Spin.Exchange
open scoped Topology ComplexOrder MatrixOrder
variable {b : Bool} {a t x : ℝ} {X : Type} [TopologicalSpace X] {α u y : X → ℝ}
namespace Admissible

theorem bal (h : Admissible m b a t) :
    Balance m (anisotropy a) (parity b) (density m b a) :=
  Recovery.interior_balance h.positive

theorem positive_weight (h : Admissible m b a t) (k : ℕ) (hk : k ≤ m) :
    0 < density m b a k := h.bal.positive k hk

theorem den_cont (ha : Continuous α) (h : ∀ z, Admissible m b (α z) (y z))
    (k : ℕ) (hk : k ≤ m) : Continuous (fun z => density m b (α z) k) := by
  induction k with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [density]
    apply (ih (by omega)).mul
    apply Continuous.div
    · exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul ha))).mul
        (Real.continuous_sin.comp (continuous_const.mul ha))
    · exact (Real.continuous_sin.comp (continuous_const.mul ha)).pow 2
    intro z
    refine pow_ne_zero 2 (show Real.sin ((j+1:ℝ)*α z) ≠ 0 from ?_)
    intro he
    have hh := (h z).positive j (by omega)
    simp [he] at hh

theorem nearby (h : Admissible m b a t) :
    ∃ᶠ z in 𝓝 (⟨a,h⟩ : {s : ℝ // Admissible m b s t}), Valid m b z.val t := by
  let s := {u : ℝ | Admissible m b u t}
  have he : ∃ᶠ z in 𝓝[s] a, Valid m b z t :=
    frequently_nhdsWithin_iff.mpr (h.approx.mono fun z hz => ⟨hz,h.size,hz.positive,hz.shifted⟩)
  rwa [nhdsWithin_eq_map_subtype_coe (show a ∈ s from h),frequently_map] at he

theorem T_cont (ha : Continuous α) (hy : Continuous y)
    (h : ∀ z, Admissible m b (α z) (y z)) : Continuous (fun z => T m b (α z) (y z)) := by
  have hr := rad_cont m ha hy
  have hv := hr.matrix_elem (0,0) (0,0)
  refine (hv.inv₀ (fun z => vacuum_nonzero ((h z).rad_unit))).smul (hr.mul ?_)
  apply continuous_matrix
  intro i j
  by_cases e : i.swap = j
  · have hw (k : Fin (m+1)) : Continuous (fun z => (density m b (α z) k.val : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp (den_cont ha h k.val (by omega))).inv₀
        (fun z => Complex.ofReal_ne_zero.mpr (positive_weight (h z) _ (by omega)).ne')
    simp only [flipD,Matrix.of_apply,e,ite_true]
    exact (hw i.1).mul (hw i.2)
  simp only [flipD,Matrix.of_apply,e,ite_false]
  exact continuous_const

theorem T_unit (h : Admissible m b a t) : IsUnit (T m b a t) := by
  have hu := h.rad_unit
  have hn := vacuum_nonzero hu
  have hf : IsUnit (flipD m (density m b a)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro f g e
    funext i
    have he := congrFun e i.swap
    have hp (k : Fin (m+1)) : (density m b a k.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (positive_weight h _ (by omega)).ne'
    simp only [Matrix.mulVec,dotProduct,flipD,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,mem_univ,ite_true,Prod.swap_swap] at he
    exact mul_left_cancel₀ (show weight (density m b a) i.swap ≠ 0 from
      mul_ne_zero (inv_ne_zero (hp _)) (inv_ne_zero (hp _))) he
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g e
  rw [T,Matrix.smul_mulVec,Matrix.smul_mulVec] at e
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (hu.mul hf))
    (smul_right_injective _ (inv_ne_zero hn) e)

theorem T_pos (h : Admissible m b a t) : (T m b a t).PosDef := by
  let Z := {s : ℝ // Admissible m b s t}
  have hc : Continuous (fun z : Z => T m b z.val t) :=
    T_cont continuous_subtype_val continuous_const (fun z => z.property)
  have hf : ∃ᶠ z in 𝓝 (⟨a,h⟩ : Z), (T m b z.val t).PosSemidef :=
    h.nearby.mono fun z hz => (PassNorm.T_pos hz).posSemidef
  have hl : Tendsto (fun z : Z => T m b z.val t) (𝓝 (⟨a,h⟩ : Z)) (𝓝 (T m b a t)) :=
    hc.tendsto ⟨a,h⟩
  have he : (T m b a t).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_frequently_of_tendsto (f:=fun z : Z => T m b z.val t) hf hl
  exact he.posDef_iff_isUnit.mpr h.T_unit

#print axioms nearby
#print axioms T_pos
end Admissible
end XXZ.AnnalsGibbs.Product.PassNorm
end

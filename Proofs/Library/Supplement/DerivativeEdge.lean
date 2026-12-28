import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNSplit

set_option maxHeartbeats 950000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

variable {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {D : ℕ}

/-- Bounds for the prefactor of the two edges, with the end fields
varying in a compact interval. -/
theorem edge_bound (β : ℝ) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    {Q₀ : ℂ → ℂ} (G : MidGeo s c t φ ε E Q₀) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ offLines T E) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ ζ ∈ K,
      ‖c0D (ends false a g) s c t φ D ζ‖ ≤ C ∧
      ‖(c0D (ends false a g) s c t φ D ζ)⁻¹‖ ≤ C := by
  have hη := G.sym.s_im (show conj ((t:ℂ)*Complex.I) = -(t*Complex.I) by
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I]; ring)
  let W := K × (Set.Icc (-β) β) × (Set.Icc (-β) β)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let a : W → ℝ := fun p => p.2.1
  let g : W → ℝ := fun p => p.2.2
  let v : W → ℂ := fun p => shiftD t φ D p.1
  have ha : Continuous a := by unfold a W; fun_prop
  have hg : Continuous g := by unfold g W; fun_prop
  have hv : Continuous v := by unfold v W shiftD; fun_prop
  have hvU : ∀ p, (v p).re ∉ E := fun p => by
    unfold v
    rw [shiftD_re]
    exact (hKU p.1.2).2
  let u (j : ℕ) := fun p => v p/2+j*(t*Complex.I)
  have hu (j : ℕ) : Continuous (u j) := by unfold u; fun_prop
  have hB {y : W → ℂ} (hy : Continuous y) : Continuous fun p =>
      BEnd s c (t*Complex.I) (a p) (g p) (y p) := by
    have hs' := hs.continuous
    have hc' := hc.continuous
    unfold BEnd bEnd
    fun_prop
  have hb (p : W) (j : ℕ) : BEnd s c (t*Complex.I) (a p) (g p) (-(u j p)) ≠ 0 :=
    mul_ne_zero (Har.bEnd_ne hη _ (G.reg (v p) (hvU p) j).2.1)
      (Har.bEnd_ne hη _ (G.reg (v p) (hvU p) j).2.1)
  have hC (j : ℕ) : Continuous fun p =>
      (ends false (a p) (g p)).c₀ s c (t*Complex.I) j (v p) := by
    have hh := continuous_finsetProd (Finset.range j) fun l _ =>
      (hB (hu l)).div (hB (hu l).neg) (fun p => hb p l)
    exact (hh.mul (hs.continuous.comp (continuous_const.mul (hu j)))).div
      (hB (hu j).neg) (fun p => hb p j)
  have hN (p : W) (j : ℕ) :=
    (Har.c₀_good (ends false (a p) (g p)) hs hc hη (U:={w : ℂ | w.re ∉ E})
      (fun w hw => G.reg w hw) j).1 (v p) (hvU p)
  have hj := (hC 0).mul (hC D)
  obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn hj.continuousOn
  obtain ⟨F,hf⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hj.inv₀ (fun p => mul_ne_zero (hN p 0) (hN p D))).continuousOn
  refine ⟨max (max B F) 0,le_max_right _ _,fun x y hx hy ζ hz => ?_⟩
  let p : W := (⟨ζ,hz⟩,⟨x,abs_le.mp hx⟩,⟨y,abs_le.mp hy⟩)
  exact ⟨(h p trivial).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hf p trivial).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

#print axioms edge_bound
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

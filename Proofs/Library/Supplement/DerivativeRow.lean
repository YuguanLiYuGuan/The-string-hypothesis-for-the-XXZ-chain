import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNEdge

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

variable {s d : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {D : ℕ}

def Allowed (per : Bool) (β a g : ℝ) := per = false → |a| ≤ β ∧ |g| ≤ β

theorem row (per : Bool) (β : ℝ) (hs : Differentiable ℂ s) (hd : Differentiable ℂ d)
    {Q₀ : ℂ → ℂ} (G : MidGeo s d t φ ε E Q₀)
    (hsT : ∀ ζ ∈ Smooth.strip T, s (shiftD t φ D ζ / 2) ≠ 0)
    (hD : 0 < D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines T E) :
    ∃ W, IsCompact W ∧ W ⊆ offLines T E ∧ ∀ B : ℝ, ∃ C : ℝ,
    ∀ a g : ℝ, Allowed per β a g → ∀ {Ω : ℕ → Type} {Q : ∀ L, Ω L → ℂ → ℂ}
      {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ},
    let e := ends per a g
    (∀ L ω, HolExt (e.h s d (t * Complex.I) L) (Q L ω) t E (F L ω)) →
    (∀ ζ ∈ W, ∀ L ω,
      ‖Inv.quot (fun w => e.h s d (t * Complex.I) L 0 w * e.h s d (t * Complex.I) L D w)
        (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ)‖ ≤ B ∧
      ‖Inv.wron (fun w => e.h s d (t * Complex.I) L 0 w * e.h s d (t * Complex.I) L D w)
        (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) / (2 * ((e.r * L : ℕ) : ℂ))‖ ≤ B) →
    ∀ ζ ∈ K, ∀ L ω,
      ‖F L ω 0 D (shiftD t φ D ζ) * deriv (F L ω 1 (D+1)) (shiftD t φ D ζ) /
        (e.h s d (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s d (t * Complex.I) L D (shiftD t φ D ζ)) / ((e.r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv (F L ω 0 D) (shiftD t φ D ζ) * F L ω 1 (D+1) (shiftD t φ D ζ) /
        (e.h s d (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s d (t * Complex.I) L D (shiftD t φ D ζ)) / ((e.r * L : ℕ) : ℂ)‖ ≤ C := by
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  have hsub := offLines_sub T E
  have ho := offLines_open T G.closed
  obtain ⟨W,hW,hWU,H⟩ := split hK hKU ho (a1.mul a2).differentiableOn
    (fun ζ hζ => mul_ne_zero (a3 ζ (hsub hζ)) (a4 ζ (hsub hζ)))
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open ho hKU
  obtain ⟨R,hR,hb⟩ := edge_bound β hs hd G hK.cthickening hrU D
  refine ⟨W ∪ K,hW.union hK,Set.union_subset hWU hKU,fun B => ?_⟩
  obtain ⟨C,hC⟩ := H B B (R/r*R)
  refine ⟨C,?_⟩
  intro a g hag Ω Q F e hF hw ζ hζ L ω
  let _ : ∀ L, MeasurableSpace (Ω L) := fun _ => ⊤
  have : ∀ L, DiscreteMeasurableSpace (Ω L) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := hol_row (T := T) hs hd e G hF hD
  have h3 : ∀ z ∈ K, ‖logDeriv (c0D e s d t φ D) z‖ ≤ R/r*R := by
    intro z hz
    cases per
    · have h := hb a g (hag rfl).1 (hag rfl).2
      have hsub' := Metric.closedBall_subset_cthickening hz r
      rw [logDeriv_apply, div_eq_mul_inv,norm_mul]
      exact mul_le_mul (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        (b1.diffContOnCl_ball (hsub'.trans hrU))
        (fun w hw' => (h w (hsub' (Metric.sphere_subset_closedBall hw'))).1))
        (h z (Metric.self_subset_cthickening K hz)).2 (norm_nonneg _) (by positivity)
    · have he : c0D e s d t φ D = fun _ => (XXZ.AnnalsGibbs.Q.twist a ^ 0)⁻¹ * (XXZ.AnnalsGibbs.Q.twist a ^ D)⁻¹ := rfl
      rw [he, logDeriv_apply,deriv_const,zero_div,norm_zero]
      positivity
  have h := hC (n:=fun L => e.r * L) b1 b2 b3 b4
    (fun v hv n i => by
      have h := (hw v (Or.inl hv) n i).1
      rw [quot_row] at h
      exact h)
    (fun v hv n i => by
      have h := (hw v (Or.inr hv) n i).2
      unfold Inv.wron at h ⊢
      beta_reduce at h ⊢
      rw [edge_row] at h
      rw [deriv_shiftD, deriv_shiftD]
      exact h) h3 ζ hζ L ω
  rw [edge_row]
  rw [deriv_shiftD,deriv_shiftD] at h
  exact h

#print axioms row
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

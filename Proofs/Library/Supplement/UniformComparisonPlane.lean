import AFRUExpand
import Bridge.LinesBasis
/-! Pointwise identification of the Gibbs energies and the two
observables in the easy plane, including the phase of the row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 400000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)


theorem levels_plane_at {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Ends.Values m}
    {a g t : ℝ} {per : Bool} (hn : Complex.sinh (Complex.I*t) ≠ 0)
    {L : ℕ} (hL : 2 ≤ L) (h : Joint per L (m L) t a g (V L) (f L)) (i : Sector L (m L)) :
    reducedD (Real.cos t) per a g L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
      (levelsD (Real.cos t) per a g V L i : ℂ) • ofLp (liftVector (spinBasis (V L) i)) := by
  obtain ⟨q,hq⟩ := h.fixed
  obtain ⟨E,hE⟩ := Lines.frame_energy hL hn hq i
  let w := liftVector (spinBasis (V L) i)
  have hw : ‖w‖ = 1 := lift_unit (spinBasis (V L)) i
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  unfold levelsD
  rw [reducedD_eq,hE,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

def rowShift (M : ℕ) (α : ℝ) (j : ℕ) (ζ : ℂ) :=
  Twisted.start M (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I)

theorem rowShift_mem {M j : ℕ} {ζ : ℂ} (hζ : ζ ∈ offLines (π * (row α j).c) {0}) :
    rowShift M α j ζ ∈ Twisted.strip M (parityD α j) (π*α) (π * (row α j).c) :=
  (Twisted.in_strip M (π*α)).2 (maps_phase _ _ hζ)

theorem rowShift_continuous (M j : ℕ) (α : ℝ) : Continuous (rowShift M α j) :=
  (Twisted.start_continuous M (π*α)).comp (by fun_prop)

variable {M j L N : ℕ} {a g : ℝ} {per : Bool} {V : Frame L N} {f : Values L N}

theorem pD_rowShift (hM : dimR α j = M+2) (h : Joint per L N (π*α) a g V f)
    (i : Sector L N) (ζ : ℂ) :
    pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I) (π*α)
      (Ang.phD α j) (dimR α j) L (f i) ζ =
    stripProduct per M L (π*α) a g (f i) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I) := by
  obtain ⟨k,hk⟩ := phase_parity α j
  obtain ⟨q,hq⟩ := h.fixed
  have hQ := fixed_solves hq i
  unfold pD
  rw [hM, Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2))
    (hQ.fused_pi 0 (M+2)) (hQ.fused_pi 1 (M+2+1))) hk, ← prod_eq]

theorem cD_rowShift (hM : dimR α j = M+2) (h : Joint per L N (π*α) a g V f)
    (i : Sector L N) (ζ : ℂ) :
    cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I) (π*α)
      (Ang.phD α j) (dimR α j) L (f i) ζ =
    ratioX per M L (π*α) a g (f i) (rowShift M α j ζ) := by
  obtain ⟨k,hk⟩ := phase_parity α j
  obtain ⟨q,hq⟩ := h.fixed
  have hQ := fixed_solves hq i
  let G : ℂ → ℂ := fun w => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f i) 1 (M+2) w /
    (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 w
  have hG : ∀ w, G (w + 2 * (π * Complex.I)) = G w := fun w => by
    change fusedT _ _ _ _ _ _ _ _ _ / _ = fusedT _ _ _ _ _ _ _ _ _ / _
    rw [hQ.fused_pi, Bax.h_pi, mul_div_mul_left _ _ (Bax.sgn_ne L _)]
  rw [rowShift,ratioX_eq,hM]
  exact Bax.shiftD_phase (G := G) hG hk (M+2) ζ

#print axioms levels_plane_at
#print axioms rowShift_mem
#print axioms rowShift_continuous
#print axioms pD_rowShift
#print axioms cD_rowShift
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

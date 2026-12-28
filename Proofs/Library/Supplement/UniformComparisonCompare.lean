import AFRSup
import ProofUniform

/-!
Uniform sector comparison, in the setting of Annals 2ceadfc,
03_gibbs.tex and 04_inversion.tex. No twist restriction.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp


/-- One fixed compact interval for the matching field, independent of
the twist, end fields, density, chain length and inverse temperature. -/
def maxField (R ε : ℝ) := (Real.log 2 + 2 * pairBound R R)/ε

/-- The sharp estimate, the bounded field and the uniform lower and
upper estimates all hold for the same matching field. -/
theorem matching_field_box (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, 0 < u → ∃ N : ℕ,
    ∀ L : ℕ, N ≤ L → ∀ b Δ : ℝ, |b| ≤ R → |Δ| ≤ R → ∀ M : ℕ,
    ε*L ≤ M → (M:ℝ) ≤ (1-ε)*L → ∃ z : ℝ, |z| ≤ maxField R ε ∧
    HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z ∧
    (∀ w, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) w → w = z) ∧
    |Real.sqrt (2*π*L*deriv (deriv (pressure b Δ)) z) * mass M (freeExponent b z Δ L) - 1| < u ∧
    ∀ a g φ : ℝ, |a| ≤ R → |g| ≤ R → ∀ per : Bool,
      c/Real.sqrt L ≤ mass M (exponent b z Δ a g φ per L) ∧
      mass M (exponent b z Δ a g φ per L) ≤ C/Real.sqrt L := by
  obtain ⟨c,C,hc,hC,h⟩ := Original.Uniform.selected R hε
  refine ⟨c,C,hc,hC,fun u hu => ?_⟩
  obtain ⟨N,hN⟩ := h u hu
  refine ⟨N+1, fun L hL b Δ hb hΔ M hM hM' => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hN L (by omega) b Δ hb hΔ M hM hM'
  refine ⟨z, ?_, hz, hz'⟩
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine field_le hε (pairBound_mono hb hΔ)
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz) ?_
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hL').mpr hM],
    by linarith [(div_le_iff₀ hL').mpr hM']⟩

/-- A comparison for every matrix A at once. Its free norm can be
estimated after choosing the field z. The prefactor H does not depend
on the sector, the twist or the end fields. -/
theorem sector_moment_box (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∃ N : ℕ, ∀ L ≥ N, ∀ b Δ : ℝ, |b| ≤ R → |Δ| ≤ R → ∀ M : ℕ,
    ε*L ≤ M → (M:ℝ) ≤ (1-ε)*L → ∃ z : ℝ, |z| ≤ maxField R ε ∧
    HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z ∧
    ∀ a g φ : ℝ, |a| ≤ R → |g| ≤ R → ∀ per : Bool,
    ∀ {I : Type} [Fintype I] [Nonempty I] (V : SectorBasis I L M) (E : I → ℝ),
    (∀ i, reduced Δ a g φ per L *ᵥ ofLp (liftVector (V i)) =
       (E i : ℂ) • ofLp (liftVector (V i))) →
    ∀ A : Product.Physical L, ∀ B γ : ℝ, Product.freeNorm (root (freeExponent b z Δ)) A ≤
      B * Real.exp (-γ*L) →
    ∑ i, boltzmann (fun i => -b * E i) i * ‖op A (liftVector (V i))‖^2 ≤
      (H * B * (((L:ℝ)+1)*Real.exp (-γ*L)))^2 := by
  obtain ⟨c,_,hc,_,h⟩ := matching_field_box R hε
  obtain ⟨N,hN⟩ := h 1 one_pos
  let T := 16*(maxField R ε + pairBound R R) + (2*R*R + 2*R*R)
  let D := (Real.exp (uniformCost T/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨Real.sqrt (D/c), by positivity, N+1, fun L hL b Δ hb hΔ M hM hM' => ?_⟩
  obtain ⟨z,hz,hd,_,_,hm⟩ := hN L (by omega) b Δ hb hΔ M hM hM'
  refine ⟨z,hz,hd,?_⟩
  intro a g φ ha hg per I inst ne V E he A B γ hA
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hbd : bound b z Δ a g ≤ T := by
    have hh : ∀ u : ℝ, |u| ≤ R → |2*b*u| ≤ 2*R*R := fun u hu => by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz (pairBound_mono hb hΔ))
      (by norm_num)) (add_le_add (hh a ha) (hh g hg))
  have hh := free_self b z Δ L
  have hk := exponent_self b z Δ a g φ per L
  have hl := boundary_local b z Δ a g φ per L hbd
  have hF := half_comparison _ _ hl.bound
  have hcomp := relative_bound (half_sq hk) (half_sq hh) (partition_pos hk)
    (partition_pos hh) (relative_boundary _ _ hF.1 hF.2)
  have hcond := conditional (e:=fun i => -b*E i + z*((M:ℝ)-L/2))
    hk (basis_projection V) (fun i => sector_gibbs_action _ _ _ _ _ _ _ V i _ (he i)) (lift_unit V)
  rw [boltzmann_shift] at hcond
  have hfree : state (exponent b z Δ a g φ per L) ≤
      (D:ℂ) • state (freeExponent b z Δ L) := hcomp.1
  have hpos := Matrix.le_iff.mp (hcond.trans hfree)
  rw [← root_eq _ hh] at hpos
  have hq := (hm a g φ ha hg per).1
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := Real.sqrt_pos.2 hL'
  exact conditional_moment hD.le hc ((div_pos hc hs).trans_le hq)
    ((div_le_iff₀ hs).mp hq) hpos hA

#print axioms matching_field_box
#print axioms sector_moment_box
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

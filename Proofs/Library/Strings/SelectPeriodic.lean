import StringsIX.SelectExtreme
import StringsIX.SelectRotation
import StringsIX.SelectSine

/-! Projection to the two cylinders. The finite roots are indexed
with multiplicity by the factorization in exp(p w), where p is the
identity in the hyperbolic case and p w = -i w in the sine case.
The chosen representatives satisfy -π < Im (p u) ≤ π. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Polynomial
variable {M L : ℕ} {t b d : ℝ}

def PeriodicPotential (M : ℕ) (Q : ℂ → ℂ) (p : ℂ → ℂ)
    (K : ℂ → ℂ → ℝ) (P : ℂ[X]) : Prop :=
  let j := P.natTrailingDegree
  let k := P.natDegree
  P ≠ 0 ∧ (∀ w, P.eval (exp (p w)) = exp (p w/2)^M * Q w) ∧
    ∃ (r : ℕ) (u : Fin r → ℂ) (C : ℝ), k ≤ M ∧ k = j+r ∧ j+r+(M-k) = M ∧
      (∀ i, -Real.pi < (p (u i)).im ∧ (p (u i)).im ≤ Real.pi) ∧
      (∃ A : ℂ, A ≠ 0 ∧ ∀ w, exp (p w/2)^M * Q w =
        exp (p w) ^ j * (A * ∏ i, (exp (p w) - exp (p (u i))))) ∧
      (∀ w, Q w ≠ 0 ↔ ∀ i, exp (p w) ≠ exp (p (u i))) ∧
      ∀ w, Q w ≠ 0 → Real.log ‖Q w‖ = C +
        ((∑ i, K w (u i)) + j * ((p w).re/2) + ((M-k:ℕ):ℝ) * (-((p w).re/2)))

theorem hyperbolic_periodic {q : Fin (M+1) → ℂ} (h : homogeneous q ≠ 0) :
    PeriodicPotential M (homogeneous q) id kernel (cylinder q) :=
  ⟨cylinder_ne h,cylinder_eval q,extreme_powers h⟩

theorem circular_periodic {q : Fin (M+1) → ℂ} (h : trigonometric q ≠ 0) :
    PeriodicPotential M (trigonometric q) unwind sineKernel (cylinder (rotateCoeff q)) := by
  have hn := rotated_ne h
  obtain ⟨r,u,C,hk,hd,hm,hu,⟨A,hA,ha⟩,hz,hl⟩ := extreme_powers hn
  refine ⟨cylinder_ne hn,?_,r,fun i => u i * I,C,hk,hd,hm,?_,⟨A,hA,?_⟩,?_,?_⟩
  · intro w
    rw [cylinder_eval,sine_eval]
  · simpa only [unwind_mul] using hu
  · intro w
    simp only [sine_eval,unwind_mul]
    exact ha (unwind w)
  · intro w
    simp only [sine_eval,unwind_mul]
    exact hz (unwind w)
  intro w hw
  rw [sine_eval] at hw ⊢
  simpa only [cylinderSum,rotated_kernel] using hl (unwind w) hw

theorem Fixed.periodic_potential {B : Frame L M} {f : Values L M} {q : Coeff L M}
    (h : Fixed true L M t b d B f q) (i : Sector L M) :
    PeriodicPotential M (polynomial true L M t b d f q i) id kernel (cylinder (q i)) :=
  hyperbolic_periodic (q:=q i) (h i).2.1

theorem SineLines.periodic_potential {m : ℕ → ℕ} {τ : Ends.Values m}
    {q : ∀ n, Coeff n (m n)} (h : SineLines t b τ q) (n : ℕ) (i : Sector n (m n)) :
    PeriodicPotential (m n) ((sine t b τ n i).eval (q n i)) unwind sineKernel
      (cylinder (rotateCoeff (q n i))) :=
  circular_periodic (q:=q n i) (h n i).2.2.1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_periodic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.circular_periodic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.periodic_potential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineLines.periodic_potential
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end

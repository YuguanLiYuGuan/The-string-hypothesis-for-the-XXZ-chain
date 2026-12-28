import StringsIX.SpanJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Interpolation at two boundary values handles the single transfer at
arbitrary chain length, including the anisotropy derivative in M. -/
noncomputable section
namespace XXZ.StringsIX.Sampling
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1100000
variable {I J : Type} {b : ℝ}

namespace Jet
variable {F : I → ℝ → ℂ → ℂ} {A : ℝ → ℂ}

theorem interp {u v : ℝ} (ha : DifferentiableAt ℝ A b)
    (h : ∀ i x, DifferentiableAt ℂ (F i x) 0)
    (he : ∀ i x z, F i x z = F i u z + A x * (F i v z - F i u z)) :
    Jet b F := by
  have hu : Jet b (fun i (_ : ℝ) => F i u) := independent _ fun i => h i u
  have hv : Jet b (fun i (_ : ℝ) => F i v) := independent _ fun i => h i v
  exact (hu.add ((boundary ha).mul (hv.sub hu))).congr fun i x z => (he i x z).symm

theorem affine (h : ∀ i x, DifferentiableAt ℂ (F i x) 0)
    (he : ∀ i x z, F i x z = F i 0 z + x * (F i 1 z - F i 0 z)) :
    Jet b F :=
  interp (A:=fun x : ℝ => (x:ℂ)) (by fun_prop) h he

theorem phase (h : ∀ i x, DifferentiableAt ℂ (F i x) 0)
    (he : ∀ i x z, F i x z = F i 0 z +
      ((1-Complex.exp (-Complex.I*x))/2)*(F i Real.pi z - F i 0 z)) :
    Jet b F :=
  interp (A:=fun x : ℝ => (1-Complex.exp (-Complex.I*x))/2) (by fun_prop) h he

theorem scaled_inv (h : Jet b F) (hz : ∀ i x, F i x 0 ≠ 0)
    (i₀ : I) (C : I → ℂ) (he : ∀ i x, F i x 0 = F i₀ x 0 * C i) :
    Jet b (fun i x z => (F i x z)⁻¹) := by
  refine h.inv hz ?_
  have ha : DifferentiableAt ℝ (fun x => (F i₀ x 0)⁻¹) b := (h.v.smooth i₀).inv (hz i₀ b)
  refine ((Family.fixed ha).mul (Family.const (fun i => (C i)⁻¹))).congr ?_
  intro i x
  rw [he i x,mul_inv]

end Jet
#print axioms Jet.affine
#print axioms Jet.phase
#print axioms Jet.scaled_inv
end XXZ.StringsIX.Sampling
end

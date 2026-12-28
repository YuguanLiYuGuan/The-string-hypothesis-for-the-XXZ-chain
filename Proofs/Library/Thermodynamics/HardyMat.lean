import XXZ.PhaseFourHardyConstruction
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Matrix loops and their action on the physical fibre. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι
local notation "Mat" => F →L[ℂ] F

open scoped Matrix.Norms.Operator
open Matrix Metric
variable [DecidableEq ι]
local notation "ρ" => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
variable {R : ℝ} {A : ℂ → Matrix ι ι ℂ}


theorem analytic_mat (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) :
    AnalyticOnNhd ℂ (ρ ∘ A) (closedBall 0 R) := by
  let L : Matrix ι ι ℂ →L[ℂ] Mat :=
    (ρ).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  change AnalyticOnNhd ℂ (L ∘ A) _
  exact fun t ht => (L.analyticAt _).comp (ha _ ht)

def spin (hR : 0 < R) (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) :
    C(T,Mat) := symbol hR (analytic_mat ha)

theorem spin_eq (hR : 0 < R) (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) (t : T) :
    spin hR ha t = ρ (A (z R t)) := rfl

theorem spin_preserves (hR : 0 < R) (ha : AnalyticOnNhd ℂ A (closedBall 0 R))
    (hz : A 0 = 1) : Preserves (times (spin hR ha)) := by
  refine fun x hx => ⟨pos_times hR (analytic_mat ha) hx,(const_times hR (analytic_mat ha) hx).trans ?_⟩
  rw [Function.comp_apply,hz,map_one]
  rfl

theorem move_preserves (a : T) (hR : 0 < R) (ha : AnalyticOnNhd ℂ A (closedBall 0 R))
    (hz : A 0 = 1) : Preserves (generator a (spin hR ha)) :=
  fun _ hx => gen_positive a hR (analytic_mat ha) (by rw [Function.comp_apply,hz,map_one]) hx

theorem spin_unit (hR : 0 < R) (ha : AnalyticOnNhd ℂ A (closedBall 0 R))
    (hu : ∀ t ∈ closedBall (0:ℂ) R, IsUnit (A t)) :
    IsUnit (times (spin hR ha)) ∧ ∀ x, times (spin hR ha) x ∈ positive → x ∈ positive :=
  inverse_times hR (analytic_mat ha) (fun t ht => (hu t ht).map ρ)

theorem argument {d : ℕ} {ζ : ℂ} (hd : 0 < d) (h : IsPrimitiveRoot ζ d) :
    ∃ a : T, fourier 1 a = ζ := by
  have hu : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one hd.ne'
  have hp : 2 * π ≠ 0 := by positivity
  obtain ⟨a,he⟩ := (homeomorphCircle hp).surjective ⟨ζ,mem_sphere_zero_iff_norm.mpr hu⟩
  rw [homeomorphCircle_apply] at he
  exact ⟨a,by rw [fourier_one,he]⟩

end XXZ.Step65.Hardy
end

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Multiplication by a continuous matrix loop on L² of the circle,
with normalized Haar measure. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
scoped instance periodPos : Fact (0 < 2*π) := ⟨by positivity⟩
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


abbrev Loop (F : Type) [NormedAddCommGroup F] := Lp F 2 μ

variable (A : C(T, E →L[ℂ] E)) (x y : Loop E)

theorem mem : MemLp (fun t => A t (x t)) 2 μ := by
  refine (Lp.memLp x).of_le_mul (c:=‖A‖) ?_ (Eventually.of_forall fun t =>
    ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _)))
  exact (show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) by fun_prop).comp_aestronglyMeasurable
    (A.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable x))

def vector : Loop E := (mem A x).toLp _

theorem vector_apply : ⇑(vector A x) =ᵐ[μ] fun t => A t (x t) := (mem A x).coeFn_toLp

set_option maxHeartbeats 800000 in
def line : Loop E →ₗ[ℂ] Loop E where
  toFun := vector A
  map_add' u v := by
    apply Lp.ext
    filter_upwards [vector_apply A (u+v),Lp.coeFn_add u v,vector_apply A u,vector_apply A v,
      Lp.coeFn_add (vector A u) (vector A v)] with t h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h3,h4,h2]
    exact map_add _ _ _
  map_smul' c u := by
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(c • vector A u)
    filter_upwards [vector_apply A (c • u),Lp.coeFn_smul c u,vector_apply A u,
      Lp.coeFn_smul c (vector A u)] with t h1 h2 h3 h4
    rw [h1,h4,Pi.smul_apply,h3,h2]
    exact map_smul _ _ _

def times : Loop E →L[ℂ] Loop E := (line A).mkContinuous ‖A‖ fun u => by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [vector_apply A u] with t h
  change ‖vector A u t‖ ≤ _
  rw [h]
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _))

theorem applied : ⇑(times A x) =ᵐ[μ] fun t => A t (x t) := vector_apply A x

theorem times_norm {K : ℝ} (hk : 0 ≤ K) (h : ∀ t, ‖A t‖ ≤ K) : ‖times A‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applied A u] with t he
  rw [he]
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _))

end XXZ.Step65.Hardy
end

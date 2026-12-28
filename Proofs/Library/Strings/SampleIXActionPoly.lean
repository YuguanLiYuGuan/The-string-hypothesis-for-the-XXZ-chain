import StringsIX.AxisBaxter
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The selected sequence controls only normalized coefficients of Q.
Evaluation and differentiation at a fixed spectral point are continuous
linear functionals on the coefficient space. The common normalization
then cancels from the logarithmic derivative. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

theorem poly_add (a b : c.QVec) :
    c.poly (a+b) = fun z => c.poly a z + c.poly b z := by
  funext z
  simp only [← c.poly_eval c.t 0,Q.Equation.eval,dotProduct_add]

theorem poly_smul (u : ℂ) (a : c.QVec) :
    c.poly (u • a) = fun z => u * c.poly a z := by
  funext z
  simp only [← c.poly_eval c.t 0,Q.Equation.eval,dotProduct_smul,smul_eq_mul]

def evalCoeff (w : ℂ) : c.QVec →ₗ[ℂ] ℂ where
  toFun a := c.poly a w
  map_add' a b := congrFun (c.poly_add a b) w
  map_smul' u a := congrFun (c.poly_smul u a) w

def derivCoeff (w : ℂ) : c.QVec →ₗ[ℂ] ℂ where
  toFun a := deriv (c.poly a) w
  map_add' a b := by
    rw [c.poly_add]
    exact deriv_add (c.a_poly a w).differentiableAt (c.a_poly b w).differentiableAt
  map_smul' u a := by
    rw [c.poly_smul,deriv_const_mul u (c.a_poly a w).differentiableAt]
    rfl

theorem normalize_P {a : c.QVec}
    (hn : c.poly (Selection.normalize a) (c.w-I*c.t) ≠ 0) :
    c.poly a (c.w-I*c.t) ≠ 0 ∧ c.P (Selection.normalize a) = c.P a := by
  rw [Selection.normalize,c.poly_smul] at hn
  obtain ⟨hu,ha⟩ := mul_ne_zero_iff.mp hn
  refine ⟨ha,?_⟩
  rw [P,P,Selection.normalize,c.poly_smul,
    deriv_const_mul _ (c.a_poly a _).differentiableAt,mul_div_mul_left _ _ hu]

theorem tendsto_P_of_normalize {a : ℕ → c.QVec} {q : c.QVec}
    (ha : Tendsto (fun n => Selection.normalize (a n)) atTop (𝓝 q))
    (hn : c.poly q (c.w-I*c.t) ≠ 0) :
    (∀ᶠ n in atTop, c.poly (a n) (c.w-I*c.t) ≠ 0) ∧
      Tendsto (fun n => c.P (a n)) atTop (𝓝 (c.P q)) := by
  let w := c.w-I*c.t
  have he : Tendsto (fun n => c.poly (Selection.normalize (a n)) w) atTop (𝓝 (c.poly q w)) :=
    ((c.evalCoeff w).continuous_of_finiteDimensional.tendsto q).comp ha
  have hd : Tendsto (fun n => deriv (c.poly (Selection.normalize (a n))) w)
      atTop (𝓝 (deriv (c.poly q) w)) :=
    ((c.derivCoeff w).continuous_of_finiteDimensional.tendsto q).comp ha
  have h := (he.eventually_ne hn).mono fun _ hu => c.normalize_P hu
  exact ⟨h.mono fun _ e => e.1,(hd.div he hn).congr' (h.mono fun _ e => e.2)⟩

#print axioms XXZ.StringsIX.Resonance.Model.poly_add
#print axioms XXZ.StringsIX.Resonance.Model.poly_smul
#print axioms XXZ.StringsIX.Resonance.Model.normalize_P
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_P_of_normalize
end XXZ.StringsIX.Resonance.Model
end

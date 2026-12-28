import StringsIX.OddPrimitive

/-! Combined first directional derivatives, with the convention in the paper
(no factor 1/2 in the complex differential operator). -/
noncomputable section
namespace XXZ.StringsIX.Odd
open MeasureTheory Complex Set Filter
open scoped Topology
variable {c : ℝ} {z : ℂ} {w : ℝ → ℝ}
set_option maxHeartbeats 1300000

theorem directional (hw : Integrable w) (hz : (c:ℂ)*z ∈ strip) (d : ℂ) :
    HasDerivAt (fun r : ℝ => potential c w (z + r*d)) ((value c w z*d).re/2) 0 := by
  have h : HasDerivAt (fun r : ℂ => z + r*d) d (↑(0:ℝ) : ℂ) := by
    simpa using (((hasDerivAt_id' ((↑(0:ℝ)):ℂ)).mul_const d).const_add z)
  have hh : HasDerivAt (analyticPrim c w) (value c w z)
      ((fun r : ℂ => z + r*d) (↑(0:ℝ) : ℂ)) := by
    simpa only [ofReal_zero,zero_mul,add_zero] using analytic_deriv hw hz
  have hd := hh.comp (h:=fun r : ℂ => z+r*d) ((↑(0:ℝ)):ℂ) h
  have ht : Tendsto (fun r : ℝ => (c:ℂ)*(z+r*d)) (𝓝 0) (𝓝 (c*z)) := by
    simpa [ContinuousAt] using (show Continuous (fun r : ℝ => (c:ℂ)*(z+r*d)) by fun_prop).continuousAt
      (x:=0)
  apply ((hd.real_of_complex).div_const 2).congr_of_eventuallyEq
  filter_upwards [ht (strip_open.mem_nhds hz)] with r hr
  exact potential_eq hw hr

def grad (G : ℂ → ℝ) (z : ℂ) :=
  ((deriv (fun r : ℝ => G (z+r*1)) 0 : ℝ):ℂ) - I * ((deriv (fun r : ℝ => G (z+r*I)) 0 : ℝ):ℂ)

theorem primitive (hw : Integrable w) (hz : (c:ℂ)*z ∈ strip) :
    grad (potential c w) z = value c w z / 2 := by
  rw [grad,(directional hw hz 1).deriv,(directional hw hz I).deriv,mul_one,mul_I_re]
  push_cast
  apply Complex.ext <;> simp [neg_div]

#print axioms directional
#print axioms primitive
end XXZ.StringsIX.Odd
end

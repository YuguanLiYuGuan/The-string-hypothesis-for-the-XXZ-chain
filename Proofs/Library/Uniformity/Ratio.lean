import Bridge.LinesBasis
/-! Keep a single coefficient chart through a limit of physical boundary
parameters. A common tail for all columns will be used in AFQResonant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {per : Bool} {L M k s : ℕ} {t b d : ℝ}
  {V : Frame L M} {f : Values L M} {q : Coeff L M}

def chartAt (j : Fin (M+1)) (x : Fin (M+1) → ℂ) := (x j)⁻¹ • x

theorem chart_ne {x : Fin (M+1) → ℂ} {j : Fin (M+1)} (h : x j ≠ 0) :
    chartAt j x ≠ 0 := by
  intro e
  have h' := congrFun e j
  simp [chartAt,h] at h'

theorem chart_smul {x : Fin (M+1) → ℂ} {c : ℂ} (h : c ≠ 0) (j : Fin (M+1)) :
    chartAt j (c • x) = chartAt j x := by
  rw [chartAt,chartAt,Pi.smul_apply,smul_eq_mul,_root_.mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ h,mul_one]

theorem coeff_ne {E : Q.Equation (Fin (M+1))} {c : Fin (M+1) → ℂ}
    (h : E.RealSolution c) : c ≠ 0 := by
  intro he
  apply h.1
  funext w
  simp [Q.Equation.eval,he]

theorem norm_chart {x : Fin (M+1) → ℂ} {j : Fin (M+1)} (h : x j ≠ 0) :
    ContinuousAt (fun y => normalize (chartAt j y)) x := by
  have hc : ContinuousAt (chartAt j) x :=
    ((continuous_apply j).continuousAt.inv₀ h).smul continuousAt_id
  have hn : ((‖chartAt j x‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (chart_ne h))
  exact ((Complex.continuous_ofReal.continuousAt.comp hc.norm).inv₀ hn).smul hc

theorem chart_limit {c : ℕ → Fin (M+1) → ℂ} {x : Fin (M+1) → ℂ}
    {F : (Fin (M+1) → ℂ) → Fin (M+1) → ℂ} (hc : Continuous F)
    (hs : ∀ (r : ℂ) y, F (r • y) = r • F y)
    (hn : ∀ n, c n ≠ 0)
    (hl : Tendsto (fun n => normalize (c n)) atTop (𝓝 x))
    {j : Fin (M+1)} (hj : F x j ≠ 0) :
    (∀ᶠ n in atTop, F (c n) j ≠ 0) ∧
    Tendsto (fun n => normalize (chartAt j (F (c n)))) atTop
      (𝓝 (normalize (chartAt j (F x)))) := by
  have ht := (hc.tendsto _).comp hl
  constructor
  · have hu := ((continuous_apply j).tendsto _).comp ht
    filter_upwards [hu.eventually (eventually_ne_nhds hj)] with n h
    change F (normalize (c n)) j ≠ 0 at h
    rw [normalize,hs,Pi.smul_apply,smul_eq_mul] at h
    exact (mul_ne_zero_iff.mp h).2
  · apply ((norm_chart hj).tendsto.comp ht).congr
    intro n
    change normalize (chartAt j (F (normalize (c n)))) = _
    have h : (‖c n‖ : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn n)))
    rw [show normalize (c n) = (‖c n‖:ℂ)⁻¹ • c n from rfl,hs,chart_smul h]

#print axioms chart_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

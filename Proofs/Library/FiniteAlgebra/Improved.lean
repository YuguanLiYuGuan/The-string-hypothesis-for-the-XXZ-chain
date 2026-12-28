import XXZ.PhaseThreeShapeGroup
import XXZ.PhaseThreeHalfPrefix
import XXZ.PhaseThreeGreenBounds

/-! Half filling. Apply the actual order loss to the already established
prefix estimate and the uniform arithmetic test. -/
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology Real
namespace XXZ.Step42
open Step37 Step33 Step22 Arithmetic Step61.Fixed

theorem degree_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (M n:ℝ) ≤ (7/2 - π^2/3 + ε)*dimR n*lengthR n^2 := by
  filter_upwards [degree_of_loss Shape.groupInput.loss (4*ε) (by positivity)] with n h
  unfold C_M at h
  unfold lengthR
  convert h using 1
  ring

theorem angles :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      0.00000000075 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) :=
  angle_of_loss Shape.groupInput.loss

end XXZ.Step42

namespace XXZ.Arithmetic

theorem green_improved :
    ∀ᶠ n in atTop, 0.00000000075 ≤ rootAvg (xxzPoly n) green := by
  filter_upwards [Step42.angles,eventually_ge_atTop 2] with n hn h2
  exact green_lower _ (xxzPoly_pos h2) (xxzPoly_noReal _) hn

theorem off_axis_improved (hr : RadiusBound) (hs : ExteriorSupport) :
    ∀ᶠ k in atTop,
      0.00000000018 ≤ (jointLaw k : Measure ℂ).real {z | 0.00000000000000000001 < |z.im|} := by
  refine eventually_open_of_disk (by norm_num) (isOpen_lt continuous_const Complex.continuous_im.abs)
    (R:=coarseRadius) (of_radius hr).ae_bound ?_
  intro j hj μ hw
  have ht : Tendsto (fun k => j k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (j k) 2) hj
  have d := (limit_of_radius hr hj hw).rootLimit
  obtain ⟨R,hR,hg⟩ := green_of_limit d (ht.eventually green_improved)
  have hu := green_mass (ε:=0.00000000000000000001) (a:=0.0000000002)
    hR (hs j hj μ hw) (by norm_num) (by norm_num) hg
  linarith

end XXZ.Arithmetic


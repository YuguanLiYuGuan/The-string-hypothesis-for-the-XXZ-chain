import XXZ.Paper93BLMatrix
import XXZ.PhaseFourDetNodeCore

/-! The equation multiplied by δ is continuous even on the entire central
slice. The unscaled equation and uniqueness of its solutions were proved
only for nonzero δ, in LSheet. -/
noncomputable section
open Polynomial Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Site Step65.Det Step65.Station
variable {n m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {U : Mat n} {W : ℂ → FcMat n}
    {P : Formula n} {e : ℂ → ℂ} {v : Word n → SiteVariables n → Values n 0}
set_option maxHeartbeats 1500000

open Step65.Orbits

theorem cleared_near (hm : 2 ≤ m) (hd : d.Coprime m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t) = t)
    {a b : ℂ → ℂ[X]} {u : SiteVariables n → Values n 0}
    (hu : JointLine n a b e u) :
    ∀ᶠ z in 𝓝 (0 : SiteVariables n),
      Nodes.scaled m (2*Complex.cosh (e z.1)) (u z) = z.1 • z.2 := by
  let g := fun z : SiteVariables n => (2*Complex.cosh (e z.1),u z)
  have ha : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul (Complex.analyticAt_cosh.comp
      (he.comp (x:=(0 : SiteVariables n)) (f:=Prod.fst) analyticAt_fst))).prod hu.1
  have hc := (Nodes.scaled_analytic m n (g 0)).comp ha
  have hb : Continuous (fun z : SiteVariables n => z.1 • z.2) := continuous_fst.smul continuous_snd
  refine extend_slice (u:=fun z : SiteVariables n => Nodes.scaled m (2*Complex.cosh (e z.1)) (u z))
    (v:=fun z => z.1 • z.2) (hc.eventually_analyticAt.mono fun _ h => h.continuousAt)
    (Eventually.of_forall fun _ => hb.continuousAt) ?_
  have ht : Tendsto Prod.fst (𝓝 (0 : SiteVariables n)) (𝓝 (0:ℂ)) := continuousAt_fst
  filter_upwards [ht.eventually (regular_delta n hm hd he₀ he her),ht.eventually her,hu.2.2]
    with z hr hδ hs hne
  have hh := (hr hne).sinh_ne
  have heq := (Nodes.shift_eq hh m).trans hδ
  have hf := hs hne
  rw [Site.original_eq n hh] at hf
  rw [Nodes.scaled_eq (heq.trans_ne hne),heq,mul_div_cancel_left₀ _ two_ne_zero,hf]

end XXZ.Paper93B.Centre

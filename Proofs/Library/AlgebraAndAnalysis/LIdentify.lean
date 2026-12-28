import XXZ.Paper93BLPhysical
import XXZ.Paper93BLAgree

/-! Identification for ordered sites, through the entire parameter slice. -/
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

theorem identify_family (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t)=t)
    (hv : ∀ i, JointLine n (A i) (B i) e (v i))
    (ha : Exhaustive e v) (i : Word n)
    {χ : ℂ × FcSite n → Values n 0} (hχ : AnalyticAt ℂ χ 0)
    (hχ₀ : χ 0 = Site.data n (A i) (B i) (angle d m))
    (hl : ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), H.IsLine (operators P m e p) (χ p)) :
    ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), v i (inputs n p) = χ p := by
  let u := fun j => v j ∘ inputs n
  have hu (j) : AnalyticAt ℂ (u j) 0 := by
    have hf : AnalyticAt ℂ (v j) (inputs n 0) := by rw [inputs_zero]; exact (hv j).1
    exact hf.comp (inputs_at n 0)
  have heq : χ 0 = u i 0 := by
    have ht : v i 0 = Site.data n (A i) (B i) (e 0) := (hv i).2.1.self_of_nhds
    rw [he₀] at ht
    simp only [u,Function.comp_apply,inputs_zero,ht,hχ₀]
  have hi : Function.Injective (fun j => u j 0) := by
    simp only [u,Function.comp_apply,inputs_zero]
    exact (show ∀ᶠ z in 𝓝 (0 : SiteVariables n), Function.Injective fun j => v j z from
      ha.mono fun _ h => h.1).self_of_nhds
  have huq := distinguish (u:=u) (v:=χ) i (fun j => (hu j).continuousAt) hχ.continuousAt hi heq
  have hin := (inputs_at n 0).continuousAt.tendsto
  rw [inputs_zero] at hin
  have ht : Tendsto Prod.fst (𝓝 (0 : ℂ × FcSite n)) (𝓝 (0:ℂ)) := continuousAt_fst
  refine extend_slice (u:=u i) (v:=χ) ((hu i).eventually_analyticAt.mono fun _ h => h.continuousAt)
    (hχ.eventually_analyticAt.mono fun _ h => h.continuousAt) ?_
  filter_upwards [hin.eventually ha,hl,ht.eventually (regular_delta n hm hd he₀ he her),
    ht.eventually her,huq] with z hz hline hreg hδ huniq hne
  have ho := physical_value hr hel (hreg hne) hδ hne hline
  obtain ⟨j,hj⟩ := (((hz.2 hne _).mp ho).1).exists
  have hh : u j z = χ z := Jac.unscaled_injective n (inv_ne_zero hne) hj
  rw [← huniq j hh]
  exact hh

end XXZ.Paper93B.Centre

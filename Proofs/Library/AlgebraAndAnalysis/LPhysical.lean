import XXZ.Paper93BLSheet
import XXZ.Paper93BHActual

/-! Actual coefficient matrices in the ordered site variables. Identify the
line on the punctured set before extending the equality across δ = 0. -/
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

def inputs (n : ℕ) (z : ℂ × FcSite n) : SiteVariables n :=
  (z.1,fcSiteCoordinates n z.2)

theorem inputs_zero (n : ℕ) : inputs n 0 = 0 := Prod.ext rfl (fcSiteCoordinates_zero n)

theorem inputs_at (n : ℕ) (p : ℂ × FcSite n) : AnalyticAt ℂ (inputs n) p :=
  analyticAt_fst.prod ((fcSiteCoordinates_analyticAt n p.2).comp
    (x:=p) (f:=Prod.snd) analyticAt_snd)

def operators (P : Formula n) (m : ℕ) (e : ℂ → ℂ) (p : ℂ × FcSite n) (j : FcWronskian.Index n) :=
  H.extended P m p.2 j (e p.1)

theorem physical_value (hr : UnscaledRead P) (hel : H.Defined P)
    {p : ℂ × FcSite n} (hz : Flat.Regular n (2*Complex.cosh (e p.1)))
    (he : δ m (e p.1) = p.1) (ht : p.1 ≠ 0) {w : Values n 0}
    (hl : H.IsLine (operators P m e p) w) :
    original n (e p.1) (unscaled n p.1⁻¹ w) = fcSiteCoordinates n p.2 := by
  have hp := GA.pivots hz
  unfold operators at hl
  simp only [H.on_regular (hel _ hp p.2),H.scaled,he] at hl
  obtain ⟨r,hv,hA⟩ := H.IsLine.cancel ht hl
  rw [Site.original_eq n hp.sinh_ne]
  exact H.scalar_site hr (hel _ hp p.2) hv hA

theorem physical_germ (h : Homogeneous n m d U W A B τ)
    (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0) (i : Word n) :
    ∃ χ : ℂ × FcSite n → Values n 0, AnalyticAt ℂ χ 0 ∧
      χ 0 = Site.data n (A i) (B i) (angle d m) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), H.IsLine (operators P m e p) (χ p) := by
  let g := fun p : ℂ × FcSite n => (e p.1,p.2)
  have hg : AnalyticAt ℂ g 0 := (he.comp (x:=(0 : ℂ × FcSite n))
    (f:=Prod.fst) analyticAt_fst).prod analyticAt_snd
  have hg₀ : g 0 = (angle d m,0) := Prod.ext he₀ rfl
  have ha (j) : AnalyticAt ℂ (fun p => operators P m e p j) 0 := by
    have hu : AnalyticAt ℂ (fun p : ℂ × FcSite n => H.extended P m p.2 j p.1) (g 0) := by
      rw [hg₀]
      exact HS.joint_scaled hr hel hm hn hd h₀ h₁ j 0
    exact hu.comp hg
  have hc : ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), ∀ j k,
      Commute (operators P m e p j) (operators P m e p k) := by
    have hp : Tendsto (fun p => (g p).1) (𝓝 0) (𝓝 (angle d m)) := by
      have hh := hg.continuousAt.tendsto
      rw [hg₀] at hh
      exact continuousAt_fst.tendsto.comp hh
    exact (hp.eventually (H.commutes_near hr hel hm hn hd h₀ h₁)).mono fun p hu => hu p.2
  obtain ⟨hu,hy,ho⟩ := HR.exceptional_frame h hr hel hm hn hd h₀ h₁
  apply HR.joint_line_at (Z:=operators P m e) 0 ha hc hu hy _ i
  intro j
  change H.extended P m 0 j (e 0) * _ = _
  rw [he₀]
  exact ho j

end XXZ.Paper93B.Centre

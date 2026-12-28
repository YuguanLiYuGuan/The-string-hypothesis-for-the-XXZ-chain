import XXZ.Paper93BKJoint
import XXZ.Paper93BLSimple
import XXZ.Paper93BLRegular

/-! All distinct coefficient pairs account for the degree of the finite
map, for *every* nearby target and every sufficiently small nonzero δ. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational


def Exhaustive (e : ℂ → ℂ) (v : Word n → SiteVariables n → Values n 0) : Prop :=
  ∀ᶠ z in 𝓝 (0 : SiteVariables n),
    Function.Injective (fun i => v i z) ∧
    (z.1 ≠ 0 → ∀ y : Values n 0, original n (e z.1) y = z.2 ↔
      (∃! i, unscaled n z.1⁻¹ (v i z) = y) ∧
        Function.Bijective (fderiv ℂ (original n (e z.1)) y))

theorem local_exhaustive {e : ℂ → ℂ} (hm : 2 ≤ m) (hd : d.Coprime m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t)=t)
    {v : Word n → SiteVariables n → Values n 0}
    (hv : ∀ i, JointLine n (A i) (B i) e (v i))
    (hi : ∀ᶠ z in 𝓝 (0 : SiteVariables n), Function.Injective fun i => v i z) :
    Exhaustive e v := by
  have hl : Tendsto Prod.fst (𝓝 (0 : SiteVariables n)) (𝓝 (0:ℂ)) := continuousAt_fst
  filter_upwards [hi,hl.eventually (regular_delta n hm hd he₀ he her),
      eventually_all.mpr (fun i => (hv i).2.2),eventually_all.mpr (fun i => simple_near (hv i))]
    with z hin hr hs hq
  refine ⟨hin,?_⟩
  intro ht y
  let w := fun i => unscaled n z.1⁻¹ (v i z)
  have hw : Function.Injective w := (Jac.unscaled_injective n (inv_ne_zero ht)).comp hin
  have hw' : ∀ i, original n (e z.1) (w i) = z.2 := fun i => hs i ht
  constructor
  · intro hy
    have ho := site_exhaustion (hr ht) z.2 w hw hw' y hy
    refine ⟨ho,?_⟩
    obtain ⟨i,rfl⟩ := ho.exists
    exact hq i ht (hr ht).sinh_ne
  · rintro ⟨⟨i,rfl,_⟩,_⟩
    exact hw' i

theorem exhaustive_chart (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (e : ℂ → ℂ) (v : Word n → SiteVariables n → Values n 0),
      Homogeneous n m d O H A B τ ∧
      Function.Injective (fun i => A i (angle d m)) ∧
      Set.range (fun i => (A i (angle d m),B i (angle d m))) = equationValues n m d hm hd ∧
      e 0 = angle d m ∧ AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, δ m (e t) = t) ∧ (∀ᶠ z in 𝓝 (angle d m), e (δ m z) = z) ∧
      (∀ i, JointLine n (A i) (B i) e (v i)) ∧ Exhaustive e v := by
  obtain ⟨O,H,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,ha,hc,hv⟩ := homogeneous_joint hn hm hd h₀ h₁
  have hline (i) : JointLine n (A i) (B i) e (v i) :=
    ⟨ha i,hc.mono fun _ ht => ht i,hv.mono fun _ ht hh => ht.2 hh i⟩
  exact ⟨O,H,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,hline,
    local_exhaustive hm hd he₀ he her hline (hv.mono fun _ h' => h'.1)⟩

end XXZ.Paper93B.Centre

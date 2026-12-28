import XXZ.Paper93BKGerm

/-! The actual homogeneous lines lift simultaneously. All coefficient pairs
are separated on a common neighbourhood, including its δ = 0 slice. -/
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


variable {O : Mat n} {H : ℂ → FcMat n}

theorem germ_injective (h : Homogeneous n m d O H A B τ)
    (hi : Function.Injective fun i => A i (angle d m))
    {e : ℂ → ℂ} (he₀ : e 0 = angle d m)
    {v : Word n → SiteVariables n → Values n 0}
    (hv : ∀ i, JointLine n (A i) (B i) e (v i)) :
    ∀ᶠ z in 𝓝 (0 : SiteVariables n), Function.Injective fun i => v i z := by
  have he (i : Word n) : v i 0 = Site.data n (A i) (B i) (angle d m) := by
    rw [←he₀]
    exact (hv i).2.1.self_of_nhds
  have hzero : Function.Injective fun i => v i 0 := by
    intro i j hij
    change v i 0 = v j 0 at hij
    rw [he,he] at hij
    have hq := congrArg (Auxiliary.first (p:=n) (b:=n)) hij
    have hu := (h.solution i).monic.self_of_nhds
    have hw := (h.solution j).monic.self_of_nhds
    exact hi ((coord_first hu.monic hu.natDegree_eq 1 n (B i (angle d m))).symm.trans
      (hq.trans (coord_first hw.monic hw.natDegree_eq 1 n (B j (angle d m)))))
  have hpair (i j : Word n) : ∀ᶠ z in 𝓝 (0 : SiteVariables n), v i z = v j z → i = j := by
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : v i 0 ≠ v j 0 := fun h => hij (hzero h)
    have ht := (hv i).1.continuousAt.tendsto.sub (hv j).1.continuousAt.tendsto
    filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hne)] with z hz heq
    exact (hz (sub_eq_zero.mpr heq)).elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hpair i))] with z hz
  exact fun ⦃i j⦄ => hz i j

theorem homogeneous_joint (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (e : ℂ → ℂ) (v : Word n → SiteVariables n → Values n 0),
      Homogeneous n m d O H A B τ ∧
      Function.Injective (fun i => A i (angle d m)) ∧
      Set.range (fun i => (A i (angle d m),B i (angle d m))) = equationValues n m d hm hd ∧
      e 0 = angle d m ∧ AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, δ m (e t) = t) ∧ (∀ᶠ z in 𝓝 (angle d m), e (δ m z) = z) ∧
      (∀ i, AnalyticAt ℂ (v i) 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ i, v i (t,0) = Site.data n (A i) (B i) (e t)) ∧
      ∀ᶠ z in 𝓝 (0 : SiteVariables n), Function.Injective (fun i => v i z) ∧
        (z.1 ≠ 0 → ∀ i, original n (e z.1) (unscaled n z.1⁻¹ (v i z)) = z.2) := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn hm hd
  obtain ⟨e,he₀,he,her,hel⟩ := delta_chart hm hd
  have hex (i : Word n) : ∃ v, JointLine n (A i) (B i) e v := by
    obtain ⟨k,w,x,p,hx,hl,hdir,_⟩ := ha i
    exact line_joint hm hd he₀ he her hx hl hdir
  choose v hv using hex
  have hi := first_separates hr hm
  refine ⟨O,H,A,B,τ,e,v,h,hi,values_equal hn hm hd h₀ h₁ h hr ha,he₀,he,her,hel,
    fun i => (hv i).1,eventually_all.mpr fun i => (hv i).2.1,?_⟩
  filter_upwards [germ_injective h hi he₀ hv, eventually_all.mpr fun i => (hv i).2.2]
    with z hz hsolve
  exact ⟨hz,fun hne i => hsolve i hne⟩

end XXZ.Paper93B.Centre

import XXZ.PhaseFourSiteCommon

/-! Step 61 resolve §3, equation (6). The homogeneous polynomial pair
admits actual analytic coordinates before the division by δ. The
Jacobian tested here is that of the coordinate change, not of the
transformed equation. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary

variable {n m d k : ℕ} {A B : ℂ → ℂ[X]}
  {w : Normal n m k 0} {x : Param n m k 0}

def data (n : ℕ) (A B : ℂ → ℂ[X]) (z : ℂ) : Values n 0 := coord n n 1 (A z) (B z)

structure Base (d : ℕ) (a b : ℂ[X]) (w : Normal n m k 0) (x : Param n m k 0) : Prop where
  bound : k*m ≤ n
  origin : x.2.2 = 0
  noOrbit : NoOrbit (orbitLambda m d) (Chart.monic x.1)
  first_eq : a = q0 d x
  second_eq : b = t0 d (angle d m) x
  coprime : IsCoprime (Auxiliary.first x.2.1) (companion d x)
  transverse : TransverseAt d (Chart.monic x.1) (Auxiliary.first x.2.1) (companion d x) w

theorem RegularPair.base (h : RegularPair n m d A B) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (k : ℕ) (w : Normal n m k 0) (x : Param n m k 0),
      Base d (A (angle d m)) (B (angle d m)) w x := by
  have hm' : 0 < m := by omega
  obtain ⟨k,hr,hk,R,f,hR,hD,ho,_,_,_,v,_,ha,hb⟩ :=
    invert_center hm hd (show n+0*m=n by simp) h.center
  let x := origin n m R v.val
  obtain ⟨h1,h2⟩ := origin_data hR hD hm' hr d v.val
  simp only [Nat.zero_mul,Nat.sub_zero] at h2
  have hc : IsCoprime (Auxiliary.first x.2.1) (companion d x) := by
    change IsCoprime (Auxiliary.first v.val) (companion d (origin n m R v.val))
    rw [h2]
    exact h.coprime hm hd ha.symm hb.symm
  have hn : NoOrbit (orbitLambda m d) (Chart.monic x.1) := by rw [show Chart.monic x.1=R from h1];exact ho
  have hs := size_encode hm' hk hr d x
  obtain ⟨w,_,hi,hc',-⟩ := normal_output hm hd hs
    (hc.map (compRingHom (orbitLambda m d))) hn hk (monic_degree _).2 (sum_le hk hr d x)
  refine ⟨k,w,x,hk,rfl,hn,?_,?_,hc,transverse_at hs hi hc'⟩
  · rw [q0,show Chart.monic x.1=R from h1]
    exact ha.symm
  rw [t0,show Chart.monic x.1=R from h1,←companion,show companion d x = _ from h2]
  exact hb.symm

theorem RegularPair.analytic_data (h : RegularPair n m d A B) :
    AnalyticAt ℂ (data n A B) (angle d m) := by
  apply analyticAt_pi_iff.mpr
  rintro (j|j)
  · exact h.first.coeff j.val
  have hj : j.val ≠ n := (show j.val < n from j.isLt).ne
  simp only [data,coord,Sum.elim_inr,ite_eq_right hj]
  exact h.second.coeff j.val

variable {a b : ℂ[X]}

theorem Base.at_center (h : Base d a b w x) :
    baseRaw w d (angle d m,x) = coord n n 1 a b := by
  rw [baseRaw,raw,valueCast_coord]
  dsimp only
  simp only [scalar_one x.2.1 rfl,qMove,tMove,h.origin,map_zero,mul_zero,
    add_zero,Nat.sub_zero,Nat.add_zero,h.first_eq,h.second_eq]

theorem Base.regular (h : Base d a b w x) (hm : 0 < m) :
    Function.Injective (Jac.partialMap (baseRaw w d) (angle d m,x)) := by
  apply Jac.partial_inj (baseRaw_at _ hm _ _)
  exact fun v hv => raw_regular hm h.bound (Nat.zero_le k) x h.transverse h.coprime v (baseRaw_flat hv)

theorem Base.lift (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (hp : RegularPair n m d A B) (hm : 0 < m) :
    ∃ g : ℂ → Param n m k 0, AnalyticAt ℂ g (angle d m) ∧ g (angle d m) = x ∧
      ∀ᶠ z in 𝓝 (angle d m), baseRaw w d (z,g z) = data n A B z := by
  let α := angle d m
  let F := fun p : ℂ × Param n m k 0 => baseRaw w d p-data n A B p.1
  have ha : AnalyticAt ℂ F (α,x) :=
    (baseRaw_at w hm d x).sub (hp.analytic_data.comp (x:=(α,x)) (f:=Prod.fst) analyticAt_fst)
  have hi : Function.Injective (Jac.partialMap F (α,x)) := by
    have hu := (Jac.partial_has (baseRaw_at w hm d x)).sub_const (data n A B α)
    have hf : Jac.partialMap F (α,x) = Jac.partialMap (baseRaw w d) (α,x) :=
      (Jac.partial_has ha).unique hu
    rw [hf]
    exact h.regular hm
  have he : finrank ℂ (Param n m k 0) = finrank ℂ (Values n 0) := by
    rw [param_dim hm h.bound (Nat.zero_le k)]
    simp [Values,Var,Idx,two_mul]
  obtain ⟨g,hg,hg0,hg'⟩ := Jac.branch ha he hi
  refine ⟨g,hg,hg0,?_⟩
  have hz : F (α,x) = 0 := sub_eq_zero.mpr h.at_center
  filter_upwards [hg'] with z h'
  exact sub_eq_zero.mp (h'.trans hz)

end XXZ.Step61.Site

end

/-! Step 61 resolve §3–4. Recover the finite transverse coordinate
by the analytic left inverse in the original chart proof. The
unscaled equation has fixed homogeneous source y^(2n). -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary

variable {n m d k : ℕ} {A B : ℂ → ℂ[X]}
  {w : Normal n m k 0} {x : Param n m k 0}

theorem RegularPair.output (hp : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ z in 𝓝[≠] angle d m, baseEquiv n (original n z
      (unscaled n (δ m z)⁻¹ (data n A B z))) + baseOffset n = baseOffset n := by
  filter_upwards [hp.equation,Jac.delta_event hm hd] with z he hz
  have hu : unscaled n (δ m z)⁻¹ (data n A B z) =
      coord n n 1 (A z) (C (δ m z)⁻¹ * B z) := by
    funext i
    rw [unscaled_apply]
    rcases i with j|j
    · simp [data,coord]
    have hj : j.val ≠ n := (show j.val < n from j.isLt).ne
    simp [data,coord,hj,coeff_C_mul]
  have ht := ordinary_second (a:=n) rfl z (A z) (C (δ m z)⁻¹ * B z) 1
    (by simpa using he.upper) he.repr
  unfold Nearby.secondAt at ht
  rw [hu,←original_regular hz.1,Nearby.full_eq (le_refl n) hz.1,ht,
    coord_first he.monic he.degree,coord_scalar (le_refl n) _ _ (fun _ => rfl),←he.eqn]
  rfl

structure Lift (d : ℕ) (A B : ℂ → ℂ[X]) (w : Normal n m k 0) (x : Param n m k 0)
    (a : ℂ → Param n m k 0) : Prop where
  analytic : AnalyticAt ℂ a (angle d m)
  initial : scaleParam 0 (a (angle d m)) = x
  decoded : ∀ᶠ z in 𝓝 (angle d m),
    baseRaw w d (z,scaleParam (δ m z) (a z)) = data n A B z
  solved : ∀ᶠ z in 𝓝 (angle d m), Chart.output w d (z,a z) = baseOffset n

theorem Base.rescaled (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (hp : RegularPair n m d A B) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ a : ℂ → Param n m k 0, Lift d A B w x a := by
  let α := angle d m
  have hm' : 0 < m := by omega
  obtain ⟨g,hg,hg0,hg'⟩ := h.lift hp hm'
  have hi := regular_normal hm hd h.origin
    (size_encode hm' h.bound (Nat.zero_le k) d x) h.transverse
  obtain ⟨F,hF,hf⟩ := rescale w hm hd x (baseOffset n) hi
  let l := fun z => (z,g z)
  have hl : AnalyticAt ℂ l α := analyticAt_id.prod hg
  have he : l α = (α,x) := Prod.ext rfl hg0
  have hF' := hF.comp_of_eq hl he
  let a := fun z => ((g z).1,(g z).2.1,F (l z))
  have ha : AnalyticAt ℂ a α := (analyticAt_fst.comp hg).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp hg)).prod hF')
  have h0 : scaleParam 0 (a α) = x := by
    simp only [a,α,hg0,scaleParam,zero_smul]
    exact Prod.ext rfl (Prod.ext rfl h.origin.symm)
  have hgg : ∀ᶠ z in 𝓝 α, scaleParam (δ m z) (a z) = g z := by
    have hh := hl.continuousAt.tendsto
    rw [he] at hh
    filter_upwards [hg',hh.eventually hf,eventually_nhdsWithin_iff.mp (Jac.delta_event hm hd),
      eventually_nhdsWithin_iff.mp (hp.output hm hd)] with z hu hv hz hpz
    by_cases hn : z = α
    · subst z;rw [delta_zero hm' d,h0,hg0]
    let p := scaleParam (δ m z)⁻¹ (g z)
    have hs : scaleParam (δ m z) p = g z := scale_back _ (hz hn).2
    have ho : Chart.output w d (z,p) = baseOffset n := by
      rw [output_regular hm' (hz hn).1 (hz hn).2 h.bound,hs,hu]
      exact hpz hn
    have hy : a z = p := Prod.ext rfl (Prod.ext rfl (hv p (hz hn).1 hs.symm ho))
    rw [hy,hs]
  have hd' : ∀ᶠ z in 𝓝 α, baseRaw w d (z,scaleParam (δ m z) (a z)) = data n A B z := by
    filter_upwards [hgg,hg'] with z hz hh
    rw [hz,hh]
  have hs : ∀ᶠ z in 𝓝[≠] α, Chart.output w d (z,a z) = baseOffset n := by
    filter_upwards [hd'.filter_mono nhdsWithin_le_nhds,Jac.delta_event hm hd,
      hp.output hm hd] with z hz hx hq
    rw [output_regular hm' hx.1 hx.2 h.bound,hz,hq]
  refine ⟨a,ha,h0,hd',?_⟩
  have ht := ((output_at w hm hd (a α)).comp (f:=fun z => (z,a z))
    (analyticAt_id.prod ha)).continuousAt.tendsto
  have hα : Chart.output w d (α,a α) = baseOffset n :=
    tendsto_nhds_unique_of_eventuallyEq (ht.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hs
  filter_upwards [eventually_nhdsWithin_iff.mp hs] with z hz
  by_cases hn : z = α
  · exact hn.symm ▸ hα
  exact hz hn

end XXZ.Step61.Site

end



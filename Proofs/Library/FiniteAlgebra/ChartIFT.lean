import XXZ.PhaseThreeChartSmooth
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
noncomputable section
section
-- IFT

/-! Inversion with a variable right hand side, and control on every
sequence converging to the chosen point. Adapted from the proof of
Step60.Free.Lifting.implicit_curve in PhaseThreeFreeSampling. -/
open Filter Module
open scoped Topology
namespace XXZ.Step61.Chart
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem invert_branch {f : ℂ × A → F} {α : ℂ} {x : A}
    (ha : AnalyticAt ℂ f (α,x))
    (hd : finrank ℂ A = finrank ℂ F)
    (hi : ∀ v : A, HasDerivAt (fun z : ℂ => f (α,x + z • v)) 0 0 → v = 0) :
    ∃ g : ℂ × F → A, g (α,f (α,x)) = x ∧ ContinuousAt g (α,f (α,x)) ∧
      (∀ᶠ v in 𝓝 (α,f (α,x)), f (v.1,g v) = v.2) ∧
      ∀ᶠ v in 𝓝 ((α,f (α,x)),x), f (v.1.1,v.2) = v.1.2 → v.2 = g v.1 := by
  let b := (α,f (α,x))
  let F₁ : (ℂ × F) × A → F := fun v => f (v.1.1,v.2) - v.1.2
  have h1 : AnalyticAt ℂ (fun v : (ℂ × F) × A => v.1.1) (b,x) :=
    analyticAt_fst.comp (show AnalyticAt ℂ (fun v : (ℂ × F) × A => v.1) (b,x) from analyticAt_fst)
  have h2 : AnalyticAt ℂ (fun v : (ℂ × F) × A => v.1.2) (b,x) :=
    analyticAt_snd.comp (show AnalyticAt ℂ (fun v : (ℂ × F) × A => v.1) (b,x) from analyticAt_fst)
  have hs : AnalyticAt ℂ F₁ (b,x) :=
    (ha.comp (f:= fun v : (ℂ × F) × A => (v.1.1,v.2)) (x:=(b,x)) (h1.prod analyticAt_snd)).sub h2
  have hb : F₁ (b,x) = 0 := sub_self _
  let D := fderiv ℂ F₁ (b,x) ∘L ContinuousLinearMap.inr ℂ (ℂ × F) A
  have ht := hs.hasStrictFDerivAt
  have hj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have hc := (hasDerivAt_const (0:ℂ) b).prodMk (line_has_deriv x v)
    apply hi
    have h₀ : fderiv ℂ F₁ (b,x) (0,v) = 0 := hv
    have hp := ht.hasFDerivAt
    rw [←show (b,x + (0:ℂ) • v) = (b,x) by simp] at hp
    have hv' := hp.comp_hasDerivAt (f := fun z : ℂ => (b,x + z • v)) 0 hc
    have hh : HasDerivAt (fun z : ℂ => f (α,x+z • v)-b.2) 0 0 := by
      simpa only [Function.comp_def,zero_smul,add_zero,h₀] using! hv'
    simpa only [sub_add_cancel] using hh.add_const b.2
  have hbij : Function.Bijective D.toLinearMap :=
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hj⟩
  have hD : D.IsInvertible :=
    ⟨(LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  refine ⟨ht.implicitFunctionOfProdDomain hD,
    (ht.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD).self_of_nhds.mp rfl,
    (ht.hasStrictFDerivAt_implicitFunctionOfProdDomain hD).hasFDerivAt.continuousAt,?_,?_⟩
  · filter_upwards [ht.eventually_apply_implicitFunctionOfProdDomain hD] with u hu
    exact sub_eq_zero.mp (hu.trans hb)
  · filter_upwards [ht.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD] with u hu
    intro h
    exact (hu.mp ((sub_eq_zero.mpr h).trans hb.symm)).symm

theorem invert_seq {f : ℂ × A → F} {α : ℂ} {x : A}
    (ha : AnalyticAt ℂ f (α,x))
    (hd : finrank ℂ A = finrank ℂ F)
    (hi : ∀ v : A, HasDerivAt (fun z : ℂ => f (α,x + z • v)) 0 0 → v = 0)
    {η : ℕ → ℂ} (he : Tendsto η atTop (𝓝 α)) {y : ℕ → F}
    (hy : Tendsto y atTop (𝓝 (f (α,x)))) :
    ∃ g : ℕ → A, Tendsto g atTop (𝓝 x) ∧ (∀ᶠ i in atTop, f (η i,g i) = y i) ∧
      ∀ b : ℕ → A, Tendsto b atTop (𝓝 x) → (∀ᶠ i in atTop, f (η i,b i) = y i) →
        ∀ᶠ i in atTop, b i = g i := by
  obtain ⟨g,hg,hc,hl,hr⟩ := invert_branch ha hd hi
  have h := he.prodMk_nhds hy
  refine ⟨fun i => g (η i,y i),?_,h.eventually hl,?_⟩
  · simpa only [hg] using! hc.tendsto.comp h
  intro b hb hb'
  filter_upwards [(h.prodMk_nhds hb).eventually hr,hb'] with i h₁ h₂
  exact h₁ h₂

end XXZ.Step61.Chart

end
section
-- Exhaust

/-! No solutions escape the scaled coordinates as η tends to the
primitive angle. Here y is held fixed and the actual input is a
sequence in the fibres of the finite equation, not a formal tangent. -/
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {η : ℕ → ℂ} {y : Limit.Point n}

def measured (m r : ℕ) {y : Limit.Point n} {u : ℂ} (z : Nearby.At m r y u) :=
  coord (n-r*m) (n+r*m) (Auxiliary.scalar z.val) (first z.val)
    (C (δ m u)*Nearby.secondAt u z.val)

theorem recover_eq {u : ℂ} (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hu : 0 < u.re) (w : Normal n m k r) (d : ℕ)
    (x : Param n m k r) (z : Nearby.At m r y u)
    (h : raw w d (u,scaleParam (δ m u) x) = measured m r z) :
    recoverAt w d u x = z.val := by
  obtain ⟨ha,hb,hc⟩ := raw_eq hm hk hr hu w d _ _ z h
  have hq : qMove w d (δ m u) x = first z.val := by
    simpa only [qMove,q0,scaleParam,map_one,one_mul,map_smul,smul_eq_C_mul] using hb
  have ht : tMove w d u (δ m u) x = C (δ m u)*Nearby.secondAt u z.val := by
    simpa only [tMove,t0,v0,scaleParam,map_one,one_mul,map_smul,smul_eq_C_mul] using hc
  change Auxiliary.scalar x.2.1 = _ at ha
  rw [recoverAt,ha,hq,ht,←mul_assoc,←map_mul,inv_mul_cancel₀ (delta_ne hm hu),map_one,one_mul]
  exact Nearby.coord_inv _ _

set_option maxHeartbeats 1600000 in
theorem exhaust (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (w : Normal n m k r) (x : Param n m k r) (hx : x.2.2 = 0)
    (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (hc : IsCoprime (first x.2.1) (second ordinary x.2.1))
    (z : ∀ i, Nearby.At m r y (η i))
    (hz : Tendsto (fun i => measured m r (z i)) atTop (𝓝 (raw w d (angle d m,x)))) :
    ∃ (a : Param n m k r) (u : ℕ → Param n m k r), scaleParam 0 a = x ∧
      output w d (angle d m,a) = target y ∧ Tendsto u atTop (𝓝 a) ∧
      (∀ᶠ i in atTop, output w d (η i,u i) = target y) ∧
      ∀ᶠ i in atTop, recoverAt w d (η i) (u i) = (z i).val := by
  have hm' : 0 < m := by omega
  obtain ⟨g,hg,heq,-⟩ := invert_seq (raw_at w hm' d x) (param_eq hm' hk hr)
    (raw_regular hm' hk hr x ht (companion_coprime hm' hr d x hc)) he hz
  let u := fun i => scaleParam ((δ m (η i))⁻¹) (g i)
  have hu (i) : scaleParam (δ m (η i)) (u i) = g i := scale_back _ (delta_ne hm' (hη i))
  have hb : ∀ᶠ i in atTop, recoverAt w d (η i) (u i) = (z i).val := by
    filter_upwards [heq] with i hi
    exact recover_eq hm' hk hr (hη i) w d (u i) (z i) (by rw [hu i];exact hi)
  have hf : ∀ᶠ i in atTop, output w d (η i,u i) = target y := by
    filter_upwards [hb] with i hi
    rw [output_iff hm' (hη i) hk hr,hi]
    exact (z i).property
  have hi := regular_normal hm hd hx (size_encode hm' hk hr d x) ht
  obtain ⟨F,hF,h⟩ := rescale w hm hd x (target y) hi
  have hh := he.prodMk_nhds hg
  let a : Param n m k r := (x.1,x.2.1,F (angle d m,x))
  have hu' : Tendsto u atTop (𝓝 a) := by
    refine hg.fst_nhds.prodMk_nhds (hg.snd_nhds.fst_nhds.prodMk_nhds ?_)
    apply (hF.continuousAt.tendsto.comp hh).congr'
    filter_upwards [hh.eventually h,hf] with i h₁ h₂
    exact h₁ (u i) (sinh_right (hη i)) (hu i).symm h₂
  refine ⟨a,u,?_,?_,hu',hf,hb⟩
  · exact Prod.ext rfl (Prod.ext rfl (by simp [scaleParam,hx]))
  exact tendsto_nhds_unique ((output_at w hm hd a).continuousAt.tendsto.comp
    (he.prodMk_nhds hu')) (tendsto_const_nhds.congr' (hf.mono fun _ h => h.symm))

end XXZ.Step61.Chart

end
section
-- Unique

/-! Exact local uniqueness in the scaled and the original coordinates. -/
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {w : Normal n m k r} {η : ℕ → ℂ} {y : Limit.Point n}

theorem one_limit (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    {x a b : Param n m k r} (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (ha : scaleParam 0 a = x) (hb : scaleParam 0 b = x)
    (he : output w d (angle d m,a) = output w d (angle d m,b)) : a=b := by
  have hx : x.2.2 = 0 := by rw [←ha];simp [scaleParam]
  have hi := regular_normal hm hd hx (size_encode (by omega) hk hr d x) ht
  rw [affine_output hm hd w a,affine_output hm hd w b,ha,hb] at he
  have h₁ := congrArg Prod.fst (ha.trans hb.symm)
  have h₂ := congrArg (fun v => v.2.1) (ha.trans hb.symm)
  exact Prod.ext h₁ (Prod.ext h₂ (hi (add_left_cancel he)))

theorem regular_solution (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hsite : Limit.RegularAt (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k) k y)
    (a : Param n m k r) (ht : TransverseAt d (monic a.1) (first a.2.1) (companion d a) w)
    (ho : output w d (angle d m,a) = target y) :
    ∀ v : Param n m k r, HasDerivAt (fun z : ℂ => output w d (angle d m,a + z • v)) 0 0 →
      v=0 := by
  obtain ⟨U,hu,he⟩ := correction hm hd
  rw [output_site hm hd hk hr hu he] at ho
  let g := Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k
  let x : Limit.Solutions g y := ⟨encodeInput w d U a,fun i => congrFun (target_inj n ho) i⟩
  obtain ⟨hs,hg⟩ := hsite.2 x
  have hf : Limit.monicValue 0 (2*k) x.val = centerPolynomial a.2.1 :=
    (encoded (by omega) hk hr hu w d a).2.1
  have hc : ∀ i, MvPolynomial.eval a.2.1 (atCenter k r i) =
      Limit.segment n k r x.val i := by
    intro i
    rw [← Limit.f_segment x.val r k i hr,hf,atCenter,centerPolynomial_low]
  have hb := ((center_restriction hr).2 _ (hg r hr)).2 _ hc
  exact regular_out hm hd hk hr w hu he a hs.1 hb.1 ht

theorem scaled_solution (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hsite : Limit.RegularAt (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k) k y)
    (he : Tendsto η atTop (𝓝 (angle d m)))
    {x : Param n m k r} (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (a : Param n m k r) (ha : scaleParam 0 a = x)
    (ho : output w d (angle d m,a) = target y) :
    ∃ g : ℕ → Param n m k r, Tendsto g atTop (𝓝 a) ∧
      (∀ᶠ i in atTop, output w d (η i,g i) = target y) ∧
      ∀ u : ℕ → Param n m k r, Tendsto u atTop (𝓝 a) →
        (∀ᶠ i in atTop, output w d (η i,u i) = target y) →
        ∀ᶠ i in atTop, u i = g i := by
  subst x
  exact invert_seq (output_at w hm hd a)
    (by rw [param_dim (by omega) hk hr];simp [Limit.Point,Limit.Id,finrank_pi])
    (regular_solution hm hd hk hr hsite a ht ho) he
    (by rw [ho];exact tendsto_const_nhds)

theorem unique_fibre (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hsite : Limit.RegularAt (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k) k y)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (x : Param n m k r) (hx : x.2.2 = 0)
    (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (hc : IsCoprime (first x.2.1) (second ordinary x.2.1))
    (z z' : ∀ i, Nearby.At m r y (η i))
    (hz : Tendsto (fun i => measured m r (z i)) atTop (𝓝 (raw w d (angle d m,x))))
    (hz' : Tendsto (fun i => measured m r (z' i)) atTop (𝓝 (raw w d (angle d m,x)))) :
    ∀ᶠ i in atTop, z i=z' i := by
  obtain ⟨a,u,ha,ho,hu,he₁,h₁⟩ := exhaust hm hd hk hr hη he w x hx ht hc z hz
  obtain ⟨b,v,hb,hp,hv,he₂,h₂⟩ := exhaust hm hd hk hr hη he w x hx ht hc z' hz'
  obtain rfl := one_limit hm hd hk hr ht ha hb (ho.trans hp.symm)
  obtain ⟨g,-,-,hg⟩ := scaled_solution hm hd hk hr hsite he ht a ha ho
  filter_upwards [hg u hu he₁,hg v hv he₂,h₁,h₂] with i hi hj hq hr'
  exact Subtype.ext (by rw [←hq,←hr',hi,hj])

end XXZ.Step61.Chart

end

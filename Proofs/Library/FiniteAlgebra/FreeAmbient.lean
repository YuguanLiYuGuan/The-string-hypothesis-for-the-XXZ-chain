import XXZ.PhaseThreeFreeExclusion
import XXZ.PhaseThreeHeight
section
-- PhaseThreeFreeAmbientRoot

/-! Step 60 free point §§2,4. Ordered-site coordinates can be
used directly for analytic continuation. At zero shifts the
numerator in the equation H=0 is
(1+t)^(2n+1)−(1−t)^(2n+1); its derivative is nonzero at
the labelled roots. We need the local uniqueness as well as the
existence of the labelled analytic roots. -/
noncomputable section
open Polynomial Filter Complex Function
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting Physical
variable {n : ℕ}

theorem implicit_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {P : E × ℂ → ℂ} {a : E} {b : ℂ}
    (ha : AnalyticAt ℂ P (a,b)) (he : P (a,b) = 0)
    (hn : fderiv ℂ P (a,b) (0,1) ≠ 0) :
    ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = b ∧
      (∀ᶠ z in 𝓝 a, P (z,f z) = 0) ∧
      ∀ᶠ z in 𝓝 (a,b), P z = 0 → z.2 = f z.1 := by
  let H (p : E × ℂ) := (p.1,P p)
  let d := fderiv ℂ P (a,b)
  let D : (E × ℂ) →L[ℂ] (E × ℂ) := (ContinuousLinearMap.fst ℂ E ℂ).prod d
  have hD : HasStrictFDerivAt H D (a,b) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨x,y⟩ hv
    have hx : x = 0 := congrArg Prod.fst hv
    subst x
    have hy : d (0,y) = 0 := congrArg Prod.snd hv
    have hf : (0,y) = y • ((0:E),1) := by simp
    rw [hf,map_smul,smul_eq_mul,mul_eq_zero] at hy
    simp [hy.resolve_right hn]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hI : HasStrictFDerivAt H (i : (E × ℂ) →L[ℂ] (E × ℂ)) (a,b) := hD
  let u := hI.toOpenPartialHomeomorph H
  have hs : (a,b) ∈ u.source := hI.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt ℂ H (a,b) := analyticAt_fst.prod ha
  have hi : AnalyticAt ℂ (u.symm : E × ℂ → E × ℂ) (H (a,b)) :=
    u.analyticAt_symm' hs hH hI.hasFDerivAt.fderiv
  have hh : H (a,b) = (a,0) := Prod.ext rfl he
  rw [hh] at hi
  let f := fun z : E => (u.symm (z,0)).2
  have hpair : AnalyticAt ℂ (fun z : E => (z,(0:ℂ))) a := analyticAt_id.prod analyticAt_const
  have hfirst : AnalyticAt ℂ f a := analyticAt_snd.comp (hi.comp (f := fun z : E => (z,0)) hpair)
  have hbase := u.left_inv hs
  change u.symm (H (a,b)) = (a,b) at hbase
  rw [hh] at hbase
  refine ⟨f,hfirst,congrArg Prod.snd hbase,?_,?_⟩
  · have ht := u.open_target.mem_nhds (u.map_source hs)
    change u.target ∈ 𝓝 (H (a,b)) at ht
    rw [hh] at ht
    have hc : ContinuousAt (fun z : E => (z,(0:ℂ))) a := by fun_prop
    filter_upwards [hc.preimage_mem_nhds ht] with z hz
    have hp : H (u.symm (z,0)) = (z,0) := u.right_inv hz
    have hp1 : (u.symm (z,0)).1 = z := congrArg Prod.fst hp
    change P (z, (u.symm (z,0)).2) = 0
    exact (congrArg (fun t => P (t,(u.symm (z,0)).2)) hp1.symm).trans (congrArg Prod.snd hp)

  filter_upwards [u.open_source.mem_nhds hs] with z hz h
  have h₁ : H z = (z.1,0) := Prod.ext rfl h
  have h₂ : u.symm (H z) = z := u.left_inv hz
  rw [h₁] at h₂
  exact (congrArg Prod.snd h₂).symm

def equation (θ : FcSite n) (v : ℂ) :=
  (1+cosh (2*v))*prescribed θ (-cosh (2*v)) -
  (1-cosh (2*v))*prescribed θ (cosh (2*v))

theorem equation_iff (θ : FcSite n) (v : Physical.Path) :
    equation θ (v.u 0) = 0 ↔ v.total θ 0 = 0 := by
  rw [←v.zero_total,hpart,div_eq_zero_iff,or_iff_left (mul_ne_zero two_ne_zero v.nonzero_T)]
  rfl

theorem prescribed_zero (t : ℂ) : prescribed (0 : FcSite n) t = (1-t)^(2*n) := by
  simp only [prescribed,s,eval_pow,eval_sub,eval_X,eval_C,Pi.zero_apply,sinh_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←mul_pow,show (2:ℂ)*((t-1)/2) = -(1-t) by ring,(even_two_mul n).neg_pow]

theorem equation_zero (v : ℂ) :
    equation (0 : FcSite n) v = (1+cosh (2*v))^(2*n+1) - (1-cosh (2*v))^(2*n+1) := by
  rw [equation,prescribed_zero,prescribed_zero,sub_neg_eq_add,pow_succ',pow_succ']

theorem equation_analytic (v : ℂ) :
    AnalyticAt ℂ (fun r : FcSite n × ℂ => equation r.1 r.2) (0,v) := by
  have hp {w : FcSite n × ℂ → ℂ} (hw : AnalyticAt ℂ w (0,v)) :
      AnalyticAt ℂ (fun r => prescribed r.1 (w r)) (0,v) := by
    simp only [prescribed,s,eval_prod,eval_sub,eval_X,eval_C]
    refine analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun j _ => ?_)
    have h : AnalyticAt ℂ (fun r : FcSite n × ℂ => r.1 j) (0,v) :=
      analyticAt_pi_iff.mp analyticAt_fst j
    exact ((hw.sub analyticAt_const).div_const).sub ((analyticAt_sinh.comp h).pow 2)
  have ht : AnalyticAt ℂ (fun r : FcSite n × ℂ => cosh (2*r.2)) (0,v) :=
    analyticAt_cosh.comp (analyticAt_const.mul analyticAt_snd)
  exact ((analyticAt_const.add ht).mul (hp ht.neg)).sub
    ((analyticAt_const.sub ht).mul (hp ht))

theorem equation_slope {v : Physical.Path}
    (he : equation (0 : FcSite n) (v.u 0) = 0)
    (hn : v.V 0 ≠ 0) :
    fderiv ℂ (fun r : FcSite n × ℂ => equation r.1 r.2) (0,v.u 0) (0,1) ≠ 0 := by
  let x := v.u 0
  let t := cosh (2*x)
  have hd : 1-t^2 ≠ 0 := by rw [show 1-t^2 = v.V 0^2 from v.rel.symm];exact pow_ne_zero _ hn
  have hu : 1+t ≠ 0 := by
    intro h
    apply hd
    linear_combination (1-t)*h
  have hv : sinh (2*x) ≠ 0 := by
    intro h
    apply hd
    unfold t
    have e := cosh_sq_sub_sinh_sq (2*x)
    rw [h] at e
    linear_combination -e
  rw [equation_zero,pow_succ',pow_succ'] at he
  have hs : (1+t)^(2*n) + (1-t)^(2*n) ≠ 0 := by
    intro h
    apply mul_ne_zero two_ne_zero (pow_ne_zero (2*n) hu)
    change (1+t)*(1+t)^(2*n)-(1-t)*(1-t)^(2*n) = 0 at he
    linear_combination he + (1-t)*h
  let m : ℂ := (2*n+1 : ℕ)
  have hv' : HasDerivAt (fun z => equation (0:FcSite n) z)
      (m*((1+t)^(2*n)+(1-t)^(2*n))*(sinh (2*x)*2)) x := by
    have hcosh : HasDerivAt (fun z => cosh (2*z)) (sinh (2*x)*2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2:ℂ)).ccosh
    simp only [equation_zero]
    convert (((hcosh.const_add 1).pow (2*n+1)).sub
      ((hcosh.const_sub 1).pow (2*n+1))) using 1
    unfold m t
    simp only [Nat.add_sub_cancel]
    ring
  have hh := ((equation_analytic (n:=n) x).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f:=fun z : ℂ => ((0:FcSite n),z)) x
    ((hasDerivAt_const x (0:FcSite n)).prodMk (hasDerivAt_id' x))).unique hv'
  exact hh.trans_ne (mul_ne_zero (mul_ne_zero (show m ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hs)
    (mul_ne_zero hv two_ne_zero))

end XXZ.Step60.Free.Sites
end
end
section
-- PhaseThreeFreeAmbientData

/-! Step 60 free point §§2,4. Continue the free nodes and
the single nodes simultaneously in ordered site shifts θ.
The label of the occupied mode in each single pair chooses
its analytic square root. On the curves of §4, the single
roots and their polynomial will remain fixed. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

structure Ambient (M : F.Motion i q) where
  path : FcSite n → Fin n → Physical.Path
  origin : ∀ j, path 0 j = M.path (F.base i) j
  η : ∀ θ j, (path θ j).η = q.path.η
  analytic : ∀ j, AnalyticAt ℂ (fun θ => (path θ j).u 0) 0
  total : ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j, (path θ j).total θ 0 = 0
  unique : ∀ j, ∀ᶠ r : FcSite n × ℂ in 𝓝 (0,(path 0 j).u 0),
    Sites.equation r.1 r.2 = 0 → r.2 = (path r.1 j).u 0

theorem ambient_one (M : F.Motion i q) (j : Fin n) :
    ∃ w : FcSite n → Physical.Path, w 0 = M.path (F.base i) j ∧
      (∀ θ, (w θ).η = q.path.η) ∧ AnalyticAt ℂ (fun θ => (w θ).u 0) 0 ∧
      (∀ᶠ θ in 𝓝 (0:FcSite n), (w θ).total θ 0 = 0) ∧
      ∀ᶠ r : FcSite n × ℂ in 𝓝 (0,(w 0).u 0),
        Sites.equation r.1 r.2 = 0 → r.2 = (w r.1).u 0 := by
  let v := M.path (F.base i) j
  have he : Sites.equation (0:FcSite n) (v.u 0) = 0 :=
    (Sites.equation_iff _ _).mpr ((v.zero_total _).mp (M.cancel_base j))
  obtain ⟨f,hf,h₀,h,h'⟩ := Sites.implicit_unique (P:=fun r : FcSite n × ℂ =>
    Sites.equation r.1 r.2) (Sites.equation_analytic _) he
      (Sites.equation_slope (v:=v) he (M.nearby.self_of_nhds.2 j))
  obtain ⟨w,hw,hη,_,hu⟩ := Sites.translate v (d:=fun θ => f θ - v.u 0)
    (hf.sub analyticAt_const) (sub_eq_zero.mpr h₀)
  have hh : ∀ᶠ θ in 𝓝 (0:FcSite n), (w θ).u 0 = f θ := by
    filter_upwards [hu] with θ hθ
    rw [hθ];ring
  refine ⟨w,hw,fun θ => (hη θ).trans (M.η _ _),hf.congr (hh.mono fun _ h => h.symm),?_,?_⟩
  · filter_upwards [hh,h] with θ hθ hr
    rw [←Sites.equation_iff,hθ];exact hr
  rw [hw]
  filter_upwards [h',(continuousAt_fst (p:=((0:FcSite n),v.u 0))).tendsto.eventually hh]
    with r hr hs he
  exact (hr he).trans hs.symm

theorem ambient_exists (M : F.Motion i q) : Nonempty M.Ambient := by
  choose w hw hη ha ht hu using M.ambient_one
  exact ⟨⟨fun θ j => w j θ,hw,fun θ j => hη j θ,ha,eventually_all.mpr ht,hu⟩⟩

namespace Ambient
variable (A : M.Ambient)

def w (θ : FcSite n) (j : Fin n) := (A.path θ j).V 0
def x (θ : FcSite n) (j : Fin n) := A.w θ j ^ 2
def y (θ : FcSite n) (k : Fin (2*n)) := signedNode p k /
  FreeFrame.root p (pairOf p k) * A.w θ (pairOf p k)
def s (θ : FcSite n) (j : Fin n) := if j ∈ F.freeSet i then squared p j else A.x θ j
def D (θ : FcSite n) := nodal (F.singleSet i) (A.y θ)
def f (θ : FcSite n) := nodal (F.freeSet i) (A.x θ)
def u (θ : FcSite n) : F.Params i := ODE.low (F.doublesCount i) (A.f θ)
def K (θ : FcSite n) := q.path.defect θ (A.D θ)
def T (θ : FcSite n) (j : Fin n) := (A.path θ j).transfer θ 0

theorem w_zero (j) : A.w 0 j = FreeFrame.root p j := by
  rw [w,A.origin,Motion.path,M.at_base];rfl

theorem x_zero : A.x 0 = squared p := by
  funext j
  rw [x,A.w_zero];rfl

theorem root_ne (p : Pairing n) (j) : FreeFrame.root p j ≠ 0 := by
  intro h
  apply squared_ne p j
  change FreeFrame.root p j ^ 2 = 0
  rw [h];norm_num

theorem y_zero : A.y 0 = signedNode p := by
  funext k
  rw [y,A.w_zero,div_mul_cancel₀ _ (root_ne _ _)]

theorem D_zero : A.D 0 = F.singlePoly i := by
  rw [D,A.y_zero];rfl

theorem signed_sq (p : Pairing n) (k : Fin (2*n)) :
    signedNode p k ^ 2 = squared p (pairOf p k) := by
  rw [squared,mode,signedNode_sq,signedNode_sq,pair_pairOf_apply]

theorem y_sq (θ k) : A.y θ k ^ 2 = A.x θ (pairOf p k) := by
  rw [y,mul_pow,div_pow,signed_sq]
  change squared p (pairOf p k) / squared p (pairOf p k) * _ = _
  rw [div_self (squared_ne _ _),one_mul];rfl

theorem aw (j) : AnalyticAt ℂ (fun θ => A.w θ j) 0 := by
  simp only [w,Physical.Path.V,A.η]
  exact Complex.analyticAt_cosh.comp ((analyticAt_const.mul (A.analytic j)).add analyticAt_const)

theorem ax (j) : AnalyticAt ℂ (fun θ => A.x θ j) 0 := (A.aw j).pow 2

theorem ay (k) : AnalyticAt ℂ (fun θ => A.y θ k) 0 := analyticAt_const.mul (A.aw _)

theorem asingle (j) : AnalyticAt ℂ (fun θ => A.s θ j) 0 := by
  by_cases hj : j ∈ F.freeSet i
  · simp only [s,ite_eq_left hj];exact analyticAt_const
  simp only [s,ite_eq_right hj];exact A.ax j

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientRegular

/-! Step 60 free point §§2,4. All denominator checks for the
moving singles needed by the lifting and the auxiliary transfer.
The opposite sign of each single remains unoccupied. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

namespace Ambient
variable (A : M.Ambient)

theorem nodal_analytic {ι : Type} [DecidableEq ι] {x : FcSite n → ι → ℂ} (B : Finset ι)
    (hd : ∀ j, AnalyticAt ℂ (fun a => x a j) 0)
    (k : ℕ) : AnalyticAt ℂ (fun a => (nodal B (x a)).coeff k) 0 := by
  induction B using Finset.induction_on generalizing k with
  | empty => exact analyticAt_const
  | @insert i s hi ih =>
    simp only [nodal_insert_eq_nodal hi,sub_mul,coeff_sub,coeff_C_mul]
    refine AnalyticAt.sub ?_ ((hd i).mul (ih k))
    cases k with
    | zero => simp only [coeff_X_mul_zero]; exact analyticAt_const
    | succ k => simpa only [coeff_X_mul] using ih k

theorem au (k) : AnalyticAt ℂ (fun θ => A.u θ k) 0 :=
  nodal_analytic _ A.ax _

theorem evalD {z : FcSite n → ℂ} (hz : AnalyticAt ℂ z 0) :
    AnalyticAt ℂ (fun θ => (A.D θ).eval (z θ)) 0 := by
  simp only [D,eval_nodal]
  exact Finset.analyticAt_fun_prod _ fun k _ => hz.sub (A.ay k)

theorem probe_ne : (A.D 0).eval (q.path.V 0) ≠ 0 := by
  rw [A.D_zero]
  exact q.fixed.nodal_ne p _

theorem nearby : ∀ᶠ u in 𝓝 (0:FcSite n), Function.Injective (A.x u) ∧
    (∀ j, A.w u j ≠ 0) := by
  have hw (j) : ContinuousAt (fun u => A.w u j) 0 :=
    (A.aw j).continuousAt
  have hn (j) : A.w 0 j ≠ 0 := by
    intro h
    apply squared_ne p j
    rw [←A.x_zero,x,h]
    norm_num
  have hi : Function.Injective (A.x 0) := by rw [A.x_zero];exact squared_injective p
  have hp (j k) : ∀ᶠ u in 𝓝 (0:FcSite n), A.x u j = A.x u k → j = k := by
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    have h' : ContinuousAt (fun u => A.x u j-A.x u k) 0 :=
      ((hw j).pow 2).sub ((hw k).pow 2)
    filter_upwards [h'.eventually_ne (sub_ne_zero.mpr (hi.ne he))] with u hu
    exact fun e => (hu (sub_eq_zero.mpr e)).elim
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hp j)),
    eventually_all.mpr (fun j => (hw j).eventually_ne (hn j))] with u h h'
  exact ⟨fun _ _ => h _ _,h'⟩

theorem signs :
    ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j ∈ (F.freeSet i)ᶜ, ∃ z : ℂ,
      z^2 = A.x θ j ∧ (A.D θ).eval z = 0 ∧ (A.D θ).eval (-z) ≠ 0 := by
  apply ((F.freeSet i)ᶜ).eventually_all.mpr
  intro j hj
  obtain ⟨z,hz,h₀,ho⟩ := F.sign_exists i j (mem_compl.mp hj)
  have hex : ∃ k ∈ F.singleSet i, signedNode p k = z := by
    by_contra! h
    exact eval_nodal_not_at_node (v:=signedNode p) (s:=F.singleSet i)
      (fun k hk hk' => h k hk hk'.symm) h₀
  obtain ⟨k,hk,h⟩ := hex
  have he : pairOf p k = j :=
    squared_injective p (by rw [←signed_sq,h,hz])
  have hne : (A.D 0).eval (-A.y 0 k) ≠ 0 := by rw [A.D_zero,A.y_zero,h];exact ho
  filter_upwards [(A.evalD (A.ay k).neg).continuousAt.tendsto.eventually_ne hne]
    with θ hθ
  exact ⟨A.y θ k,by rw [A.y_sq,he],eval_nodal_at_node hk,hθ⟩

theorem free :
    ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j ∈ F.freeSet i,
      (A.D θ).eval (A.w θ j) ≠ 0 ∧ (A.D θ).eval (-A.w θ j) ≠ 0 := by
  apply (F.freeSet i).eventually_all.mpr
  intro j hj
  have h : (A.D 0).eval (A.w 0 j) ≠ 0 ∧ (A.D 0).eval (-A.w 0 j) ≠ 0 := by
    rw [A.D_zero,A.w_zero];exact F.single_ne i j hj
  exact ((A.evalD (A.aw j)).continuousAt.tendsto.eventually_ne h.1).and
    ((A.evalD (A.aw j).neg).continuousAt.tendsto.eventually_ne h.2)

theorem compatible :
    ∀ᶠ θ in 𝓝 (0:FcSite n), ∃ g : Lifting.Nodes n, Lifting.Conditions g (F.freeSet i) θ
      (F.doublesCount i) (A.u θ) (A.s θ) (A.D θ) (A.f θ) := by
  filter_upwards [A.free,A.total,A.nearby,A.signs] with θ h he h' hs
  have aux (j : Fin n) : ∃ w : ℂ, w^2 = A.x θ j ∧
      (j ∉ F.freeSet i → (A.D θ).eval w = 0 ∧ (A.D θ).eval (-w) ≠ 0) ∧
      (j ∈ F.freeSet i → (A.D θ).eval w ≠ 0 ∧ (A.D θ).eval (-w) ≠ 0) := by
    by_cases hj : j ∈ F.freeSet i
    · exact ⟨A.w θ j,rfl,fun hn => (hn hj).elim,fun _ => h j hj⟩
    obtain ⟨w,hw,hz⟩ := hs j (mem_compl.mpr hj)
    exact ⟨w,hw,fun _ => hz,fun hn => (hj hn).elim⟩
  choose w hw hz hx using aux
  have hx' : (fun j => w j ^ 2) = A.x θ := funext hw
  let g : Lifting.Nodes n := ⟨w,fun j => (A.path θ j).T 0,
    fun j hv => pow_ne_zero 2 (h'.2 j) ((hw j).symm.trans (by rw [hv];norm_num)),
    fun j => (A.path θ j).nonzero_T,fun j => (hw j).trans (A.path θ j).rel,
    by rw [hx'];exact h'.1⟩
  have hg : g.x = A.x θ := hx'
  refine ⟨g,?_,card_freePairs p (F.σ i),nodal_monic,?_,rfl,?_,hx,?_⟩
  · rw [D,natDegree_nodal]
    exact card_decomp p (F.σ i)
  · rw [hg];rfl
  · intro j hj
    exact ⟨(hz j hj).1,(hz j hj).2,(hw j).trans (by rw [s,ite_eq_right hj])⟩
  exact funext fun j => ((A.path θ j).zero_total θ).mpr (he j)

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientAnalytic

/-! Analyticity of the physical matrices before restriction to
the one-dimensional curves. Reuse Physical.entry and the
entrywise argument of FcPermuteAnalytic. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

namespace Ambient
variable (A : M.Ambient)
open Fusion Complex

private theorem matrix_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : FcSite n → Matrix ι ι ℂ} {z : FcSite n}
    (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  have hf : F = ∑ i, ∑ j, fun t => F t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

theorem sites {v : FcSite n → ℂ} (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun θ => sitePower θ (v θ)) 0 := by
  apply Finset.analyticAt_fun_prod
  intro j _
  have h : AnalyticAt ℂ (fun θ : FcSite n => θ j) 0 := analyticAt_pi_iff.mp analyticAt_id j
  exact ((analyticAt_sinh.comp hv).pow 2).sub ((analyticAt_sinh.comp h).pow 2)

theorem transfer {v : FcSite n → Physical.Path}
    (hu : AnalyticAt ℂ (fun θ => (v θ).u 0) 0)
    (hη : AnalyticAt ℂ (fun θ => (v θ).η 0) 0) :
    AnalyticAt ℂ (fun θ => (v θ).transfer θ 0) 0 := by
  have h : AnalyticAt ℂ (fun θ => (v θ).scale n 0) 0 :=
    ((analyticAt_sinh.comp hη).div (analyticAt_sinh.comp (hu.add hη)) (v 0).nu).pow _
  apply h.smul
  exact matrix_site (Physical.entry n hη (v 0).nz (δ:=id) analyticAt_id hu)

theorem analytic_K : AnalyticAt ℂ A.K 0 := by
  have hs (z : ℂ) : AnalyticAt ℂ (fun θ : FcSite n => sitePower θ z) 0 :=
    sites (v:=fun _ => z) analyticAt_const
  have ht : AnalyticAt ℂ (fun θ : FcSite n => q.path.total θ 0) 0 :=
    (analyticAt_const.mul (analyticAt_const.mul (hs _))).add
      (analyticAt_const.mul (analyticAt_const.mul (hs _)))
  have hp := transfer (n:=n) (v:=fun _ => q.path) analyticAt_const analyticAt_const
  have hm := A.evalD (z:=fun _ => -q.path.V 0) analyticAt_const
  have hd := A.evalD (z:=fun _ => q.path.V 0) analyticAt_const
  exact hp.sub (((ht.mul hm).div hd A.probe_ne).smul analyticAt_const)

theorem analytic_T (j) : AnalyticAt ℂ (fun θ => A.T θ j) 0 := by
  apply transfer (v:=fun θ => A.path θ j) (A.analytic j)
  simp only [A.η]
  exact analyticAt_const

theorem analytic_main (j) : AnalyticAt ℂ (fun θ => (A.path θ j).A θ 0) 0 := by
  let v := fun θ => A.path θ j
  have hu : AnalyticAt ℂ (fun θ => (v θ).u 0) 0 := A.analytic j
  have hη : AnalyticAt ℂ (fun θ => (v θ).η 0) 0 := by
    simp only [v,A.η];exact analyticAt_const
  have h : AnalyticAt ℂ (fun θ => (v θ).scale n 0) 0 :=
    ((analyticAt_sinh.comp hη).div (analyticAt_sinh.comp (hu.add hη)) (v 0).nu).pow _
  have hd : AnalyticAt ℂ (fun θ => normDen n ((v θ).η 0) ((v θ).u 0)) 0 :=
    (analyticAt_sinh.comp (((analyticAt_const (v := (2:ℂ))).mul hu).add hη)).mul
      ((analyticAt_sinh.comp hη).pow _)
  exact (h.div hd ((v 0).den_ne n)).mul ((((analyticAt_const (v := (2:ℂ))).mul
    (analyticAt_sinh.comp (hu.add hη))).mul (analyticAt_cosh.comp hu)).mul (sites (hu.add hη)))

theorem main_ne :
    ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j, (A.path θ j).A θ 0 ≠ 0 := by
  apply eventually_all.mpr
  intro j
  have hs := sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm
  have he : (A.path 0 j).A (0:FcSite n) 0 = fixedA (sample p j) := by
    rw [A.origin,Motion.path]
    exact (M.fixed _).A hs n
  apply (A.analytic_main j).continuousAt.tendsto.eventually_ne
  rw [he,fixedA]
  exact div_ne_zero (by norm_num) hs

theorem imaginary_eta (v : Physical.Path) : conj (v.η 0) = -v.η 0 := by
  have he : exp (v.η 0) = -exp (-(v.η 0)) := by
    rw [←cosh_add_sinh,←cosh_sub_sinh,v.cosh_zero_coord]
    ring
  have hr := congrArg norm he
  rw [norm_neg,norm_exp,norm_exp,neg_re,Real.exp_eq_exp] at hr
  exact Complex.ext (by rw [conj_re,neg_re];exact hr) (by simp)
  

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientCount

/-! Free point §4. For purely imaginary site shifts the reflection
identity supplies semisimplicity at zero. The lift at X=0 is
applied off the analytic exceptional set of Exclude.Test. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

namespace Ambient
variable (A : M.Ambient)

abbrev Exception (F : FreeFrame p) (i : Word n) (q : Probe p) :=
  Exclude.Test (F.doublesCount i) (squared p) (q.path.V 0 ^ 2)

def value (E : Exception F i q) (θ : FcSite n) := E.value (A.s θ) (A.u θ)

theorem analytic_value (E : Exception F i q) : AnalyticAt ℂ (A.value E) 0 :=
  E.analytic (s:=A.s) (u:=A.u) A.asingle A.au

theorem semi : ∀ᶠ θ in 𝓝 (0:FcSite n), Reflection.Imaginary θ →
    ∀ j, Compression.AtZero (A.T θ j) := by
  filter_upwards [Reflection.imaginary (2*n) n q.path.nz (imaginary_eta q.path)]
    with θ h hi j
  rw [T,Physical.Path.transfer,A.η]
  exact Reflection.scaled _ (h hi _)

set_option maxHeartbeats 800000 in
theorem count (E : Exception F i q) : ∀ᶠ θ in 𝓝 (0:FcSite n),
    Reflection.Imaginary θ → A.value E θ ≠ 0 →
    Compression.Many (F.doublesCount i) (F.freeSet i) (A.K θ) (A.T θ) := by
  have hpr := (A.evalD (z:=fun _ => q.path.V 0) analyticAt_const).continuousAt.tendsto.eventually_ne
    A.probe_ne
  filter_upwards [A.semi,A.compatible,A.main_ne,A.total,A.nearby,A.free,hpr,
    Paired.near_zero n q.path.nz] with θ hs he hm h₀ hx hd hr hθ hi hv
  obtain ⟨g,hg⟩ := he
  obtain ⟨hf,hl,h⟩ := E.ok (A.s θ) (A.u θ) hv
  refine Compression.from_states (F.freeSet i) θ (A.path θ)
    q.path (A.D θ) (card_freePairs p (F.σ i)) hx.1 hx.2
    hr (fun j hj => ⟨hm j,hd j hj⟩) (fun j _ => h₀ j) hf ?_ (fun j _ => hs hi j)
  intro P R hp
  have hdeg : (A.f θ).degree = ↑(2*F.doublesCount i) := by
    rw [f,degree_nodal,freeSet,card_freePairs];rfl
  have ha := h _ P R hdeg hg.coordinates hp
  obtain ⟨V⟩ := hl g _ _ _ _ hg P R hp
  have hu (j) (hj : j ∈ F.freeSet i) : P.eval (A.x θ j) ≠ 0 :=
    hp.node_ne ha (pow_ne_zero 2 (hx.2 j)) (eval_nodal_at_node hj) (ODE.simple hx.1 hj)
  exact ⟨V.state hθ (fun _ _ => A.η _ _) ha.1 hu⟩

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientCurve

/-! Step 60 free point §§2,4. Restrict the multivariate
identities to the ordered curves. Local uniqueness in the
spectral parameter identifies both the labels of the roots
and the matrices themselves. A single such curve witnesses
that the exceptional analytic function is not identically zero. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

namespace Ambient
variable (A : M.Ambient)

variable {a : F.Params i} {hn : 0<n} {ζ : ℂ} (H : M.Arc a hn ζ)

theorem path_eq :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, (A.path (H.θ t) j).u 0 = (M.path (along a t) j).u 0 := by
  apply eventually_all.mpr
  intro j
  have hu := (Arc.pair_analytic (M:=M) (a:=a) hn j).2
  have hv : AnalyticAt ℂ (fun t => (M.path (along a t) j).u 0) 0 :=
    hu.comp (f:=fun t : ℂ => (t,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
  have ht : Tendsto (fun t => (H.θ t,(M.path (along a t) j).u 0)) (𝓝 (0:ℂ))
      (𝓝 (0,(A.path 0 j).u 0)) := by
    have h := (H.analytic.prod hv).continuousAt.tendsto
    simpa only [H.zero,along_zero hn,A.origin] using h
  filter_upwards [ht.eventually (A.unique j),H.total] with t ht' hh
  exact (ht' ((Sites.equation_iff _ _).mpr (hh j))).symm

theorem restrict :
    ∀ᶠ t in 𝓝 (0:ℂ), A.s (H.θ t) = squared p ∧ A.u (H.θ t) = along a t ∧
      A.K (H.θ t) = H.K t ∧ A.T (H.θ t) = H.T t := by
  filter_upwards [A.path_eq H,(along_limit hn a).eventually M.coordinates] with t he hc
  have hw (j) : A.w (H.θ t) j = M.w (along a t) j := by
    simp only [w,Motion.w,Physical.Path.V,he,A.η,Motion.path,M.η]
  have hw' (j) (hj : j ∉ F.freeSet i) : A.w (H.θ t) j = FreeFrame.root p j := by
    rw [hw,Motion.w,Motion.path,M.constant (mode p j)
      (by rw [mode,pair_pairOf_apply];exact hj),M.at_base]
    rfl
  have hy (k) (hk : k ∈ F.singleSet i) : A.y (H.θ t) k = signedNode p k := by
    rw [y,hw' _ (pair_pairOf_singles p (F.σ i) hk),div_mul_cancel₀ _ (root_ne _ _)]
  have hD : A.D (H.θ t) = F.singlePoly i := by
    unfold D singlePoly nodal
    exact Finset.prod_congr rfl fun k hk => by rw [hy k hk]
  have hx : A.x (H.θ t) = M.x (along a t) := by
    funext j
    rw [x,hw];rfl
  refine ⟨?_,?_,?_,?_⟩
  · funext j
    unfold s
    split
    · rfl
    next hj => rw [x,hw' j hj];rfl
  · rw [u,f,hx];exact hc
  · rw [K,hD];rfl
  funext j
  simp only [T,Arc.T,Physical.Path.transfer,Physical.Path.scale,A.η,he,Motion.path,M.η]

theorem frequent (hn : 0<n) (E : Exception F i q) :
    ∃ᶠ θ in 𝓝 (0:FcSite n), A.value E θ ≠ 0 := by
  obtain ⟨a,ha⟩ := (Recovery.line_avoid (F.base i) (2*(2*n)) E.base_ne).nonempty
  have hζ := Complex.isPrimitiveRoot_exp (2*(2*n)) (by omega)
  obtain ⟨H⟩ := M.arc_exists a hn hζ
  have ht : Tendsto H.θ (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have h := H.analytic.continuousAt.tendsto
    rw [H.zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  change ∀ᶠ t in 𝓝[≠] (0:ℂ), MvPolynomial.eval (along a t) E.base ≠ 0 at ha
  filter_upwards [ha,(A.restrict H).filter_mono nhdsWithin_le_nhds] with t h h'
  rw [value,h'.1,h'.2.1,←E.base_value];exact h

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientLarge

/-! Step 60 free point §4. With K the defect of the auxiliary
transfer, R=(K+R₀ L₀)⁻¹ R₀ is analytic for all ordered shifts
near zero. Continue K R=0 and Tⱼ R=0 from the purely imaginary
shifts. Since L₀ R₀=1 the range of R has the required dimension.
This uses only the homogeneous separation of the probe, even at
points where the perturbed probe alone does not separate labels. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q}

namespace Ambient
variable (A : M.Ambient)
open XXZ.Step60.Free.Cycle

-- Cycle.analytic_mul and analytic_inverse with ordered site parameters.
section

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem analytic_mul {B : FcSite n → Matrix ι κ ℂ} {A : FcSite n → Matrix κ σ ℂ}
    (hB : AnalyticAt ℂ B 0) (hA : AnalyticAt ℂ A 0) :
    AnalyticAt ℂ (fun t => B t * A t) 0 := by
  classical
  have h (i : ι) (j : σ) : AnalyticAt ℂ (fun t => (B t * A t) i j) 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.univ.analyticAt_fun_sum fun k _ => AnalyticAt.mul
      (((Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.analyticAt _).comp hB)
      (((Matrix.entryLinearMap ℂ ℂ k j).toContinuousLinearMap.analyticAt _).comp hA)
  have hf : (fun t => B t * A t) =
      ∑ i, ∑ j, fun t => (B t * A t) i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

variable [DecidableEq ι] [DecidableEq κ]

theorem analytic_inverse {A : FcSite n → Matrix ι ι ℂ} (h : AnalyticAt ℂ A 0)
    (hu : IsUnit (A 0).det) : AnalyticAt ℂ (fun t => (A t)⁻¹) 0 := by
  have h₀ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse (𝕜:=ℂ) h₀.unit).comp_of_eq (f:=A) h rfl

theorem unit_near {A : FcSite n → Matrix ι ι ℂ} (h : AnalyticAt ℂ A 0)
    (hu : IsUnit (A 0).det) : ∀ᶠ t in 𝓝 (0:FcSite n), IsUnit (A t).det := by
  have he := (continuous_id.matrix_det :
    Continuous (Matrix.det : Matrix ι ι ℂ → ℂ)).continuousAt.comp h.continuousAt
  exact (he.tendsto.eventually_ne (isUnit_iff_ne_zero.mp hu)).mono
    fun _ h => isUnit_iff_ne_zero.mpr h


end

def shift (θ : FcSite n) := Project.shift (F.leftFrame i) (F.rightFrame i) (A.K θ)
def right (θ : FcSite n) := Project.right (F.leftFrame i) (F.rightFrame i) (A.K θ)

theorem shift_unit : IsUnit (A.shift 0).det := by
  rw [shift,K,A.D_zero]
  exact F.shifted_unit i q

theorem shift_analytic : AnalyticAt ℂ A.shift 0 := A.analytic_K.add analyticAt_const

theorem right_analytic : AnalyticAt ℂ A.right 0 :=
  analytic_mul (analytic_inverse A.shift_analytic A.shift_unit) analyticAt_const

theorem near_unit : ∀ᶠ θ in 𝓝 (0:FcSite n), IsUnit (A.shift θ).det :=
  unit_near A.shift_analytic A.shift_unit

set_option maxHeartbeats 700000 in
theorem identities (hn : 0<n) :
    ∀ᶠ θ in 𝓝 (0:FcSite n), A.K θ * A.right θ = 0 ∧
      ∀ j ∈ F.freeSet i, A.T θ j * A.right θ = 0 := by
  obtain ⟨E⟩ := Exclude.test_exists (F.doublesCount i) (squared p) (q.path.V 0 ^ 2)
  have hp := A.analytic_value E
  have hne := A.frequent hn E
  have hk : ∀ᶠ θ in 𝓝 (0:FcSite n), A.K θ * A.right θ = 0 := by
    apply Reflection.outside_zero (analytic_mul A.analytic_K A.right_analytic) hp hne
    filter_upwards [A.near_unit,A.count E] with θ hu hc hi he
    obtain ⟨W,hd,h,_⟩ := hc hi he
    exact Project.kill hu hd h h
  have ht : ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j ∈ F.freeSet i, A.T θ j * A.right θ = 0 := by
    apply (F.freeSet i).eventually_all.mpr
    intro j hj
    apply Reflection.outside_zero (analytic_mul (A.analytic_T j) A.right_analytic) hp hne
    filter_upwards [A.near_unit,A.count E] with θ hu hc hi he
    obtain ⟨W,hd,h,h'⟩ := hc hi he
    exact Project.kill hu hd h (h' j hj)
  exact hk.and ht

theorem large (hn : 0<n) :
    ∀ᶠ θ in 𝓝 (0:FcSite n), Compression.Many (F.doublesCount i) (F.freeSet i) (A.K θ) (A.T θ) := by
  filter_upwards [A.near_unit,A.identities hn] with θ hu he
  let R := A.right θ
  have hR : A.shift θ * R = F.rightFrame i := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have hi : Function.Injective R.mulVecLin := by
    intro x y h
    change R *ᵥ x = R *ᵥ y at h
    have h' := congrArg (fun z => F.leftFrame i *ᵥ (A.shift θ *ᵥ z)) h
    simpa only [mulVec_mulVec,hR,F.base_pair,one_mulVec] using h'
  have hd : Fintype.card (F.Row i) ≤ Module.finrank ℂ (LinearMap.range R.mulVecLin) := by
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have hk (B : FcMat n) (h : B * R = 0) : ∀ x ∈ LinearMap.range R.mulVecLin, B *ᵥ x = 0 := by
    rintro _ ⟨x,rfl⟩
    change B *ᵥ (R *ᵥ x) = 0
    rw [mulVec_mulVec,h,zero_mulVec]
  exact ⟨_,hd,hk _ he.1,fun j hj => hk _ (he.2 j hj)⟩

include A in
theorem large_on_curve {a : F.Params i} {hn : 0<n} {ζ : ℂ} (H : M.Arc a hn ζ) :
    ∀ᶠ t in 𝓝 (0:ℂ), H.Large t := by
  have ht := H.analytic.continuousAt.tendsto
  rw [H.zero] at ht
  filter_upwards [ht.eventually (A.large hn),A.restrict H] with t h he
  rw [he.2.2.1,he.2.2.2] at h
  exact h

end Ambient
end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeAmbientFinish

/-! Free point, step60_free §§1–5. All positive sizes have
the required kernels on the ordered curves. Apply the previously
proved product estimate and the arithmetic leading bound. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step60.Free

theorem rank_all {n : ℕ} (hn : 0<n) : RankAt n := by
  obtain ⟨Y⟩ := movingFamily_exists n
  refine ⟨Y,hn,fun i _ a _ => ?_⟩
  obtain ⟨A⟩ := (Y.M i).ambient_exists
  have hζ := Complex.isPrimitiveRoot_exp (2*(2*n)) (by omega)
  obtain ⟨H⟩ := (Y.M i).arc_exists a hn hζ
  exact ⟨_,hζ,H,((A.large_on_curve H).filter_mono nhdsWithin_le_nhds).frequently⟩

theorem ranks : ∀ᶠ n in atTop, RankAt n :=
  (eventually_gt_atTop 0).mono fun _ hn => rank_all hn

theorem testProducts : TestProducts := rank_testProducts ranks

open Arithmetic Step22 in
theorem free_log :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * Step33.dimR n * lengthR n * Real.log (2 * lengthR n) :=
  rank_log ranks

open Arithmetic Step22 in
theorem free_limits :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  rank_limits ranks leading_all

end XXZ.Step60.Free
end
end

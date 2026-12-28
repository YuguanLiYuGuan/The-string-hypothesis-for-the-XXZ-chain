import XXZ.PhaseThreeFreeSites
section
-- PhaseThreeFreeMotionRoot

/-! Step 60, free point §2. Adapt FcLiftedPencil's
exists_analytic_implicit_simple_root to a finite-dimensional
parameter. The last variable remains a complex scalar. -/
noncomputable section
open Polynomial Filter Function Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting
theorem implicit_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {P : E × ℂ → ℂ} {a : E} {b : ℂ}
    (ha : AnalyticAt ℂ P (a,b)) (he : P (a,b) = 0)
    (hn : fderiv ℂ P (a,b) (0,1) ≠ 0) :
    ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = b ∧
      (∀ᶠ z in 𝓝 a, P (z,f z) = 0) := by
  let H (p : E × ℂ) := (p.1,P p)
  let d := fderiv ℂ P (a,b)
  let D : (E × ℂ) →L[ℂ] (E × ℂ) := (ContinuousLinearMap.fst ℂ E ℂ).prod d
  have hD : HasStrictFDerivAt H D (a,b) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Injective D := by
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
  refine ⟨f,hfirst,congrArg Prod.snd hbase,?_⟩
  · have ht := u.open_target.mem_nhds (u.map_source hs)
    change u.target ∈ 𝓝 (H (a,b)) at ht
    rw [hh] at ht
    have hc : ContinuousAt (fun z : E => (z,(0:ℂ))) a := by fun_prop
    filter_upwards [hc.preimage_mem_nhds ht] with z hz
    have hp : H (u.symm (z,0)) = (z,0) := u.right_inv hz
    have hp1 : (u.symm (z,0)).1 = z := congrArg Prod.fst hp
    change P (z, (u.symm (z,0)).2) = 0
    exact (congrArg (fun t => P (t,(u.symm (z,0)).2)) hp1.symm).trans (congrArg Prod.snd hp)

variable {b n : ℕ}

theorem head_low (u : Index b → ℂ) : ODE.low b (head (flatten u)) = u := by
  funext i
  have h := input_low (b+b) 1 (flatten u) (finSumFinEquiv i)
  rw [flatten,Function.comp_apply,Equiv.symm_apply_apply] at h
  exact h

theorem low_head {f : ℂ[X]} (hm : f.Monic) (hd : f.natDegree = 2*b) :
    head (flatten (ODE.low b f)) = f := by
  rw [two_mul] at hd
  convert head_coeff hm hd using 2
  funext i
  simp [flatten,ODE.low,Step61.Auxiliary.eqIndex]

theorem low_of_roots (u : Index b → ℂ) (J : Finset (Fin n)) (w : Fin n → ℂ)
    (hc : J.card = 2*b) (hi : Injective w)
    (h : ∀ j ∈ J, (head (flatten u)).eval (w j) = 0) :
    ODE.low b (nodal J w) = u := by
  let f := head (flatten u)
  have hm := head_monic (flatten u)
  have hd : f.degree = ↑J.card := by
    rw [degree_eq_natDegree hm.1.ne_zero,hm.2,hc,two_mul]
  have he : f = nodal J w := by
    apply sub_eq_zero.mp
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := J) hi.injOn ?_ ?_
    · exact (degree_sub_lt_left (hd.trans degree_nodal.symm) hm.1.ne_zero
        (hm.1.leadingCoeff.trans nodal_monic.leadingCoeff.symm)).trans_eq hd
    intro j hj
    rw [eval_sub,h j hj,eval_nodal_at_node hj,sub_zero]
  rw [←he]
  exact head_low _

end XXZ.Step60.Free.Sites
end
end
section
-- PhaseThreeFreeMotionPath

/-! Step 60, free point §§2–3. Continue each simple root by
varying the rapidity u at X=0. The derivative of cosh²(2u+η)
is nonzero here by the two nonvanishing conditions on the
spectral node. Away from X=0 use a constant translation of
the original path. This preserves its normalization at the centre. -/
noncomputable section
open Polynomial Filter Complex
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting Physical
variable {b : ℕ}

theorem shift_root (v : Physical.Path) (x : Index b → ℂ)
    (he : (head (flatten x)).eval (v.V 0 ^ 2) = 0)
    (hs : (derivative (head (flatten x))).eval (v.V 0 ^ 2) ≠ 0)
    (hn : v.V 0 ≠ 0) :
    ∃ d : (Index b → ℂ) → ℂ, AnalyticAt ℂ d x ∧ d x = 0 ∧
      ∀ᶠ u in 𝓝 x, (head (flatten u)).eval (cosh (2*(v.u 0+d u)+v.η 0)^2) = 0 := by
  let H (p : (Index b → ℂ) × ℂ) :=
    (head (flatten p.1)).eval (cosh (2*(v.u 0+p.2)+v.η 0)^2)
  have ha : AnalyticAt ℂ H (x,0) := by
    apply analytic_input _ _ (d := fun r : (Index b → ℂ) × ℂ => flatten r.1)
    · exact fun i => analytic_coord analyticAt_fst (finSumFinEquiv.symm i)
    exact (analyticAt_cosh.comp ((analyticAt_const.mul
      (analyticAt_const.add analyticAt_snd)).add analyticAt_const)).pow 2
  have hr : H (x,0) = 0 := by simpa [H,Physical.Path.V] using he
  have hv : HasDerivAt (fun z : ℂ => H (x,z))
      ((derivative (head (flatten x))).eval (v.V 0^2) *
        (2 * v.V 0 * (sinh (2*v.u 0+v.η 0)*2))) 0 := by
    simpa [H,Physical.Path.V] using! ((head (flatten x)).hasDerivAt _).comp (0:ℂ)
      (((((hasDerivAt_id' (0:ℂ)).const_add (v.u 0)).const_mul 2).add_const
        (v.η 0)).ccosh.pow 2)
  have hD := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun z : ℂ => (x,z)) 0
    ((hasDerivAt_const (0:ℂ) x).prodMk (hasDerivAt_id' 0))).unique hv
  exact implicit_root ha hr (hD.trans_ne (mul_ne_zero hs
    (mul_ne_zero (mul_ne_zero two_ne_zero hn) (mul_ne_zero v.nd two_ne_zero))))

private theorem path_eq {v w : Physical.Path} (h : v.η = w.η) (h' : v.u = w.u) : v = w := by
  cases v
  cases w
  congr

theorem translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : Physical.Path) {x : E} {d : E → ℂ} (ha : AnalyticAt ℂ d x) (h0 : d x = 0) :
    ∃ w : E → Physical.Path, w x = v ∧ (∀ u, (w u).η = v.η) ∧
      AnalyticAt ℂ (fun r : E × ℂ => (w r.1).u r.2) (x,0) ∧
      ∀ᶠ u in 𝓝 x, (w u).u = fun z => v.u z+d u := by
  classical
  let valid (u : E) := sinh (v.u 0+d u+v.η 0) ≠ 0 ∧
    sinh (2*(v.u 0+d u)+v.η 0) ≠ 0
  have hv : ∀ᶠ u in 𝓝 x, valid u := by
    have ht := ha.continuousAt
    exact ((continuous_sinh.continuousAt.comp ((continuousAt_const.add ht).add
      continuousAt_const)).eventually_ne (by simpa [h0] using v.nu)).and
      ((continuous_sinh.continuousAt.comp ((continuousAt_const.mul (continuousAt_const.add ht)).add
        continuousAt_const)).eventually_ne (by simpa [h0] using v.nd))
  let w (u : E) : Physical.Path := if h : valid u then
    ⟨v.η,fun z => v.u z+d u,v.coord,v.hη,v.hu.add analyticAt_const,v.nz,h.1,h.2⟩ else v
  have hh : ∀ᶠ u in 𝓝 x, (w u).u = fun z => v.u z+d u := by
    filter_upwards [hv] with u hu
    simp only [w,dite_eq_left hu]
  have hη (u) : (w u).η = v.η := by unfold w;split <;> rfl
  refine ⟨w,path_eq (hη x) ?_,hη,?_,hh⟩
  · rw [hh.self_of_nhds,h0];simp
  have ht : AnalyticAt ℂ (fun r : E × ℂ => v.u r.2 + d r.1) (x,0) :=
    (AnalyticAt.fun_comp_of_eq (g := v.u) (f := Prod.snd) v.hu analyticAt_snd rfl).add
      (AnalyticAt.fun_comp_of_eq (g := d) (f := Prod.fst) ha analyticAt_fst rfl)
  refine ht.congr ?_
  filter_upwards [(continuousAt_fst (p := (x,(0:ℂ)))).tendsto.eventually hh] with u hu
  exact (congrFun hu u.2).symm

end XXZ.Step60.Free.Sites
end
end
section
-- PhaseThreeFreeMotionBundle

/-! Step 60, free point §§2–4. Vary the roots in the free
pairs. Spectral paths for all single modes are kept fixed. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.FreeFrame
open Step33 Step34 Step37 Step37.FcWronskian Lifting Physical
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p)

structure Motion (i : Word n) (q : Probe p) where
  v : F.Params i → Fin (2*n) → Physical.Path
  fixed : ∀ k, (v (F.base i) k).Fixed (point p k)
  η : ∀ u k, (v u k).η = q.path.η
  analytic : ∀ k, AnalyticAt ℂ (fun r : F.Params i × ℂ => (v r.1 k).u r.2) (F.base i,0)
  constant : ∀ k, pairOf p k ∉ F.freeSet i → ∀ u, v u k = v (F.base i) k
  root : ∀ j ∈ F.freeSet i, ∀ᶠ u in 𝓝 (F.base i),
    (head (flatten u)).eval ((v u (mode p j)).V 0 ^ 2) = 0

theorem motion_one (i : Word n) (k : Fin (2*n)) (v : Physical.Path)
    (hv : v.Fixed (point p k)) :
    ∃ w : F.Params i → Physical.Path, w (F.base i) = v ∧ (∀ u, (w u).η = v.η) ∧
    AnalyticAt ℂ (fun r : F.Params i × ℂ => (w r.1).u r.2) (F.base i,0) ∧
    (pairOf p k ∉ F.freeSet i → ∀ u, w u = v) ∧
    (pairOf p k ∈ F.freeSet i → ∀ᶠ u in 𝓝 (F.base i),
      (head (flatten u)).eval ((w u).V 0 ^ 2) = 0) := by
  by_cases hk : pairOf p k ∈ F.freeSet i
  · have hval : v.V 0 = signedNode p k :=
      (hv.arguments (point_spec p k).numerator_ne).2.trans (point_spec p k).fixed_w.symm
    have hx : v.V 0 ^ 2 = squared p (pairOf p k) := by
      rw [hval,squared,mode,signedNode_sq,signedNode_sq,pair_pairOf_apply]
    have hf : head (flatten (F.base i)) = F.nodePoly i := by
      refine Sites.low_head (b := F.doublesCount i) nodal_monic ?_
      rw [nodePoly,natDegree_nodal,freeSet,card_freePairs];rfl
    have he : (head (flatten (F.base i))).eval (v.V 0 ^ 2) = 0 := by
      rw [hf,hx];exact eval_nodal_at_node hk
    have hs : (derivative (head (flatten (F.base i)))).eval (v.V 0 ^ 2) ≠ 0 := by
      rw [hf,hx];exact ODE.simple (squared_injective p) hk
    have hn : v.V 0 ≠ 0 := by
      intro h
      apply squared_ne p (pairOf p k)
      rw [←hx,h];norm_num
    obtain ⟨d,ha,h₀,hr⟩ := Sites.shift_root v (F.base i) he hs hn
    obtain ⟨w,hw,hη,hu,hh⟩ := Sites.translate v ha h₀
    refine ⟨w,hw,hη,hu,fun h => (h hk).elim,fun _ => ?_⟩
    filter_upwards [hr,hh] with u hru hhu
    rw [Physical.Path.V,hhu,hη]
    exact hru
  exact ⟨fun _ => v,rfl,fun _ => rfl,AnalyticAt.fun_comp_of_eq
    (g := v.u) (f := Prod.snd) v.hu analyticAt_snd rfl,fun _ _ => rfl,fun h => (hk h).elim⟩

theorem motion_exists (q : Probe p) (i : Word n)
    (hh : ∀ z : ℂ, 1+z^2 ≠ 0 → z^2 ≠ 1 →
      ∃ v : Physical.Path, v.η = q.path.η ∧ v.Fixed z) :
    Nonempty (F.Motion i q) := by
  choose v he hv using fun k => hh (point p k) (point_spec p k).numerator_ne (point_spec p k).sq_ne
  choose w hw hη ha hc hr using fun k => F.motion_one i k (v k) (hv k)
  refine ⟨⟨fun u k => w k u,fun k => ?_,fun u k => (hη k u).trans (he k),ha,
    fun k hk u => (hc k hk u).trans (hw k).symm,fun j hj => hr (mode p j) ?_⟩⟩
  · rw [hw];exact hv _
  rw [mode,pair_pairOf_apply];exact hj

end XXZ.Step60.Free.FreeFrame
end
end
section
-- PhaseThreeFreeMotionData

/-! Step 60, free point §§2–4. Apply the site interpolation to
the moving spectral paths. The coordinates, cancellation and
regularity of all scalar functions hold in a full neighbourhood. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Lifting Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  (M : F.Motion i q)

def path (u : F.Params i) (j : Fin n) := M.v u (mode p j)
def w (u : F.Params i) (j : Fin n) := (M.path u j).V 0
def x (u : F.Params i) (j : Fin n) := M.w u j ^ 2
def t (u : F.Params i) (j : Fin n) := (M.path u j).T 0
def θ (u : F.Params i) := Sites.shifts (M.t u)

theorem at_base (k) : (M.v (F.base i) k).V 0 = signedNode p k :=
  ((M.fixed k).arguments (point_spec p k).numerator_ne).2.trans (point_spec p k).fixed_w.symm

theorem base_sq : M.x (F.base i) = squared p := by
  funext j
  rw [x,w,path,M.at_base];rfl

theorem analytic_eta (k) :
    AnalyticAt ℂ (fun r : F.Params i × ℂ => (M.v r.1 k).η r.2) (F.base i,0) := by
  simp only [M.η]
  exact AnalyticAt.fun_comp_of_eq (g := q.path.η) (f := Prod.snd) q.path.hη analyticAt_snd rfl

theorem analytic_args (k) :
    AnalyticAt ℂ (fun u => (M.v u k).T 0) (F.base i) ∧
    AnalyticAt ℂ (fun u => (M.v u k).V 0) (F.base i) := by
  have ha : AnalyticAt ℂ (fun u : F.Params i => (u,(0:ℂ))) (F.base i) :=
    analyticAt_id.prod analyticAt_const
  have h := (analyticAt_const (v := (2:ℂ))).mul (M.analytic k)
  exact ⟨(Complex.analyticAt_cosh.comp h).comp (f := fun u : F.Params i => (u,0)) ha,
    (Complex.analyticAt_cosh.comp (h.add (M.analytic_eta k))).comp
      (f := fun u : F.Params i => (u,0)) ha⟩

theorem nearby : ∀ᶠ u in 𝓝 (F.base i), Function.Injective (M.x u) ∧
    (∀ j, M.w u j ≠ 0) := by
  have hw (j) : ContinuousAt (fun u => M.w u j) (F.base i) :=
    (M.analytic_args (mode p j)).2.continuousAt
  have hn (j) : M.w (F.base i) j ≠ 0 := by
    intro h
    apply squared_ne p j
    rw [←M.base_sq,x,h]
    norm_num
  have hi : Function.Injective (M.x (F.base i)) := by rw [M.base_sq];exact squared_injective p
  have hp (j k) : ∀ᶠ u in 𝓝 (F.base i), M.x u j = M.x u k → j = k := by
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    have h' : ContinuousAt (fun u => M.x u j-M.x u k) (F.base i) :=
      ((hw j).pow 2).sub ((hw k).pow 2)
    filter_upwards [h'.eventually_ne (sub_ne_zero.mpr (hi.ne he))] with u hu
    exact fun e => (hu (sub_eq_zero.mpr e)).elim
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hp j)),
    eventually_all.mpr (fun j => (hw j).eventually_ne (hn j))] with u h h'
  exact ⟨fun _ _ => h _ _,h'⟩

theorem distinct : ∀ᶠ u in 𝓝 (F.base i), Function.Injective (Sites.points (M.t u)) := by
  filter_upwards [M.nearby] with u h
  let g : Lifting.Nodes n := ⟨M.w u,M.t u,h.2,fun j => (M.path u j).nonzero_T,
    fun j => (M.path u j).rel,h.1⟩
  intro a b he
  apply g.point_injective
  change (g.point a-1)/2 = (g.point b-1)/2 at he
  linear_combination 2*he

theorem cancel_base (j) : Sites.atZero n (M.t (F.base i) j) = 0 :=
  Sites.centre_cancel _ (M.fixed (mode p j)) (point_spec p _).root (point_spec p _).sq_ne

theorem centre : M.θ (F.base i) = 0 := Sites.shifts_zero M.cancel_base

theorem continuous : ContinuousAt M.θ (F.base i) :=
  Sites.shifts_continuous (t := M.t) (fun j => (M.analytic_args (mode p j)).1)
    (fun j => (M.path _ j).nonzero_T) M.distinct.self_of_nhds M.cancel_base

theorem coordinates : ∀ᶠ u in 𝓝 (F.base i),
    ODE.low (F.doublesCount i) (nodal (F.freeSet i) (M.x u)) = u := by
  filter_upwards [M.nearby,(F.freeSet i).eventually_all.mpr M.root] with u h hr
  exact Sites.low_of_roots u _ _ (card_freePairs p (F.σ i)) h.1 hr

theorem total : ∀ᶠ u in 𝓝 (F.base i), ∀ j, (M.path u j).total (M.θ u) 0 = 0 := by
  filter_upwards [M.distinct] with u hu
  intro j
  exact ((M.path u j).zero_total (M.θ u)).mp
    (Sites.cancel (M.t u) hu j (M.path u j).nonzero_T)

end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeMotionLeft

/-! Step 60, free point §4. For the constructed shifts and paths
there remain two issues of matrix analysis. One needs a left
frame which annihilates the transfers at all free nodes, and
differentiability of the compressed X derivatives with respect
to the independent coefficients of f. -/
noncomputable section
open Polynomial Matrix Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Lifting Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  (M : F.Motion i q)

theorem differential :
    ∀ᶠ u in 𝓝 (F.base i), (∀ k, DifferentiableAt ℂ (fun c => (M.v c k).V 0) u) ∧
      ∀ j, DifferentiableAt ℂ (fun c => (M.path c j).T 0) u ∧
        DifferentiableAt ℂ (fun c => (M.path c j).A (M.θ c) 0) u ∧
        DifferentiableAt ℂ (fun c => deriv ((M.path c j).total (M.θ c)) 0) u := by
  have hc := Sites.coordinates_analytic (t := M.t) (fun j => (M.analytic_args (mode p j)).1)
    (fun j => (M.path _ j).nonzero_T) M.distinct.self_of_nhds
  have hv (k) : ∀ᶠ u in 𝓝 (F.base i), DifferentiableAt ℂ (fun c => (M.v c k).V 0) u :=
    (M.analytic_args k).2.eventually_analyticAt.mono fun _ h => h.differentiableAt
  refine (eventually_all.mpr hv).and (eventually_all.mpr fun j => ?_)
  obtain ⟨ht,_,ha,hs⟩ := Sites.scalar_analytic (t := M.t) (v := fun c => M.path c j)
    (M.analytic_eta (mode p j)) (M.analytic (mode p j)) hc
  filter_upwards [ht.eventually_analyticAt,ha.eventually_analyticAt,hs.eventually_analyticAt]
    with u h₁ h₂ h₃
  exact ⟨h₁.differentiableAt,h₂.differentiableAt,h₃.differentiableAt⟩

structure Left where
  L : F.Params i → Matrix (F.Row i) (Word n) ℂ
  base : L (F.base i) = F.leftFrame i
  continuous : ContinuousAt L (F.base i)
  scalar : ∀ᶠ u in 𝓝 (F.base i), ∀ j ∈ F.freeSet i, L u * (M.path u j).transfer (M.θ u) 0 = 0
  smooth : ∀ᶠ u in 𝓝 (F.base i), ∀ j ∈ F.freeSet i,
    DifferentiableAt ℂ (fun c => L c * deriv ((M.path c j).transfer (M.θ c)) 0 *
      F.movingRight i q (M.θ c) (L c)) u

def sites (A : M.Left) : F.PhysicalSites i where
  θ := M.θ
  paths := M.v
  probe := fun _ => q.path
  L := A.L
  R := fun u => F.movingRight i q (M.θ u) (A.L u)
  centre := M.centre
  fixed := M.fixed
  left := A.base
  right := by rw [M.centre,A.base,F.movingRight_zero]
  smooth := by
    filter_upwards [M.differential,A.smooth] with u hu hu'
    exact ⟨hu.1,fun j hj =>
      ⟨(hu.2 j).1,(hu.2 j).2.1,(hu.2 j).2.2,hu' j hj⟩⟩

theorem fixed_D (A : M.Left) (u : F.Params i) : (M.sites A).D u = F.singlePoly i := by
  rw [PhysicalSites.D,singlePoly,nodal_eq,nodal_eq]
  refine prod_congr rfl fun k hk => ?_
  have he := M.constant k (pair_pairOf_singles p (F.σ i) hk) u
  change X-C ((M.v u k).V 0) = X-C _
  rw [he,M.at_base]

theorem common (A : M.Left) :
    ∀ᶠ u in 𝓝 (F.base i), (M.sites A).Common (q.path.V 0) u := by
  have hk := F.movingRight_kernel i q M.θ A.L M.continuous A.continuous M.centre A.base
  filter_upwards [M.coordinates,M.total,hk,A.scalar] with u hu ht hu' hs
  refine ⟨hu,M.fixed_D A u,?_,ht,rfl,rfl,fun j _ => M.η _ _,?_,hs⟩
  · intro j hj
    change (M.v u (mode p j)).V 0 ^ 2 = squared p j
    rw [M.constant (mode p j) (by rw [mode,pair_pairOf_apply];exact hj),M.at_base]
    rfl
  intro v hv
  rw [M.fixed_D] at hv
  exact hu' v hv

theorem centre_ok (A : M.Left) : (M.sites A).Centre (q.path.V 0) := by
  refine ⟨?_,M.continuous⟩
  rw [M.fixed_D]
  exact q.fixed.nodal_ne p _

end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeMotionFinal

/-! Step 60, free point §§4–6. The complete list of scalar
data and the auxiliary transfer are constructed. State the
two remaining matrix conditions on the actual family. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ}

structure MovingFamily (n : ℕ) where
  p : Pairing n
  F : FreeFrame p
  q : Probe p
  M : ∀ i, F.Motion i q

theorem movingFamily_exists (n : ℕ) : Nonempty (MovingFamily n) := by
  let p : Pairing n := Fintype.equivOfCardEq (by simp [mul_comm])
  obtain ⟨F⟩ := freeFrame_exists p
  obtain ⟨q,hq⟩ := probe_exists p
  exact ⟨⟨p,F,q,fun i => Classical.choice (F.motion_exists q i hq)⟩⟩

theorem MovingFamily.no_doubles (Y : MovingFamily n) (i : Word n)
    (hz : Y.F.doublesCount i = 0) : Nonempty (Y.M i).Left := by
  have he : Y.F.freeSet i = ∅ := by
    rw [← Finset.card_eq_zero,FreeFrame.freeSet,card_freePairs]
    change 2 * Y.F.doublesCount i = 0
    rw [hz,mul_zero]
  exact ⟨⟨fun _ => Y.F.leftFrame i,rfl,continuousAt_const,
    Eventually.of_forall fun _ _ h => (by simp [he] at h),
    Eventually.of_forall fun _ _ h => (by simp [he] at h)⟩⟩

def FramesAt (n : ℕ) : Prop :=
  ∃ Y : MovingFamily n, ∀ i, 0 < Y.F.doublesCount i → Nonempty (Y.M i).Left

theorem FramesAt.common (h : FramesAt n) : CommonAt n := by
  obtain ⟨Y,h⟩ := h
  refine ⟨Y.p,Y.F,fun i => ?_⟩
  obtain ⟨A⟩ := (Nat.eq_zero_or_pos (Y.F.doublesCount i)).elim (Y.no_doubles i) (h i)
  exact ⟨(Y.M i).sites A,Y.q.path.V 0,(Y.M i).centre_ok A,
    Filter.mem_of_superset ((Y.M i).common A) subset_closure⟩

theorem frames_testProducts (h : ∀ᶠ n in atTop, FramesAt n) : TestProducts :=
  common_testProducts (h.mono fun _ hn => hn.common)

open Arithmetic Step22 in
theorem frames_log (h : ∀ᶠ n in atTop, FramesAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  common_log (h.mono fun _ hn => hn.common)

open Arithmetic Step22 in
theorem frames_limits (h : ∀ᶠ n in atTop, FramesAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  common_limits (h.mono fun _ hn => hn.common) hl

end XXZ.Step60.Free
end
end

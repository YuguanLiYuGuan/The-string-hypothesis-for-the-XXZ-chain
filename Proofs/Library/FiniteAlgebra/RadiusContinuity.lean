import XXZ.PhaseThreeRadiusStrict
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Perfect
import Mathlib.Topology.MetricSpace.Equicontinuity
/-! Continuity of the angle, from ../lean/XXZ/ (4.19).
    FusionAngularPhaseContinuity and FusionPhysical{PhaseDomain,SelectedProduct,
    AngularPolynomials,AngularContinuation}. Use Arithmetic.Exterior.descend
    for arbitrary orderings, and specialize the selected product to -z at zero. -/
noncomputable section
open Set Metric Polynomial
open scoped BoundedContinuousFunction
namespace XXZ.FusionAngularPhaseContinuity

private theorem unique {Y:Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {d:ℕ} (hd:0<d) {f g D:Y→ℂ} (hf:Continuous f) (hg:Continuous g)
    (nz:∀y,f y≠0) {y₀:Y} (base:g y₀=f y₀)
    (dense:Dense {y|D y≠0}) (row:∀y,g y^d*D y=f y^d*D y) : g=f := by
  classical
  have eq:EqOn (fun y=>g y^d) (fun y=>f y^d) {y|D y≠0}:=fun y hy=>mul_right_cancel₀ hy (row y)
  have powers (y:Y):g y^d=f y^d:=eq.closure (hg.pow d) (hf.pow d) (dense y)
  let S:=nthRootsFinset d (1:ℂ)
  let ratio:=fun y=>g y/f y
  have image:MapsTo ratio univ (S:Set ℂ):=by
    intro y _
    apply (mem_nthRootsFinset hd (1:ℂ)).mpr
    rw [div_pow,powers,div_self (pow_ne_zero _ (nz y))]
  have cont:Continuous ratio:=hg.div hf nz
  funext y
  have same:ratio y=ratio y₀:=isPreconnected_univ.constant_of_mapsTo S.finite_toSet.isDiscrete cont.continuousOn image (mem_univ _) (mem_univ _)
  change g y/f y=g y₀/f y₀ at same
  rw [base,div_self (nz _),div_eq_iff (nz _),one_mul] at same
  exact same

/-- The normalized root of the cleared identity is jointly continuous when its
sections form an equicontinuous, bounded family on a compact connected space.
The parameter space need not be compact or metrizable. -/
theorem continuous {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [PreconnectedSpace Y] (φ:X→Y→ℂ) (D N:X×Y→ℂ)
    (d:ℕ) (hd:0<d) (y₀:Y) (base:∀x,φ x y₀=1) (nz:∀x y,φ x y≠0)
    (uniform:Equicontinuous φ) (M:ℝ) (bound:∀x y,‖φ x y‖≤M)
    (cd:∀y,Continuous (fun x=>D (x,y))) (cn:∀y,Continuous (fun x=>N (x,y))) (dense:∀x,Dense {y|D (x,y)≠0})
    (row:∀x y,φ x y^d*D (x,y)=N (x,y)) : Continuous (fun p:X×Y=>φ p.1 p.2) := by
  classical
  let F:X→(Y→ᵇℂ):=fun x=>BoundedContinuousFunction.mkOfCompact ⟨φ x,uniform.continuous x⟩
  let S:=range F
  let K:=closure S
  have choice (g:S):F (Classical.choose g.property)=g.val:=Classical.choose_spec g.property
  have eqc:Equicontinuous (fun (g:S) y=>g.val y):=by
    convert uniform.comp (fun g:S=>Classical.choose g.property) using 1
    funext g y
    exact (congrArg (fun h:Y→ᵇℂ=>h y) (choice g)).symm
  have compact:IsCompact K:=BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) M)
    (isCompact_closedBall _ _) S (by
      rintro g y ⟨x,rfl⟩
      simpa only [mem_closedBall,dist_zero_right] using! bound x y) eqc
  let :CompactSpace K:=isCompact_iff_compactSpace.mp compact
  let G:X→K:=fun x=>⟨F x,subset_closure (mem_range_self x)⟩
  let ev:K→Y→ℂ:=fun g y=>g.val y
  have ce (y:Y):Continuous (fun p:X×K=>ev p.2 y):=
    (continuous_eval_const y).comp (continuous_subtype_val.comp continuous_snd)
  let graph : Set (X×K):={p|ev p.2 y₀=1 ∧ ∀y,ev p.2 y^d*D (p.1,y)=N (p.1,y)}
  have closed:IsClosed graph:=by
    change IsClosed ({p:X×K|ev p.2 y₀=1} ∩ {p:X×K|∀y,ev p.2 y^d*D (p.1,y)=N (p.1,y)})
    apply IsClosed.inter (isClosed_eq (ce _) continuous_const)
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro y
    exact isClosed_eq (((ce y).pow d).mul ((cd y).comp continuous_fst)) ((cn y).comp continuous_fst)
  have iff_graph (x:X) (g:K):(x,g)∈graph ↔ g=G x:=by
    constructor
    · intro pair
      have e:ev g=φ x:=unique hd (uniform.continuous x) g.val.continuous (nz x)
        (pair.1.trans (base x).symm) (dense x) (fun y=>(pair.2 y).trans (row x y).symm)
      apply Subtype.ext
      ext y
      exact congrFun e y
    · rintro rfl
      exact ⟨base x,row x⟩
  have cg:Continuous G:=by
    apply continuous_iff_isClosed.mpr
    intro t ht
    have e:G ⁻¹' t=Prod.fst '' (graph ∩ Prod.snd ⁻¹' t):=by
      ext x
      constructor
      · intro h
        exact ⟨(x,G x),⟨(iff_graph _ _).mpr rfl,h⟩,rfl⟩
      · rintro ⟨⟨z,g⟩,⟨hg,htg⟩,rfl⟩
        exact (iff_graph z g).mp hg ▸ htg
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (closed.inter (ht.preimage continuous_snd))
  exact continuous_eval.comp
    (((continuous_subtype_val.comp cg).comp continuous_fst).prodMk continuous_snd)

end XXZ.FusionAngularPhaseContinuity
end
noncomputable section
open Set Complex Metric Polynomial Filter Topology
namespace XXZ.FusionPhysicalPhaseDomain
open FusionAngularInverse (SmallLog phase Shell)
abbrev Band := {z : ℂ // Shell z}
def anchor : Band := ⟨1,by norm_num [Shell]⟩

instance : CompactSpace Band := by
  apply (isCompact_iff_compactSpace (s:={z:ℂ|Shell z})).mp
  have eq : {z:ℂ | Shell z}=closedBall 0 2 ∩ {z:ℂ | 1/2≤‖z‖} := by
    ext z
    simp [Shell,and_comm]
  change IsCompact {z:ℂ | Shell z}
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

instance : PreconnectedSpace Band := by
  apply (isPreconnected_iff_preconnectedSpace (s:={z:ℂ|Shell z})).mp
  let s : Set (ℝ × ℂ) := Icc (1/2:ℝ) 2 ×ˢ sphere (0:ℂ) 1
  let m (v : ℝ × ℂ) := (v.1:ℂ)*v.2
  have connected : IsPreconnected s := isPreconnected_Icc.prod (isPreconnected_sphere
    (show 1<Module.rank ℝ ℂ by rw [Complex.rank_real_complex];norm_num) _ _)
  have eq : m '' s={z:ℂ | Shell z} := by
    ext z
    constructor
    · rintro ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
      have nw : ‖w‖=1 := by simpa using hw
      have nn : 0≤t := by linarith [ht.1]
      simpa [m,Shell,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn,nw] using ht
    · intro hz
      have sh : Shell z:=hz
      have pos : 0<‖z‖:=by linarith [sh.1]
      have nz : (‖z‖:ℂ)≠0:=by exact_mod_cast pos.ne'
      refine ⟨(‖z‖,z/(‖z‖:ℂ)),⟨sh,?_⟩,?_⟩
      · simp [Complex.norm_real,pos.ne']
      · dsimp [m];field_simp
  change IsPreconnected {z:ℂ | Shell z}
  rw [←eq]
  apply connected.image _ (Continuous.continuousOn ?_)
  dsimp [m]
  fun_prop

theorem ordinary {P : ℂ[X]} (np : P≠0) : Dense {z : Band | P.eval z.val≠0} := by
  classical
  let b : Band := ⟨-1,by norm_num [Shell]⟩
  let  : Nontrivial Band := ⟨anchor,b,fun h => (by norm_num : (1:ℂ)≠ -1) (congrArg Subtype.val h)⟩
  let  (z : Band) : (𝓝[≠] z).NeBot := by
    have t := IsPreconnected.preperfect_of_nontrivial (Set.nontrivial_univ : (univ : Set Band).Nontrivial) isPreconnected_univ z (mem_univ z)
    simpa only [Set.compl_eq_univ_sdiff] using accPt_principal_iff_nhdsWithin.mp t
  let s : Set Band := Subtype.val ⁻¹' (↑P.roots.toFinset : Set ℂ)
  have fin : s.Finite := P.roots.toFinset.finite_toSet.preimage Subtype.val_injective.injOn
  apply (dense_univ.sdiff_finite fin).mono
  intro z hz zz
  apply hz.2
  exact Multiset.mem_toFinset.mpr ((mem_roots np).mpr zz)

theorem equicont {X : Type*} (l : X→ℂ→ℂ) (small : ∀x,SmallLog (l x)) :
    Equicontinuous (fun x (z:Band) => phase (l x) z.val) := by
  intro z
  apply Metric.equicontinuousAt_iff.mpr
  intro ε ep
  refine ⟨ε/2,by linarith,fun w near x => ?_⟩
  have chord:=FusionAngularInverse.chord (small x) z.property w.property
  have tri:=norm_add_le ((phase (l x) z-z.val)-(phase (l x) w-w.val)) (z.val-w.val)
  rw [show (phase (l x) z-z.val-(phase (l x) w-w.val))+(z.val-w.val)=phase (l x) z-phase (l x) w by abel] at tri
  change dist w.val z.val < ε/2 at near
  rw [dist_comm,dist_eq_norm] at near
  rw [dist_eq_norm]
  linarith

theorem bound {l : ℂ→ℂ} (h : SmallLog l) (z : Band) : ‖phase l z.val‖≤3 := by
  have d:=FusionAngularInverse.displacement h z.property
  linarith [norm_sub_norm_le (phase l z.val) z.val,z.property.2]


set_option maxHeartbeats 600000 in
private theorem joint_of_identity {X : Type*} [TopologicalSpace X] (l : X → ℂ → ℂ)
    (small : ∀x, SmallLog (l x)) {d : ℕ} (hd : 0<d) (D N : X × Band → ℂ)
    (cd : ∀z, Continuous (fun x => D (x,z))) (cn : ∀z, Continuous (fun x => N (x,z)))
    (dense : ∀x, Dense {z | D (x,z) ≠ 0})
    (eq : ∀x (z:Band), (phase (l x) z.val)^d * D (x,z) = N (x,z)) :
    Continuous (fun p : X × Band => phase (l p.1) p.2.val) := by
  refine FusionAngularPhaseContinuity.continuous (X:=X) (Y:=Band)
    (fun x (z:Band) => phase (l x) z.val) D N d hd anchor ?_ ?_
    (equicont l small) 3 (fun x => bound (small x)) cd cn dense eq
  · intro x
    simp [phase,anchor]
  · exact fun _ z => mul_ne_zero
      (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le z.property.1)) (exp_ne_zero _)

set_option maxHeartbeats 600000 in
private theorem restrict_band {X : Type*} [TopologicalSpace X] (u : X → ℂ → ℂ)
    (joint : Continuous (fun p : X × Band => u p.1 p.2.val)) :
    ContinuousOn (fun p : X × ℂ => u p.1 p.2) {p | Shell p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let loc (p:{p : X × ℂ // Shell p.2}) : X × Band := (p.val.1,⟨p.val.2,p.property⟩)
  have c : Continuous loc := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact joint.comp c

set_option maxHeartbeats 1000000 in
/-- A normalized physical phase is jointly continuous once its power
satisfies a continuous polynomial identity on the closed band. -/
theorem from_equation {X : Type*} [TopologicalSpace X] (l : X→ℂ→ℂ)
    (small : ∀x,SmallLog (l x)) {d : ℕ} (hd : 0<d) (D N : X→ℂ[X])
    (cd : ∀z:ℂ,Continuous (fun x=>(D x).eval z)) (cn : ∀z:ℂ,Continuous (fun x=>(N x).eval z))
    (dn : ∀x,D x≠0) (eq : ∀x z, Shell z → (phase (l x) z)^d*(D x).eval z=(N x).eval z) :
    ContinuousOn (fun p : X × ℂ => phase (l p.1) p.2) {p | Shell p.2} := by

  apply restrict_band (fun x => phase (l x))
  refine joint_of_identity l small hd (fun p => (D p.1).eval p.2.val)
    (fun p => (N p.1).eval p.2.val) (fun z=>cd z.val) (fun z=>cn z.val) ?_ ?_
  · intro x
    exact ordinary (P:=D x) (dn x)
  · exact fun x z => eq x z.val z.property

end XXZ.FusionPhysicalPhaseDomain
end
noncomputable section
open scoped NNReal
open Set Complex Polynomial Metric Filter Topology
namespace XXZ.FusionPhysicalSelectedProduct
open FusionPhysicalLayerZero FusionPhysicalAnnulus FusionPhysicalShallowShift FusionPhysicalRowInduction
private def weight (g:ℂ→ℂ) (v:ℂ) : ℂ := if 1/3<‖v‖ ∧ ‖v‖<3 then g v else 1

private theorem single (g:ℂ→ℂ) (cg:Continuous g) {q:ℂ} (nq:q≠0) (thin:‖q‖≤1/8) (e:ℤ) (r:ℤ × ℂ)
    (shell:1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    weight g ((actual q r)/q^e)=(if r.1=e then g (rootAt q e r) else 1) ∧
      ContinuousAt (weight g) ((actual q r)/q^e) := by
  have id:actual q r/q^e=rootAt q e r := by
    rw [actual,rootAt,zpow_sub₀ nq];ring
  rw [id]
  have p:=norm_pos_iff.mpr nq
  have powle (i:ℤ) (h:1 ≤ i) : ‖q‖^i≤‖q‖ :=
    by simpa using zpow_le_zpow_right_of_le_one₀ p (show ‖q‖≤1 by linarith) h
  by_cases eq:r.1=e
  · have z:rootAt q e r=r.2:=by simp [rootAt,eq]
    have h:1/3<‖r.2‖ ∧ ‖r.2‖<3:=by constructor <;> linarith [shell.1,shell.2]
    rw [ite_eq_left eq,z]
    refine ⟨ite_eq_left h,cg.continuousAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)] with v hv
    exact ite_eq_left hv
  have far:‖rootAt q e r‖<1/3 ∨ 3<‖rootAt q e r‖ := by
    rw [rootAt,norm_mul,norm_zpow]
    rcases lt_or_gt_of_ne eq with lt|gt
    · right
      have one:=powle (e-r.1) (by omega)
      have inv:‖q‖^(r.1-e)=(‖q‖^(e-r.1))⁻¹:=by rw [←zpow_neg];congr 1;omega
      rw [inv,inv_mul_eq_div,lt_div_iff₀ (zpow_pos p _)]
      linarith [shell.1]
    · left
      have b:=mul_le_mul (powle (r.1-e) (by omega)) shell.2 (norm_nonneg _) p.le
      linarith
  have outside:¬(1/3<‖rootAt q e r‖ ∧ ‖rootAt q e r‖<3) := by rcases far with h|h <;> intro bad <;> linarith [bad.1,bad.2]
  refine ⟨(ite_eq_right outside).trans (ite_eq_right eq).symm,(continuousAt_const (y:=(1:ℂ))).congr_of_eventuallyEq ?_⟩
  rcases far with lo|hi
  · filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds lo)] with v hv
    exact ite_eq_right (fun h=> (not_lt_of_ge hv.le) h.1)
  · filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hi)] with v hv
    exact ite_eq_right (fun h=> (not_lt_of_ge hv.le) h.2)

private theorem prod_marked (g:ℂ→ℂ) (cg:Continuous g) {q:ℂ} (nq:q≠0) (thin:‖q‖≤1/8) (e:ℤ) (xs:Layers)
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    ((selected q e xs).map g).prod=(xs.map fun r=>weight g (actual q r/q^e)).prod := by

  induction xs with
  | nil => simp [selected]
  | cons r xs ih =>
    have h:=single g cg nq thin e r (shell r (by simp))
    have tail:=ih (fun r hr=>shell r (List.mem_cons_of_mem _ hr))
    by_cases eq:r.1=e <;> simp [selected,eq,h.1] at tail ⊢ <;> rw [tail]; simp

/-- Continuity of the layer product follows from the Baxter coefficients,
also at multiple roots. The complete markings can be chosen independently
at each parameter. -/
theorem continuous {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {L:ℕ} (q:Y→ℂ) (A P:Y→ℂ[X]) (xs:Y→Layers) (src:∀y,Source L (q y) (A y) (P y) (xs y))
    (cq:Continuous q) (nq:∀y,q y≠0) (thin:∀y,‖q y‖≤1/8)
    (coeff:∀i,Continuous (fun y=>(A y).coeff i)) (e:ℤ) (g:ℂ→ℂ) (cg:Continuous g) :
    Continuous (fun y=>((selected (q y) e (xs y)).map g).prod) := by
  classical
  refine Arithmetic.Exterior.descend A (fun y=>(src y).monic) (fun y=>(src y).degree) coeff _ ?_
  let f (p:Y × (Fin L→ℂ)) := ∏ i, weight g (p.2 i/(q p.1)^e)
  have id (p:Y × (Fin L→ℂ)) (hp:A p.1=∏ i, (X-C (p.2 i))) :
      ((selected (q p.1) e (xs p.1)).map g).prod=f p := by
    rw [prod_marked g cg (nq _) (thin _) _ _ (src _).shell]
    have roots := (src p.1).marks.trans (by rw [hp,Arithmetic.Exterior.roots_tuple])
    have pr := congrArg (fun m:Multiset ℂ => (m.map (fun v=>weight g (v/(q p.1)^e))).prod) roots
    simpa [f,Finset.prod,Multiset.map_map,List.map_map,Function.comp_def] using pr
  intro p hp
  have cont:ContinuousAt f p:=by
    unfold f ContinuousAt
    apply tendsto_finsetProd
    intro i _
    have root:p.2 i∈(A p.1).roots := by rw [hp,Arithmetic.Exterior.roots_tuple];simp
    rw [←(src p.1).marks] at root
    obtain ⟨r,hr,eq⟩:=List.mem_map.mp (show p.2 i∈(xs p.1).map (actual (q p.1)) from root)
    have localc:= (single g cg (nq p.1) (thin p.1) e r ((src p.1).shell r hr)).2
    rw [eq] at localc
    have pair : ContinuousAt (fun w : Y × (Fin L→ℂ) => w.2 i/(q w.1)^e) p := by
      have den : ContinuousAt (fun w : Y × (Fin L→ℂ) => (q w.1)^e) p :=
        ((cq.comp continuous_fst).continuousAt.zpow₀ e (Or.inl (nq p.1)))
      exact ((continuous_apply i).comp continuous_snd).continuousAt.div den (zpow_ne_zero _ (nq p.1))
    exact localc.tendsto.comp pair.tendsto
  apply cont.continuousWithinAt.congr
  · exact fun v hv=>id v hv
  · exact id p hp

end XXZ.FusionPhysicalSelectedProduct
end
noncomputable section
open Polynomial Set Filter Topology
namespace XXZ.FusionPhysicalAngularPolynomials
open FusionPhysicalAnnulus FusionPhysicalAngularInverse
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalSmallerEndpoint (d)
open FusionAngularInverse (phase Shell)
open FusionPhysicalPositiveEndpoint (endpointNumerator endpointDenominator)
open FusionPhysicalAdjacentTelescope (marked marked_monic)
open FusionPhysicalRowComparison (linear)
open FusionWidePhysical (V)
open FusionPhysicalRowComparison (lin_eval)
open FusionPhysicalAdjacentTelescope (eval_marked)
open FusionPhysicalAngularDifference (extend_shell phase_cont atoms)

def den (L r:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) : ℂ[X] :=
  endpointNumerator L q ((r:ℤ)+1) * endpointDenominator q (-((r:ℤ)+1)) A *
    marked (middleRoots q r xs)

def num (L r:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) : ℂ[X] :=
  -(endpointNumerator L q (-((r:ℤ)+1)) * endpointDenominator q ((r:ℤ)+1) A *
    linear (middleRoots q r xs))

private theorem middle (q:ℂ) (r:ℕ) (xs:Layers) :
    middleRoots q r xs=selected q (r:ℤ) xs ++ selected q ((r:ℤ)+2) xs := rfl

private theorem endpoint {L:ℕ} {q:ℂ} {A:ℂ[X]} (e:ℤ) (y:ℂ) :
    V L q A e y=(endpointNumerator L q e).eval y/(endpointDenominator q e A).eval y := by
  simp [V,endpointNumerator,endpointDenominator,shiftP]

private theorem endpoint_units {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (e:ℤ) :
    (endpointNumerator L q e).eval 0≠0 ∧ (endpointDenominator q e A).eval 0≠0 := by
  simp [endpointNumerator,endpointDenominator,shiftP,src.origin]

private theorem poly_ne {Q:ℂ[X]} (h:Q.eval 0≠0) : Q≠0 := by
  rintro rfl
  exact h (by simp)

theorem nonzero {L r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) : den L r q A xs≠0 :=
  mul_ne_zero (mul_ne_zero (poly_ne (endpoint_units src _).1) (poly_ne (endpoint_units src _).2))
    (marked_monic _).ne_zero

private theorem clear (u v a b m t h:ℂ) (nu:u≠0) (_na:a≠0) (nb:b≠0) (nt:t≠0)
    (eq:(v/b)/(u/a)= -h*(m/t)) : h*(u*b*m)= -(v*a*t) := by
  field_simp [nu,nb,nt] at eq
  linear_combination eq

/-- The physical endpoint ratio, after multiplication by its polynomial denominators.
The identity extends through common zeros and retains their multiplicities. -/
theorem identity {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (ang:Angular L r q A xs J) {y:ℂ} (sh:Shell y) :
    (phase (logarithm L r q xs J) y)^(d q r xs)*(den L r q A xs).eval y=
      (num L r q A xs).eval y := by
  have nz (a:ℂ) (mem:a∈middleRoots q r xs): a≠0 := by
    have z (e:ℤ) (h:a∈selected q e xs) : a≠0 :=
      norm_pos_iff.mp (by linarith [(FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell e a h).1])
    rw [middle] at mem
    exact (List.mem_append.mp mem).elim (z _) (z _)
  have generic {Q:ℂ[X]} (hu:Q.eval 0≠0) : ∀ᶠ z:ℂ in cofinite,Q.eval z≠0 :=
    (finite_setOfPred_isRoot (poly_ne hu)).compl_mem_cofinite
  have tl:(linear (middleRoots q r xs)).eval 0≠0:=by
    rw [lin_eval]
    apply List.prod_ne_zero
    intro h
    obtain ⟨a,_,ha⟩:=List.mem_map.mp h
    simp at ha
  apply extend_shell (((phase_cont ang.1).pow _).mul (den L r q A xs).continuous.continuousOn)
    (num L r q A xs).continuous.continuousOn _ sh
  filter_upwards [generic (endpoint_units src ((r:ℤ)+1)).1,generic (endpoint_units src ((r:ℤ)+1)).2,
    generic (endpoint_units src (-((r:ℤ)+1))).2,generic tl] with z nu na nb nt
  intro sz
  have eq:=ang.2.1 z sz
  rw [endpoint,endpoint,atoms _ nz,←eval_marked,←lin_eval] at eq
  simpa only [den,num,eval_mul,eval_neg] using! clear _ _ _ _ _ _ _ nu na nb nt eq

/-- At each fixed probe both polynomials vary continuously, including at collisions
of Baxter roots. A choice of complete marks at each parameter suffices. -/
theorem probes {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {L:ℕ} {q:Y→ℂ} {A P:Y→ℂ[X]} {xs:Y→Layers} (src:∀x,Source L (q x) (A x) (P x) (xs x))
    (cq:Continuous q) (nq:∀x,q x≠0) (thin:∀x,‖q x‖≤1/8)
    (ca:∀i,Continuous (fun x=>(A x).coeff i)) (r:ℕ) (v:ℂ) :
    Continuous (fun x=>(den L r (q x) (A x) (xs x)).eval v) ∧
    Continuous (fun x=>(num L r (q x) (A x) (xs x)).eval v) := by
  have power (e:ℤ):Continuous (fun x=>(q x)^e):=
    continuous_iff_continuousAt.mpr (fun x=>cq.continuousAt.zpow₀ e (Or.inl (nq x)))
  have shifted (e:ℤ):Continuous (fun x=>(shiftP (q x) e (A x)).eval v):=by
    have id (x:Y):(shiftP (q x) e (A x)).eval v=∑i∈Finset.range (L+1),(A x).coeff i*((q x)^e*v)^i:=by
      rw [shiftP,eval_comp,eval_mul,eval_C,eval_X,eval_eq_sum_range' (Nat.lt_succ_of_le (src x).degree.le)]
    simp_rw [id]
    exact continuous_finsetSum _ fun i _=>(ca i).mul (((power e).mul continuous_const).pow i)
  have upper (e:ℤ):Continuous (fun x=>(endpointNumerator L (q x) e).eval v):=by
    simp only [endpointNumerator,eval_mul,eval_ofNat,eval_pow,eval_sub,eval_C,eval_X,eval_one]
    exact continuous_const.mul ((((power e).mul continuous_const).sub continuous_const).pow _)
  have lower (e:ℤ):Continuous (fun x=>(endpointDenominator (q x) e (A x)).eval v):=by
    simp only [endpointDenominator,eval_mul,eval_add,eval_C,eval_X,eval_one]
    exact ((((power e).mul continuous_const).add continuous_const).mul (shifted _)).mul (shifted _)
  have parts (f:ℂ→ℂ) (cf:Continuous f) :
      Continuous (fun x=>((middleRoots (q x) r (xs x)).map f).prod) := by
    simp only [middle,List.map_append,List.prod_append]
    exact (FusionPhysicalSelectedProduct.continuous q A P xs src cq nq thin ca _ f cf).mul
      (FusionPhysicalSelectedProduct.continuous q A P xs src cq nq thin ca _ f cf)
  simp only [den,num,eval_mul,eval_neg,eval_marked,lin_eval]
  exact ⟨((upper _).mul (lower _)).mul (parts _ (continuous_const.sub continuous_id)),
    (((upper _).mul (lower _)).mul (parts _ (continuous_const.sub (continuous_id.mul continuous_const)))).neg⟩

theorem target_continuous {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {L:ℕ} {q:Y→ℂ} {A P:Y→ℂ[X]} {xs:Y→Layers} (src:∀x,Source L (q x) (A x) (P x) (xs x))
    (cq:Continuous q) (nq:∀x,q x≠0) (thin:∀x,‖q x‖≤1/8)
    (ca:∀i,Continuous (fun x=>(A x).coeff i)) (r:ℕ) :

    Continuous (fun x=>FusionPhysicalMarkedGrid.target (q x) r (xs x)) := by
  unfold FusionPhysicalMarkedGrid.target FusionPhysicalLayerZero.constant
  simp only [eval_marked]
  exact (FusionPhysicalSelectedProduct.continuous q A P xs src cq nq thin ca _
    (fun v => 0-v) (continuous_const.sub continuous_id)).mul
    (FusionPhysicalSelectedProduct.continuous q A P xs src cq nq thin ca _
      (fun v => 0-v) (continuous_const.sub continuous_id))

end XXZ.FusionPhysicalAngularPolynomials
end
noncomputable section
namespace XXZ.FusionPhysicalGridOccupation
open Polynomial
open FusionAngularInverse (phase)
open FusionPhysicalAngularInverse (logarithm)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalShallowShift (Layers)
def coordinate (L r:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) := phase (logarithm L r q xs J)
def weight (r:ℕ) (fs:List ℤ) :=
  (fs.map (fun f=>min 4 (f-(r:ℤ)+1).toNat)).sum

theorem order_eq (r:ℕ) (xs:Layers):H r xs=weight r (xs.map Prod.fst):=by
  simp [weight,H,Function.comp_def]
end XXZ.FusionPhysicalGridOccupation
namespace XXZ.FusionPhysicalContinuousGrid
def degree (r:ℕ) (fs:List ℤ):ℕ:=(fs.map fun f=>min 4 (f-(r:ℤ)+1).toNat).sum
end XXZ.FusionPhysicalContinuousGrid
end
noncomputable section
open Polynomial Set
namespace XXZ.FusionPhysicalAngularContinuation
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAngularInverse (logarithm Angular)
open FusionPhysicalGridOccupation (coordinate)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalContinuousGrid (degree)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalGridOccupation (weight order_eq)

/-- The phase is jointly continuous on the entire closed band, even
when consecutive polynomials have common zeros. -/
theorem phase_continuous {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {L r : ℕ} {q : Y→ℂ} {A P J : Y→ℂ[X]} {xs : Y→Layers} {fs : List ℤ}
    (a : Y) (src : ∀x, Source L (q x) (A x) (P x) (xs x))
    (labels : ∀x,(xs x).map Prod.fst=fs) (cq : Continuous q) (nq : ∀x,q x≠0)
    (size : ∀x,‖q x‖≤1/8) (ca : ∀i,Continuous (fun x=>(A x).coeff i))
    (ang : ∀x,Angular L r (q x) (A x) (xs x) (J x)) (pos : 0<d (q a) r (xs a)) :
    ContinuousOn (fun p : Y × ℂ => coordinate L r (q p.1) (xs p.1) (J p.1) p.2)
      {p|FusionAngularInverse.Shell p.2} := by
  have same (x:Y) : d (q x) r (xs x)=degree r fs := by
    rw [←FusionPhysicalReciprocalRatio.exponent,order_eq,labels]
    rfl
  rw [same] at pos
  apply FusionPhysicalPhaseDomain.from_equation (fun x=>logarithm L r (q x) (xs x) (J x))
    (fun x=>(ang x).1) pos (fun x=>FusionPhysicalAngularPolynomials.den L r (q x) (A x) (xs x))
    (fun x=>FusionPhysicalAngularPolynomials.num L r (q x) (A x) (xs x))
    (fun z=>(FusionPhysicalAngularPolynomials.probes src cq nq size ca r z).1)
    (fun z=>(FusionPhysicalAngularPolynomials.probes src cq nq size ca r z).2)
    (fun x=>FusionPhysicalAngularPolynomials.nonzero (src x))
  intro x z sh
  rw [←same x]
  exact FusionPhysicalAngularPolynomials.identity (src x) (ang x) sh
end XXZ.FusionPhysicalAngularContinuation

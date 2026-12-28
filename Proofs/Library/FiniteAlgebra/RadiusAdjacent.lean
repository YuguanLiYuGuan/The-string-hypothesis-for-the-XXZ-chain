import XXZ.PhaseThreeRadiusRemainder
/-! The adjacent fusion identity and polynomial remainder bound. Source in
    ../lean/XXZ/ (4.19), FusionPhysicalAdjacentTelescope and
    StepElevenFactorsBound.physical_coefficientsNineEleven. For the two
    private summand lemmas we use the versions of FusionPhysicalAnnulus
    already ported in PhaseThreeRamifiedAnnulus and PhaseThreeRadiusAnnulus. -/
noncomputable section
open Polynomial Finset Filter Set Metric
namespace XXZ.FusionPhysicalAdjacentTelescope
open FusionPhysicalShallowShift (actual Marks Layers marked_nonzero)
open FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionReciprocalRemainder (reciprocal layer RemainderRow)
open FusionWidePhysical (V W)
open FusionAnnularRemainder (OnBoundary annulus)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionWronskianNormalized (rev_eval)
open FusionPhysicalRowComparison (lin_eval shifted_eval)
private theorem row {q Y:ℂ} {A P:ℂ[X]} {L:ℕ} (nq:q≠0) (w:ClearedWronskian L q A P)
    (j i:ℕ) (ho:Ordinary q A j Y) (hi:i∈range (j+1)) :
    V L q A (idx j i) Y=rat q (idx j i-1) A P Y-rat q (idx j (i+1)-1) A P Y+bare q (idx j i) Y := by
  let e := idx j i
  have n : idx j (i+1)-1=e+1 := by unfold e idx;push_cast;ring
  have m : q⁻¹*(q^e*Y)=q^(e-1)*Y := by rw [zpow_sub₀ nq,zpow_one];ring
  have p : q*(q^e*Y)=q^(e+1)*Y := by rw [zpow_add₀ nq,zpow_one];ring
  have h := w (q^e*Y)
  rw [m,p] at h
  have hL := ho.2 i (mem_range.mpr (by have := mem_range.mp hi;omega))
  have hR := ho.2 (i+1) (mem_range.mpr (by have := mem_range.mp hi;omega))
  rw [n] at hR
  change _ = rat q (e-1) A P Y-rat q (idx j (i+1)-1) A P Y+bare q e Y
  unfold V rat bare
  change 2*(q^e*Y-1)^(2*L+1)/_=_
  rw [h,n]
  dsimp only [e] at *
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (ho.1 i hi) hL) hR)]
  generalize (q^(idx j i-1)*Y) = x at *
  generalize (q^(idx j i+1)*Y) = z at *
  field_simp [ho.1 i hi,hL,hR]

private theorem term_num {j i:ℕ} {q y:ℂ} (ok:q^(idx j i)*y+1≠0) :
    (U j).eval y*bare q (idx j i) y*(bareD j i q).eval y=(bareN j i q).eval y := by
  by_cases e:idx j i=0
  · have h:Even j := ⟨i,by unfold idx at e;omega⟩
    simp [U,bare,bareD,bareN,e,h] at ok ⊢
    field_simp [ok]
  · simp only [bareD,bareN,ite_eq_right e,eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add,eval_ofNat,bare]
    field_simp [ok]

private theorem sum_num {j:ℕ} {q y:ℂ} (ok:∀i∈range (j+1),q^(idx j i)*y+1≠0) :
    (U j).eval y*(∑i∈range (j+1),bare q (idx j i) y)*(bareProd j q).eval y=(bareSum j q).eval y := by
  rw [bareSum,eval_finsetSum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [bareProd,←mul_prod_erase _ _ hi,eval_mul,eval_mul,←mul_assoc,term_num (ok i hi)]

def marked (zs:List ℂ) : ℂ[X] := (zs.map (fun a=>X-C a)).prod
def B (q:ℂ) (r:ℕ) (xs:Layers) := marked (selected q (edge r) xs)

theorem eval_marked (zs:List ℂ) (y:ℂ) :
    (marked zs).eval y=(zs.map fun a=>y-a).prod := by simp [marked,eval_list_prod,List.map_map,Function.comp_def]
theorem marked_monic (zs:List ℂ) : (marked zs).Monic := by
  induction zs with
  | nil => simp [marked]
  | cons a xs ih => exact (monic_X_sub_C a).mul ih

theorem degree_marked (zs:List ℂ) : (marked zs).natDegree=zs.length := by
  induction zs with
  | nil => simp [marked]
  | cons a xs ih =>
    have mon:=(marked_monic xs)
    change ((X-C a)*marked xs).natDegree=xs.length+1
    rw [natDegree_mul (X_sub_C_ne_zero _) mon.ne_zero,natDegree_X_sub_C,ih];omega

theorem rev_linear (zs:List ℂ) {y:ℂ} (ny:y≠0) :
    (marked zs).reverse.eval y=(linear zs).eval y := by
  rw [rev_eval _ ny,degree_marked,eval_marked,lin_eval]
  induction zs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ] at *
    rw [←ih]
    field_simp

theorem split (q:ℂ) (e:ℤ) (xs:Layers) (g:ℂ→ℂ) :
    (xs.map fun a=>g (rootAt q e a)).prod =
      ((selected q e xs).map g).prod*((remaining q e xs).map g).prod := by
  induction xs with
  | nil => simp [selected,remaining]
  | cons a xs ih =>
    simp only [selected,remaining,List.filter_cons] at ih ⊢
    by_cases eq:a.1=e <;> simp [eq,ih] <;> ring

theorem plus {L:ℕ} {q:ℂ} (nq:q≠0) {A:ℂ[X]} (mon:A.Monic)
    (deg:A.natDegree=L) {xs:Layers} (marks:Marks q xs A) (e:ℤ) (y:ℂ) :
    A.eval (q^e*y)=(q^e)^L*(marked (selected q e xs)).eval y*(marked (remaining q e xs)).eval y := by
  have len : xs.length=L := by
    have cnt:=congrArg Multiset.card marks
    have k:xs.length=A.roots.card := by simpa using cnt
    exact k.trans ((by simpa using ((IsAlgClosed.splits A).natDegree_eq_card_roots).symm : A.roots.card=A.natDegree).trans deg)
  have fact (r:ℤ × ℂ) : actual q r=q^e*rootAt q e r := by
    unfold actual rootAt;rw [←mul_assoc,←zpow_add₀ nq,show e+(r.1-e)=r.1 by omega]
  rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←marks]
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_map,Function.comp_def,fact,←mul_sub,List.prod_map_mul]
  rw [show (xs.map fun _=>q^e).prod=(q^e)^L by simp [len],split q e xs (fun a=>y-a),eval_marked,eval_marked]
  ring

theorem pairs_split (zs:List ℂ) : pairs zs=marked zs*linear zs := by
  induction zs with
  | nil => simp [pairs,marked,linear]
  | cons a xs ih =>
    change pair a*pairs xs=(X-C a)*marked xs*((1-C a*X)*linear xs)
    rw [ih,pair];ring

/-- Cofactors after extraction of the marked roots at both reciprocal endpoints.
The constant term is retained, including its sign. -/
theorem factor_at {L r:ℕ} {q y:ℂ} {A:ℂ[X]} (nq:q≠0)
    (mon:A.Monic) (deg:A.natDegree=L) (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹)
    {xs:Layers} (marks:Marks q xs A) (ny:y≠0)
    (plus_non:A.eval (q^(edge r)*y)≠0) (nb:(B q r xs).coeff 0≠0) :
    A.eval (q^(-(edge r))*y)=(reciprocal (B q r xs)).eval y*
      ((B q r xs).coeff 0*(linear (remaining q (edge r) xs)).eval y) := by
  have endpoint:=endpoints mon deg recip nq marks (edge r) y ny
  rw [pairs_split,pairs_split,eval_mul,eval_mul,plus nq mon deg marks (edge r) y] at endpoint
  have p:=plus nq mon deg marks (edge r) y
  have nz:=p ▸ plus_non
  apply mul_right_cancel₀ nz
  dsimp only [B] at *
  rw [reciprocal,eval_mul,eval_C,rev_linear _ ny]
  calc
    _=_ := endpoint
    _=_ := by field_simp [nb]

/-- The monic reciprocal has slopes ξ⁻¹, with all multiplicities. -/
theorem reciprocal_marked (zs:List ℂ) (nz:∀a∈zs,a≠0) (y:ℂ) :
    (reciprocal (marked zs)).eval y=(zs.map (fun a=>y-a⁻¹)).prod := by
  have origin (ws:List ℂ) : (marked ws).coeff 0=(ws.map Neg.neg).prod := by
    rw [coeff_zero_eq_eval_zero,eval_marked];simp
  by_cases hy:y=0
  · subst y
    simp only [reciprocal,eval_mul,eval_C,←coeff_zero_eq_eval_zero,coeff_zero_reverse,
      (marked_monic zs).leadingCoeff,mul_one,origin,zero_sub]
    induction zs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.prod_cons,mul_inv_rev,inv_neg]
      rw [ih (fun b hb=>nz b (by simp [hb]))];ring
  · rw [reciprocal,eval_mul,eval_C,rev_linear _ hy,lin_eval,origin]
    induction zs with
    | nil => simp
    | cons a xs ih =>
      have na:=nz a (by simp)
      have step:=ih (fun b hb=>nz b (by simp [hb]))
      simp only [List.map_cons,List.prod_cons,mul_inv_rev,inv_neg]
      rw [←step]
      have one:(-a⁻¹)*(1-a*y)=y-a⁻¹ := by field_simp;ring
      rw [←one];ring

end XXZ.FusionPhysicalAdjacentTelescope

namespace XXZ.FusionPhysicalAdjacentTelescope
open FusionPhysicalShallowShift (actual Marks Layers marked_nonzero)
open FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionReciprocalRemainder (reciprocal layer RemainderRow)
open FusionWidePhysical (V W)
open FusionAnnularRemainder (OnBoundary annulus)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionWronskianNormalized (quotient_regular)

def cp (L r:ℕ) (q:ℂ) (xs:Layers) :=
  C ((q^(edge r))^L)*marked (remaining q (edge r) xs)
def cm (r:ℕ) (q:ℂ) (xs:Layers) :=
  C ((B q r xs).coeff 0)*linear (remaining q (edge r) xs)
def shift (r:ℕ) (q:ℂ) : ℂ[X] := C (q^((r:ℤ)+2))*X
def top (L r:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) :=
  let d:=shift r q+1; let v:=shift r q-1; let u:=U r; let p:=bareProd r q
  let a:=shiftP q ((r:ℤ)+3) A; let h:=shiftP q ((r:ℤ)+3) P
  let f:=shiftP q (-(edge r)) P
  cp L r q xs*(u*f*a*d*p+reciprocal (B q r xs)*cm r q xs*
    (a*(bareSum r q*d+u*(2*v)*p)-u*h*d*p))
def bot (L r:ℕ) (q:ℂ) (xs:Layers) :=
  2*(shift r q-1)^(2*L+1)*cm r q xs*bareProd r q

theorem scalar (w v u bb b cp cm a m c f g j s h p raw e num bare:ℂ)
    (wrow:w=f/a-j/m+s) (vrow:v=j/m-g/c+e) (vval:v=raw/(h*m*c))
    (hp:h≠0) (ma:m≠0) (ca:c≠0) (na:a≠0) (pn:p≠0) (nr:raw≠0)
    (mfac:m=b*cp) (afac:a=bb*cm) (sb:u*s*p=bare) (extra:e*h=num) :
    u*bb*(1+w/v)=b*(cp*(u*f*c*h*p+bb*cm*(c*(bare*h+u*num*p)-u*g*h*p))/(raw*cm*p)) := by
  have nc:=right_ne_zero_of_mul (afac ▸ na)
  have nb:=left_ne_zero_of_mul (afac ▸ na)
  have nv:=vval ▸ div_ne_zero nr (mul_ne_zero (mul_ne_zero hp ma) ca)
  have ss:w+v=f/a-g/c+(s+e) := by rw [wrow,vrow];ring
  rw [show 1+w/v=(w+v)/v by rw [add_div,div_self nv];ring,ss,vval,div_div_eq_mul_div]
  rw [←sb,←extra]
  rw [mfac,afac] at *
  field_simp [nr,nc,pn,nb,ca]
  ring

theorem origin {A:ℂ[X]} (mon:A.Monic) (a0:A.eval 0=1) {q:ℂ} (nq:q≠0)
    {xs:Layers} (marks:Marks q xs A) (r:ℕ) : (B q r xs).coeff 0≠0 := by
  rw [coeff_zero_eq_eval_zero,B,eval_marked]
  apply List.prod_ne_zero
  intro mem
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp mem
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact (neg_ne_zero.mpr (mul_ne_zero (zpow_ne_zero _ nq) (marked_nonzero mon a0 marks a (List.mem_filter.mp ha).1)))
    (by simpa only [zero_sub,rootAt] using eq)

theorem safe {q:ℂ} (nq:q≠0) (uq:‖q‖≤1) (gap:2*‖q‖<(1/4:ℝ))
    {xs:Layers} (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2)
    (r L:ℕ) {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) (nb:(B q r xs).coeff 0≠0) :
    (bot L r q xs).eval y≠0 ∧ (bareProd r q).eval y≠0 ∧ q^((r:ℤ)+2)*y-1≠0 := by
  have s:=(denominator_nonzero (j:=r) (L:=L) nq uq gap shell y lo (by norm_num;exact hi))
  simp only [D,eval_mul,pairs_split] at s
  have lin:=right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul s))
  have pp:=right_ne_zero_of_mul s
  have raw:q^((r:ℤ)+2)*y-1≠0 := by
    intro eq
    have ne:=congrArg norm (sub_eq_zero.mp eq)
    rw [norm_mul,norm_zpow,norm_one] at ne
    have qpow:=zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) uq (by omega:(1:ℤ)≤(r:ℤ)+2)
    rw [zpow_one] at qpow
    nlinarith [mul_le_mul qpow hi (norm_nonneg y) (norm_nonneg q)]
  refine ⟨?_,pp,raw⟩
  simp only [bot,shift,cm,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C,eval_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ raw)) (mul_ne_zero nb lin)) pp

theorem boundary_range {y:ℂ} (boundary:OnBoundary y) :
    1/4≤‖y‖ ∧ ‖y‖≤4 ∧ (‖y‖<1/2 ∨ 2<‖y‖) := by
  rcases boundary with h|h <;> rw [h] <;> norm_num

/-- At every ordinary spectral parameter at which the displayed positive
endpoint denominator is nonzero, the identity holds as a rational identity. -/
theorem ordinary_identity {L r:ℕ} {q:ℂ} (nq:q≠0) {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (wr:ClearedWronskian L q A P)
    {xs:Layers} (mark:Marks q xs A) {y:ℂ} (ny:y≠0) (ord:Ordinary q A r y) (ext:Ordinary q A (r+2) y)
    (den:(bot L r q xs).eval y≠0) :
    (U r).eval y*(reciprocal (B q r xs)).eval y*(1+W L q A r y/V L q A ((r:ℤ)+2) y) =
      (B q r xs).eval y*((top L r q xs A P).eval y/(bot L r q xs).eval y) := by
  have ma:=ord.2 (r+1) (by simp)
  have na:=ord.2 0 (by simp)
  have nz:=origin mon a0 nq mark r
  have botNZ:=den
  simp only [bot,shift,eval_mul,eval_pow,eval_sub,eval_C,eval_X,eval_one] at botNZ
  have bareNZ:=(right_ne_zero_of_mul botNZ)
  have rawNZ:(q^((r:ℤ)+2)*y-1)≠0 := by
    intro eq
    simp [eq] at botNZ
  have plusE:idx r (r+1)-1=edge r := by unfold idx edge;push_cast;ring
  have minusE:idx r 0-1= -(edge r) := by unfold idx edge;push_cast;ring
  rw [plusE] at ma
  rw [minusE] at na
  have left:=telescope nq wr r y ord
  have next:=row nq wr (r+2) (r+2) ext (by simp)
  have H:=ext.1 (r+2) (by simp)
  have CA:=ext.2 (r+2+1) (by simp)
  have le:idx (r+2) (r+2)=(r:ℤ)+2 := by unfold idx;push_cast;ring
  have re:idx (r+2) (r+2+1)-1=(r:ℤ)+3 := by unfold idx;push_cast;ring
  rw [le] at H next
  rw [re] at CA next
  rw [show (r:ℤ)+2-1=edge r by unfold edge;ring] at next
  have sb:=sum_num ord.1
  have extra:bare q ((r:ℤ)+2) y*(q^((r:ℤ)+2)*y+1)=2*(q^((r:ℤ)+2)*y-1) := by rw [bare,div_mul_cancel₀ _ H]
  have eqplus:A.eval (q^(edge r)*y)=(B q r xs).eval y*(cp L r q xs).eval y := by
    rw [plus nq mon deg mark (edge r) y];simp only [B,cp,eval_mul,eval_C];ring
  have eqminus:=factor_at nq mon deg recip mark ny ma nz
  unfold rat at left next
  simp only [top,bot,shift,shiftP,eval_mul,eval_pow,eval_comp,eval_X,eval_C,eval_sub,eval_add,eval_one,eval_ofNat]
  change _ = _*((cp L r q xs).eval y*(_+_*_*(_*(_+_)-_*_*_*_))/(_*(cm r q xs).eval y*_))
  simp only [cm,eval_mul,eval_C] at eqminus ⊢
  apply scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left next _ H ma CA na bareNZ
    (mul_ne_zero (by norm_num) (pow_ne_zero _ rawNZ)) eqplus eqminus sb extra
  unfold V
  rw [show (r:ℤ)+2-1=edge r by unfold edge;ring,show (r:ℤ)+2+1=r+3 by ring]

theorem boundary_identity {L r:ℕ} {q:ℂ} (nq:q≠0) (uq:‖q‖≤1)
    (gap:2*‖q‖<(1/4:ℝ)) {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L) (a0:A.eval 0=1)
    (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (wr:ClearedWronskian L q A P)
    {xs:Layers} (mark:Marks q xs A) (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2)
    {y:ℂ} (outer:OnBoundary y) :
    (U r).eval y*(reciprocal (B q r xs)).eval y*(1+W L q A r y/V L q A ((r:ℤ)+2) y) =
      (B q r xs).eval y*((top L r q xs A P).eval y/(bot L r q xs).eval y) := by
  obtain ⟨lo,hi,out⟩:=boundary_range outer
  have hi':‖y‖≤(1/4:ℝ)⁻¹ := by norm_num;exact hi
  have ord:=ordinary_on_annulus nq uq gap mon mark shell r y lo hi' out
  have ext:=ordinary_on_annulus nq uq gap mon mark shell (r+2) y lo hi' out
  exact ordinary_identity nq mon deg a0 recip wr mark (norm_pos_iff.mp (by linarith)) ord ext
    (safe nq uq gap shell r L lo hi (origin mon a0 nq mark r)).1

end XXZ.FusionPhysicalAdjacentTelescope

namespace XXZ.FusionPhysicalAdjacentTelescope
open FusionPhysicalShallowShift (Layers Marks)
open FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionReciprocalRemainder (reciprocal layer RemainderRow)
open FusionWidePhysical (V W)
open FusionAnnularRemainder (OnBoundary annulus AnalyticRemainder)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionWronskianNormalized (quotient_regular)

theorem marked_layer (zs:List ℂ) : marked zs=layer zs.get := by
  rw [layer,←Fin.prod_ofFn,marked]
  congr 1
  simpa only [List.ofFn_get,Function.comp_def] using List.map_ofFn (f:=zs.get) (g:=fun a=>X-C a)

/-- The actual sum of adjacent Wronskian rows is divisible by the full
middle-layer polynomial in the algebra of functions holomorphic on the annulus. -/
theorem extension {L r:ℕ} {q:ℂ} (nq:q≠0) (uq:‖q‖≤1)
    (gap:2*‖q‖<(1/4:ℝ)) {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L) (a0:A.eval 0=1)
    (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (wr:ClearedWronskian L q A P)
    {xs:Layers} (mark:Marks q xs A) (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) :
    ∃ G:ℂ→ℂ,DiffContOnCl ℂ G annulus ∧ ∀y:ℂ,OnBoundary y →
      (U r).eval y*(reciprocal (B q r xs)).eval y*(1+W L q A r y/V L q A ((r:ℤ)+2) y)=
        (B q r xs).eval y*G y := by
  refine ⟨_,quotient_regular (top L r q xs A P) (bot L r q xs) ?_,?_⟩
  · have sub:closure annulus⊆{z:ℂ | 1/4≤‖z‖ ∧ ‖z‖≤4} := by
      apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      intro z hz
      simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le] at hz
      exact ⟨hz.2.le,hz.1.le⟩
    intro z hz
    exact (safe nq uq gap shell r L (sub hz).1 (sub hz).2 (origin mon a0 nq mark r)).1
  · intro y hy
    exact boundary_identity nq uq gap mon deg a0 recip wr mark shell hy

/-- R is the true Euclidean remainder of the actual reflected middle layer,
including multiplicities. Its regular part is obtained by a single telescope. -/
theorem analytic {L r:ℕ} {q:ℂ} (nq:q≠0) (uq:‖q‖≤1)
    (gap:2*‖q‖<(1/4:ℝ)) {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L) (a0:A.eval 0=1)
    (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (wr:ClearedWronskian L q A P)
    {xs:Layers} (mark:Marks q xs A) (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2)
    {M:ℝ} (bound:∀y:ℂ,OnBoundary y →
      ‖(U r).eval y*(reciprocal (B q r xs)).eval y*(W L q A r y/V L q A ((r:ℤ)+2) y)‖≤M) :
    AnalyticRemainder (selected q (edge r) xs).get ((U r*reciprocal (B q r xs)) %ₘ B q r xs) M := by
  let b:=B q r xs
  let p:=U r*reciprocal b
  obtain ⟨G,hol,eq⟩:=extension (r:=r) nq uq gap mon deg a0 recip wr mark shell
  have m:b.Monic:=marked_monic _
  have fac:=modByMonic_add_div p b
  have identify:b=layer (selected q (edge r) xs).get:=marked_layer _
  refine ⟨?_,(fun y=>(p /ₘ b).eval y-G y),(p /ₘ b).differentiable.diffContOnCl.sub hol,?_⟩
  · by_cases trivial:b=1
    · left;change p %ₘ b=0;rw [trivial,modByMonic_one]
    · right;simpa only [p,b,B,degree_marked] using natDegree_modByMonic_lt p m trivial
  · intro y hy
    have e:=eq y hy
    have row:=congrArg (Polynomial.eval y) fac
    simp only [p,eval_mul,eval_add] at row
    rw [←identify]
    have id:(p %ₘ b).eval y+b.eval y*((p /ₘ b).eval y-G y)=
        -((U r).eval y*(reciprocal b).eval y*(W L q A r y/V L q A ((r:ℤ)+2) y)) := by
      change (U r).eval y*(reciprocal b).eval y*(1+W L q A r y/V L q A ((r:ℤ)+2) y)=b.eval y*G y at e
      dsimp only [p]
      linear_combination e+row
    rw [id,norm_neg]
    exact bound y hy

end XXZ.FusionPhysicalAdjacentTelescope

namespace XXZ.FusionPhysicalAdjacentTelescope
open FusionReciprocalRemainder (reciprocal RemainderRow)

/-- At even rows the Euclidean quotient is monic of degree one. -/
theorem even_remainder (zs:List ℂ) (nonempty:zs≠[]) (nz:∀a∈zs,a≠0) :
    ∃t:ℂ,RemainderRow (marked zs) (((X+1)*reciprocal (marked zs)) %ₘ marked zs) t := by
  let b:=marked zs
  let p:ℂ[X]:=(X+1)*reciprocal b
  have rb:reciprocal b=marked (zs.map Inv.inv) := by
    apply Polynomial.funext
    intro x
    rw [reciprocal_marked _ nz,eval_marked,List.map_map];rfl
  have mb:b.Monic:=marked_monic zs
  have mp:p.Monic := by dsimp only [p];rw [rb];exact (monic_X_add_C (1:ℂ)).mul (marked_monic _)
  have dp:p.natDegree=1+b.natDegree := by
    dsimp only [p,b] at rb ⊢
    have nx:(X+1:ℂ[X])≠0 := by simpa only [map_one] using (monic_X_add_C (1:ℂ)).ne_zero
    have dx:(X+1:ℂ[X]).natDegree=1 := by simpa only [map_one] using natDegree_X_add_C (1:ℂ)
    rw [rb,natDegree_mul nx (marked_monic _).ne_zero,dx,degree_marked,degree_marked,List.length_map]
  have mq:(p /ₘ b).Monic := by
    unfold Monic
    rw [leadingCoeff_divByMonic_of_monic mb,mp.leadingCoeff]
    rw [degree_eq_natDegree mb.ne_zero,degree_eq_natDegree mp.ne_zero,dp]
    exact_mod_cast (by omega : b.natDegree≤1+b.natDegree)
  have dq:(p /ₘ b).natDegree=1 := by rw [natDegree_divByMonic _ mb,dp];omega
  have neq:b≠1 := by
    intro eq
    have sz:=degree_marked zs
    change b.natDegree=zs.length at sz
    rw [eq,natDegree_one] at sz
    exact nonempty (List.length_eq_zero_iff.mp sz.symm)
  refine ⟨(p /ₘ b).coeff 0,?_,natDegree_modByMonic_lt _ mb neq⟩
  have id:=modByMonic_add_div p b
  rw [mq.eq_X_add_C dq] at id
  change p=_*b+_
  linear_combination -id

end XXZ.FusionPhysicalAdjacentTelescope
namespace XXZ.FusionPhysicalAdjacentTelescope
open FusionPhysicalAnnulus FusionPhysicalRowInduction FusionPhysicalInteriorDegrees
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalShallowShift (Layers)
/-- The coefficients of the actual Euclidean remainder on every active pair
of rows, with roots counted with multiplicity. -/
theorem physical_coefficientsNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) (k:ℕ) :
    ‖(((U r*reciprocal (B q r xs)) %ₘ B q r xs).coeff k)‖≤
      25^(selected q (edge r) xs).length*(18*(27*budget11.k*‖q‖)^(H r xs)) := by
  have kpositive11:=budget11.positive
  have ge:1≤R^2 := by nlinarith [sq_nonneg (R-1)]
  have small:=mul_le_mul_of_nonneg_left ge (norm_nonneg q)
  have gap:2*‖q‖<1/4 := by
    have gg:8≤R^2 := by nlinarith [sq_nonneg (R-1)]
    nlinarith [mul_le_mul_of_nonneg_left gg (norm_nonneg q)]
  let ws:=selected q (edge r) xs
  have sh (a:ℂ) (h:a∈ws) := FusionPhysicalFirstUniform.middle_bound src.shell (edge r) a h
  have nz:∀a∈ws,a≠0:=fun a h=>norm_pos_iff.mp (by linarith [(sh a h).1])
  apply FusionAnnularRemainder.coefficients (fun i=>sh _ (List.get_mem ws i)) (by positivity)
  apply analytic nq (by linarith) gap src.monic src.degree src.origin src.reciprocal src.wronskian src.marks src.shell
  intro y hy
  rw [B,reciprocal_marked _ nz]
  exact XXZ.FusionPhysicalFixedCircles.monic_multiplierNineEleven budget11 src nq large thin last active inside hy
end XXZ.FusionPhysicalAdjacentTelescope

import XXZ.PhaseThreeRadiusShallow
/-! From ../lean/XXZ/FusionPhysicalAnnulus.lean (4.19), lines 55–362.
    The definitions through telescope are already in PhaseThreeRamifiedAnnulus.
    PhaseThreeFrozenGrid provides U. -/
noncomputable section
open Polynomial Finset
namespace XXZ.FusionPhysicalAnnulus
open FusionWidePhysical (V W)
open FusionPhysicalShallowShift (Layers actual Marks)
open WronskianFusionEndpoint (ClearedWronskian)
def rootAt (q:ℂ) (e:ℤ) (r:ℤ × ℂ) := q^(r.1-e)*r.2
def pair (a:ℂ) : ℂ[X] := (X-C a)*(1-C a*X)
def pairs (zs:List ℂ) : ℂ[X] := (zs.map pair).prod
def selected (q:ℂ) (e:ℤ) (xs:Layers) := (xs.filter (fun r=>r.1=e)).map (rootAt q e)
def remaining (q:ℂ) (e:ℤ) (xs:Layers) := (xs.filter (fun r=>r.1≠e)).map (rootAt q e)

private theorem all_pairs (q:ℂ) (e:ℤ) (Y:ℂ) (xs:Layers) :
    (pairs (selected q e xs)).eval Y*(pairs (remaining q e xs)).eval Y =
      (xs.map fun r => Y-rootAt q e r).prod*(xs.map fun r=>1-rootAt q e r*Y).prod := by
  induction xs with
  | nil => simp [selected,remaining,pairs]
  | cons r xs ih =>
    by_cases eq : r.1=e <;>
      simp only [selected,remaining,pairs,List.filter_cons,List.map_cons,List.prod_cons] at ih ⊢ <;> simp [eq] <;>
      simp [pair] at ih ⊢ <;> linear_combination (Y-rootAt q e r)*(1-rootAt q e r*Y)*ih

/-- After telescoping, the two endpoint denominators use the SAME complete root list
at one scale. Each middle root and its inverse occur with their full multiplicities. -/
theorem endpoints {L:ℕ} {A:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0)
    {xs:Layers} (marks:Marks q xs A) (e:ℤ) (Y:ℂ) (ny:Y≠0) :
    A.eval (q^(-e)*Y)*A.eval (q^e*Y)=
      (q^e)^L*(pairs (selected q e xs)).eval Y*(pairs (remaining q e xs)).eval Y := by
  have len : xs.length=L := by
    have h := congrArg Multiset.card marks
    have k : xs.length=A.roots.card := by simpa using h
    exact k.trans ((by simpa using ((IsAlgClosed.splits A).natDegree_eq_card_roots).symm : A.roots.card=A.natDegree).trans deg)
  have actual' (r:ℤ × ℂ) : actual q r=q^e*rootAt q e r := by
    unfold actual rootAt
    rw [←mul_assoc,←zpow_add₀ nq,show e+(r.1-e)=r.1 by omega]
  have plus (y:ℂ) : A.eval (q^e*y)=(q^e)^L*(xs.map fun r=>y-rootAt q e r).prod := by
    rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←marks]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_map,Function.comp_def,actual',←mul_sub,List.prod_map_mul]
    simp [len]
  have minus : A.eval (q^(-e)*Y)=(xs.map fun r=>1-rootAt q e r*Y).prod := by
    rw [recip _ (mul_ne_zero (zpow_ne_zero _ nq) ny),
      show (q^(-e)*Y)⁻¹=q^e*Y⁻¹ by simp [zpow_neg,mul_comm],
      plus,←mul_assoc,←mul_pow,show q^(-e)*Y*q^e=Y by rw [zpow_neg];field_simp [zpow_ne_zero e nq],←len]
    rw [←show (xs.map (fun _ => Y)).prod=Y^xs.length by simp,←List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro r _
    field_simp
  rw [minus,plus,mul_assoc,all_pairs]
  ring

end XXZ.FusionPhysicalAnnulus

namespace XXZ.FusionPhysicalAnnulus
open FusionWidePhysical (W)
open FusionPhysicalShallowShift (Layers Marks)
open WronskianFusionEndpoint (ClearedWronskian)
def bareD (j i:ℕ) (q:ℂ) : ℂ[X] := if idx j i=0 then 1 else C (q^(idx j i))*X+1
def bareN (j i:ℕ) (q:ℂ) : ℂ[X] :=
  if idx j i=0 then 2*(X-1) else U j*2*(C (q^(idx j i))*X-1)
def bareProd (j:ℕ) (q:ℂ) := ∏i∈range (j+1),bareD j i q
def bareSum (j:ℕ) (q:ℂ) :=
  ∑i∈range (j+1),bareN j i q*(∏l∈(range (j+1)).erase i,bareD j l q)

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

def tails (q:ℂ) (j:ℕ) (xs:Layers) : List ℂ :=
  ((xs.filter fun r=>((j:ℤ)-1)<r.1).map (rootAt q ((j:ℤ)-1)))++
  ((xs.filter fun r=>edge j<r.1).map (rootAt q (edge j)))
def normConstant (q:ℂ) (j:ℕ) (xs:Layers) : ℂ :=
  ((-2)*((tails q j xs).map Neg.neg).prod*((selected q (edge j) xs).map Neg.neg).prod)⁻¹

/-- Y^t T(Y)T(1/Y) and the two middle-layer factors have been written
as polynomials, retaining their constants in normConstant. -/
def Z (L j:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) (y:ℂ) :=
  normConstant q j xs*(pairs (tails q j xs)).eval y*
    (pairs (selected q (edge j) xs)).eval y*(U j).eval y*W L q A j y

def D (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  C ((q^(edge j))^L)*pairs (remaining q (edge j) xs)*bareProd j q

def N (j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) : ℂ[X] :=
  let a := shiftP q (-(edge j)) A; let b := shiftP q (edge j) A
  let f := shiftP q (-(edge j)) P; let g := shiftP q (edge j) P
  C (normConstant q j xs)*pairs (tails q j xs)*
    (U j*bareProd j q*(f*b-g*a)+a*b*bareSum j q)

private theorem gather (a b f g u w t d mid far c h S : ℂ)
    (na:a≠0) (nb:b≠0) (sum:w=f/a-g/b+t) (mul:a*b=c*mid*far) (bs:u*t*d=S) :
    (h*mid*u*w)*(c*far*d)=h*(u*d*(f*b-g*a)+a*b*S) := by
  calc
    _ = h*((u*d)*((a*b)*w)) := by rw [mul];ring
    _ = h*((u*d)*(f*b-g*a+a*b*t)) := by
      congr 2
      rw [sum]
      field_simp [na,nb]
    _ = _ := by rw [←bs];ring

theorem numerator_on_ordinary {L j:ℕ} {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0)
    (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A) (y:ℂ) (ny:y≠0)
    (ho:Ordinary q A j y) :
    Z L j q A xs y*(D L j q xs).eval y=(N j q A P xs).eval y := by
  have a := ho.2 0 (by simp)
  have b := ho.2 (j+1) (by simp)
  rw [show idx j 0-1= -(edge j) by unfold idx edge;push_cast;ring] at a
  rw [show idx j (j+1)-1=edge j by unfold idx edge;push_cast;ring] at b
  simp only [Z,D,N,shiftP,eval_mul,eval_comp,eval_X,eval_C,eval_sub,eval_add]
  exact gather _ _ _ _ _ _ _ _ _ _ _ _ _ a b (telescope nq wr j y ho)
    (endpoints mon deg recip nq marks (edge j) y ny) (sum_num ho.1)

end XXZ.FusionPhysicalAnnulus

namespace XXZ.FusionPhysicalAnnulus
open FusionPhysicalShallowShift (Layers)
open Filter

theorem off_layer {q y sξ:ℂ} {s:ℝ} {d:ℤ} (nq:q≠0) (unit:‖q‖≤1)
    (gap:2*‖q‖<s) (dy:d≠0) (lo:1/2≤‖sξ‖) (hi:‖sξ‖≤2) (ly:s≤‖y‖) (iy:s≤‖y⁻¹‖) :
    q^d*sξ≠y := by
  have small (a:ℂ) (k:ℤ) (hk:0<k) (bd:‖a‖≤2) : ‖q^k*a‖<s := by
    have le := zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) unit (by omega: (1:ℤ)≤k)
    rw [zpow_one] at le
    rw [norm_mul,norm_zpow]
    exact (mul_le_mul le bd (norm_nonneg _) (norm_nonneg _)).trans_lt (by linarith)
  intro h
  rcases lt_or_gt_of_ne dy with hd|hd
  · have inv : q^(-d)*sξ⁻¹=y⁻¹ := by rw [←h,zpow_neg,mul_inv_rev,mul_comm]
    have b : ‖sξ⁻¹‖≤2 := by rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)];norm_num;linarith
    have t := small sξ⁻¹ (-d) (by omega) b
    rw [inv] at t
    linarith
  · have t := small sξ d hd hi
    rw [h] at t
    linarith

theorem denominator_nonzero {L j:ℕ} {q:ℂ} (nq:q≠0) (unit:‖q‖≤1)
    {s:ℝ} (gap:2*‖q‖<s) {xs:Layers} (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2)
    (y:ℂ) (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹) : (D L j q xs).eval y≠0 := by
  have hs:0<s := lt_of_le_of_lt (by positivity) gap
  have ny:y≠0 := norm_pos_iff.mp (hs.trans_le ly)
  have iy:s≤‖y⁻¹‖ := by rw [norm_inv,le_inv_comm₀ hs (norm_pos_iff.mpr ny)];exact uy
  have nbare (i:ℕ) : (bareD j i q).eval y≠0 := by
    by_cases eq:idx j i=0
    · simp [bareD,eq]
    · simp only [bareD,ite_eq_right eq,eval_add,eval_mul,eval_X,eval_C,eval_one]
      intro zero
      apply off_layer nq unit gap (neg_ne_zero.mpr eq) (sξ:=(-1:ℂ)) (by norm_num) (by norm_num) ly iy
      rw [zpow_neg]
      field_simp [zpow_ne_zero (idx j i) nq]
      linear_combination -zero
  have nrem (r:ℤ × ℂ) (hr:r∈xs) (notLayer:r.1≠edge j) :
      (pair (rootAt q (edge j) r)).eval y≠0 := by
    let a := rootAt q (edge j) r
    have ne (v:ℂ) (lv:s≤‖v‖) (iv:s≤‖v⁻¹‖) : a≠v :=
      off_layer nq unit gap (sub_ne_zero.mpr notLayer) (shell _ hr).1 (shell _ hr).2 lv iv
    simp only [pair,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    refine mul_ne_zero (sub_ne_zero.mpr (ne _ ly iy).symm) ?_
    intro zero
    apply ne _ iy (by simpa using ly)
    change rootAt q (edge j) r=_
    field_simp
    linear_combination -zero
  have rprod: (pairs (remaining q (edge j) xs)).eval y ≠0 := by
    rw [pairs,eval_list_prod]
    apply List.prod_ne_zero
    intro eq
    obtain ⟨p,hp,hpe⟩ := List.mem_map.mp eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    change b∈(xs.filter (fun r=>r.1≠edge j)).map (rootAt q (edge j)) at hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have m := List.mem_filter.mp hr
    exact nrem r m.1 (by simpa using m.2) hpe
  exact (show (C ((q^(edge j))^L)*pairs (remaining q (edge j) xs)*bareProd j q).eval y≠0 by
    simp only [eval_mul,eval_C,bareProd,eval_prod]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ nq)) rprod)
      (prod_ne_zero_iff.mpr (fun i _ => nbare i)))

end XXZ.FusionPhysicalAnnulus

namespace XXZ.FusionPhysicalAnnulus
open FusionWidePhysical (V W)
open FusionPhysicalShallowShift (Layers Marks actual)
open WronskianFusionEndpoint (ClearedWronskian)
open Filter

theorem ordinary_on_annulus {q:ℂ} (nq:q≠0) (unit:‖q‖≤1) {s:ℝ} (gap:2*‖q‖<s)
    {A:ℂ[X]} (mon:A.Monic) {xs:Layers} (marks:Marks q xs A)
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (j:ℕ) (y:ℂ) (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹)
    (outside:‖y‖<1/2 ∨ 2<‖y‖) : Ordinary q A j y := by
  have hs:0<s := lt_of_le_of_lt (by positivity) gap
  have ny:y≠0 := norm_pos_iff.mp (hs.trans_le ly)
  have iy:s≤‖y⁻¹‖ := by rw [norm_inv,le_inv_comm₀ hs (norm_pos_iff.mpr ny)];exact uy
  have off (f:ℤ) (ξ:ℂ) (h:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) : q^f*ξ≠y := by
    by_cases z:f=0
    · rw [z,zpow_zero,one_mul]
      rintro rfl
      rcases outside with hlo|hhi <;> linarith [h.1,h.2]
    · exact off_layer nq unit gap z h.1 h.2 ly iy
  constructor
  · intro i _ eq
    apply off (-(idx j i)) (-1) (by norm_num)
    rw [zpow_neg]
    field_simp [zpow_ne_zero (idx j i) nq]
    linear_combination -eq
  · intro i _ eq
    have mem := (mem_roots mon.ne_zero).mpr eq
    rw [←marks] at mem
    obtain ⟨r,hr,id⟩ := List.mem_map.mp (show _∈xs.map (actual q) from mem)
    apply off (r.1-(idx j i-1)) r.2 (shell _ hr)
    change q^r.1*r.2=q^(idx j i-1)*y at id
    rw [zpow_sub₀ nq]
    field_simp [zpow_ne_zero (idx j i-1) nq]
    linear_combination id

theorem on_wide_circles {L j:ℕ} {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0) (unit:‖q‖≤1)
    (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A)
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) {s:ℝ} (gap:2*‖q‖<s)
    (y:ℂ) (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹) (outside:‖y‖<1/2 ∨ 2<‖y‖) :
    (N j q A P xs).eval y/(D L j q xs).eval y=Z L j q A xs y := by
  apply (div_eq_iff (denominator_nonzero nq unit gap shell y ly uy)).mpr
  exact (numerator_on_ordinary mon deg recip nq wr marks y
    (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) gap |>.trans_le ly))
    (ordinary_on_annulus nq unit gap mon marks shell j y ly uy outside)).symm

private theorem pair_flip (xs:List ℂ) {y:ℂ} (ny:y≠0) :
    y^(2*xs.length)*(pairs xs).eval y⁻¹=(pairs xs).eval y := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    have hh:y^2*(pair a).eval y⁻¹=(pair a).eval y := by simp [pair];field_simp
    change y^(2*(xs.length+1))*((pair a)*(pairs xs)).eval y⁻¹=((pair a)*(pairs xs)).eval y
    rw [show 2*(xs.length+1)=2+2*xs.length by omega,pow_add,eval_mul,eval_mul]
    linear_combination (y^(2*xs.length)*(pairs xs).eval y⁻¹)*hh+(pair a).eval y*ih

theorem reflected_W {L:ℕ} {q y:ℂ} (nq:q≠0) (ny:y≠0) (A:ℂ[X])
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (j:ℕ) :
    W L q A j y= -W L q A j y⁻¹ := by
  unfold W
  rw [←sum_range_reflect _ (j+1),←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have it:=mem_range.mp hi
  rw [show 2*(((j+1-1-i:ℕ):ℤ))-(j:ℤ)= -(2*(i:ℤ)-j) by omega,
    FusionWidePhysical.flip L nq ny A recip]

def order (q:ℂ) (j:ℕ) (xs:Layers) :=
  2*(tails q j xs).length+2*(selected q (edge j) xs).length+(if Even j then 1 else 0)

theorem reflected_Z {L:ℕ} {q y:ℂ} (nq:q≠0) (ny:y≠0) (A:ℂ[X])
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (j:ℕ) (xs:Layers) :
    Z L j q A xs y= -(y^order q j xs)*Z L j q A xs y⁻¹ := by
  have u : y^(if Even j then 1 else 0)*(U j).eval y⁻¹=(U j).eval y := by
    by_cases even:Even j <;> simp [U,even]
    field_simp
    ring
  simp only [Z,order,pow_add]
  rw [reflected_W nq ny A recip j,←pair_flip (tails q j xs) ny,←pair_flip (selected q (edge j) xs) ny,←u]
  ring

theorem ev_ordinary {q:ℂ} (nq:q≠0) (A:ℂ[X]) (nz:A≠0) (j:ℕ) :
    ∀ᶠ y:ℂ in cofinite, Ordinary q A j y := by
  have shift (e:ℤ) : Function.Injective (fun y:ℂ=>q^e*y) := fun _ _ h=>mul_left_cancel₀ (zpow_ne_zero _ nq) h
  have barefree (i:ℕ) : ∀ᶠ y:ℂ in cofinite,q^(idx j i)*y+1≠0 := by
    filter_upwards [(shift (idx j i)).tendsto_cofinite (eventually_cofinite_ne (-1:ℂ))] with y hy
    intro zero
    apply hy
    linear_combination zero
  have afree (i:ℕ) : ∀ᶠ y:ℂ in cofinite,A.eval (q^(idx j i-1)*y)≠0 :=
    (shift _).tendsto_cofinite (finite_setOfPred_isRoot nz).compl_mem_cofinite
  exact ((range (j+1)).eventually_all.mpr (fun i _ => barefree i)).and
    ((range (j+2)).eventually_all.mpr (fun i _ => afree i))

theorem rational_inversion {L j:ℕ} {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0)
    (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A) (den:D L j q xs≠0) :
    ∀ᶠ y:ℂ in cofinite,(N j q A P xs).eval y/(D L j q xs).eval y=
      -(y^order q j xs)*((N j q A P xs).eval y⁻¹/(D L j q xs).eval y⁻¹) := by
  have eq : ∀ᶠ y:ℂ in cofinite,(N j q A P xs).eval y/(D L j q xs).eval y=Z L j q A xs y := by
    filter_upwards [eventually_cofinite_ne (0:ℂ),ev_ordinary nq A mon.ne_zero j,
      (finite_setOfPred_isRoot den).compl_mem_cofinite] with y ny ok good
    exact (div_eq_iff good).mpr (numerator_on_ordinary mon deg recip nq wr marks y ny ok).symm
  filter_upwards [eq,(@inv_injective ℂ _).tendsto_cofinite eq,eventually_cofinite_ne (0:ℂ)] with y ey ei ny
  rw [ey,reflected_Z nq ny A recip];exact congrArg (fun v => -(y^order q j xs)*v) ei.symm

end XXZ.FusionPhysicalAnnulus

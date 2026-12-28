import XXZ.PhaseThreeRadiusCompare
/-! Port of ../lean/XXZ/FusionPhysicalInteriorIdentity.lean (4.19).
    The two factorizations use the same marked polynomial with multiplicities. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalInteriorIdentity
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionWidePhysical (W V)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionInteriorPhysicalWeight (weight)
open FusionPhysicalInnerComparison (filtered inv_slope deep_slopes equal_slopes)
private def F (y a:ℂ) := 1-a*y
private def B (y a:ℂ) := 1-y/a
private def both (g:ℂ→ℂ) (q:ℂ) (k:ℤ) (a:ℤ × ℂ) :=
  (if k<a.1 then g (rootAt q k a) else 1)*(if k+2≤a.1 then g (rootAt q (k+2) a) else 1)
private def edgeB (q y:ℂ) (k:ℤ) (a:ℤ × ℂ) := if k≤a.1 then B y (rootAt q k a) else 1
private def eqB (y:ℂ) (k:ℤ) (a:ℤ × ℂ) := if a.1=k then 1-y/a.2 else 1
private def den (q y:ℂ) (k:ℤ) (a:ℤ × ℂ) := both (B y) q k a * both (F y) q k a
private def num (q y:ℂ) (k:ℤ) (a:ℤ × ℂ) := edgeB q y (k+2) a*edgeB q y (k+4) a*
  both (F (q*y)) q (k+1) a*eqB (q*y) (k+3) a

private theorem highs (g:ℂ→ℂ) (q:ℂ) (r:ℕ) (xs:Layers) :
    ((high q r xs).map g).prod=(xs.map (both g q ((r:ℤ)-1))).prod := by
  simp only [high,tails,selected,List.map_append,List.prod_append,List.map_map,Function.comp_def,
    filtered,←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  unfold both edge
  rw [show (r:ℤ)-1+2=r+1 by omega]
  rcases lt_trichotomy a.1 ((r:ℤ)+1) with h|h|h
  · simp [h.ne,h.asymm,not_le.mpr h]
  · simp [h]
  · simp [h,h.ne',h.le]

private theorem lowB (q y:ℂ) (e:ℤ) (xs:Layers) :
    middle y e xs*deep q y e xs=(xs.map (edgeB q y e)).prod := by
  simp only [middle,deep,←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  have unitB:unit q y e a=B y (rootAt q e a) := by rw [←inv_slope,B];ring
  rcases lt_trichotomy a.1 e with h|h|h
  · simp [edgeB,h.ne,h.asymm,not_le.mpr h]
  · simp [edgeB,h,B,rootAt]
  · simp [edgeB,h.ne',h,h.le,unitB]

private theorem inner (q y:ℂ) (r:ℕ) (xs:Layers) :
    innerFactor q y r xs=(U r).eval y*((high q r xs).map (F y)).prod := by
  unfold innerFactor high tails
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append]
  have d (e:ℤ) : ((shifted q e (xs.filter fun a=>e<a.1)).map (F y)).prod=reflectedDeep q y e xs := by
    simpa only [lin_eval] using! deep_slopes q y e xs
  have m : ((selected q (edge r) xs).map (F y)).prod=reflectedMiddle y (edge r) xs := by
    simpa only [lin_eval] using! equal_slopes q y (edge r) xs
  rw [m]
  simp only [shifted] at d
  rw [d,d]
  simp only [edge,U,Int.even_natCast]
  by_cases p:Even r <;> simp [p] <;> ring

private theorem prev_factor {q:ℂ} (nq:q≠0) (y:ℂ) (r:ℕ) (xs:Layers) (nz:∀a∈xs,a.2≠0) :
    normConstant q r xs*(pairs (tails q r xs)).eval y*(pairs (selected q (edge r) xs)).eval y =
      (-2:ℂ)⁻¹*(xs.map (den q y ((r:ℤ)-1))).prod := by
  rw [hnorm nq nz,lin_eval,lin_eval]
  have b : (List.map (fun a:ℂ => 1-a*y) ((high q r xs).map Inv.inv)).prod =
      ((high q r xs).map (B y)).prod := by
    rw [List.map_map];apply congrArg List.prod;apply List.map_congr_left
    intro a _;simp [B,div_eq_mul_inv,mul_comm]
  rw [b,highs,show (List.map (fun a:ℂ=>1-a*y) (high q r xs)).prod=((high q r xs).map (F y)).prod by rfl,highs,
    mul_assoc,←List.prod_map_mul];rfl

private theorem next_factor (q y:ℂ) (r:ℕ) (xs:Layers) :
    let k:ℤ:=(r:ℤ)-1
    (middle y (k+2) xs*middle y (k+4) xs*deep q y (k+2) xs*deep q y (k+4) xs)*
      (innerFactor q (q*y) (r+1:ℕ) xs*middle (q*y) (k+3) xs) =
      (U (r+1)).eval (q*y)*(xs.map (num q y k)).prod := by
  dsimp only
  rw [show middle y ((r:ℤ)-1+2) xs*middle y ((r:ℤ)-1+4) xs*deep q y ((r:ℤ)-1+2) xs*deep q y ((r:ℤ)-1+4) xs=
    (middle y ((r:ℤ)-1+2) xs*deep q y ((r:ℤ)-1+2) xs)*(middle y ((r:ℤ)-1+4) xs*deep q y ((r:ℤ)-1+4) xs) by ring,
    lowB,lowB,inner,highs]
  rw [show ((r+1:ℕ):ℤ)-1=(r:ℤ)-1+1 by omega]
  unfold middle
  change _*(_*(xs.map (eqB (q*y) ((r:ℤ)-1+3))).prod)=_
  change _ = _*(xs.map (fun a=>edgeB q y ((r:ℤ)-1+2) a*edgeB q y ((r:ℤ)-1+4) a*both (F (q*y)) q ((r:ℤ)-1+1) a*eqB (q*y) ((r:ℤ)-1+3) a)).prod
  simp only [List.prod_map_mul]
  ring

private theorem shiftedF {q:ℂ} (nq:q≠0) (y:ℂ) (e:ℤ) (a:ℤ × ℂ) :
    F (q*y) (rootAt q (e+1) a)=F y (rootAt q e a) := by
  unfold F rootAt
  rw [show a.1-(e+1)=(a.1-e)-1 by omega,zpow_sub₀ nq,zpow_one]
  field_simp

private theorem point {q:ℂ} (nq:q≠0) (y:ℂ) (k:ℤ) (a:ℤ × ℂ) (nz:den q y k a≠0) :
    num q y k a /den q y k a=weight q y a.2 (a.1-k).toNat := by
  have f1:=shiftedF nq y k a
  have f2:=shiftedF nq y (k+2) a
  rw [show (k+2)+1=(k+1)+2 by omega] at f2
  unfold num den both edgeB eqB at *
  rw [f1,f2]
  rcases a with ⟨f,t⟩
  dsimp only at *
  by_cases low:f≤k
  · simp [show ¬k<f by omega,show ¬k+2≤f by omega,show ¬k+4≤f by omega,
      show ¬k+1<f by omega,show ¬k+1+2≤f by omega,show f≠k+3 by omega,
      Int.toNat_of_nonpos (by omega : f-k≤0),weight]
  have main {n:ℕ} (h:f=k+(n:ℤ)) (big:4≤n) : 
      edgeB q y (k+4) (f,t) /B y (rootAt q k (f,t))=weight q y t (f-k).toNat := by
    have hn:n=(n-4)+4 := by omega
    have exp:f-(k+4)=((n-4:ℕ):ℤ) := by omega
    rw [edgeB,ite_eq_left (by dsimp;omega),rootAt,rootAt,B,B]
    simp only [show f-k=(n:ℤ) by omega,Int.toNat_natCast,exp,zpow_natCast]
    conv_rhs => rw [hn,weight]
    rw [←hn]
  by_cases big:k+4≤f
  · let n:ℕ := (f-k).toNat
    have hn:f=k+(n:ℤ) := by dsimp [n];omega
    have step:=main hn (by dsimp [n];omega)
    simp only [edgeB,ite_eq_left big] at step
    rw [←step]
    simp only [ite_eq_left big,ite_eq_left (by omega : k+2≤f),ite_eq_left (by omega : k<f),
      ite_eq_left (by omega : k+1<f),ite_eq_left (by omega : k+1+2≤f),ite_eq_right (by omega : f≠k+3),mul_one] at *
    apply (div_eq_div_iff nz (left_ne_zero_of_mul (left_ne_zero_of_mul nz))).mpr
    ring
  have small : f=k+1 ∨ f=k+2 ∨ f=k+3 := by omega
  rcases small with h|h|h <;> subst f
  all_goals simp (disch:=omega) only [ite_eq_left,ite_eq_right,rootAt,
    show ∀i:ℤ,k+i-k=i from by intros;omega,
    show ∀i j:ℤ,k+i-(k+j)=i-j from by intros;omega] at *
  all_goals norm_num [weight,F,B] at nz ⊢
  · exact mul_comm _ _
  · have cancel (b c f g:ℂ) (nb:b≠0) (nc:c≠0) (nf:f≠0) (ng:g≠0) :
        c*f/(b*c*(f*g))=b⁻¹*g⁻¹ := by field_simp
    exact cancel _ _ _ _ nz.1.1 nz.1.2 nz.2.1 nz.2.2
  · have cancel (b c f g x:ℂ) (nb:b≠0) (nc:c≠0) (nf:f≠0) (ng:g≠0) :
        c*(f*g)*x/(b*c*(f*g))=x/b := by field_simp
    exact cancel _ _ _ _ _ nz.1.1 nz.1.2 nz.2.1 nz.2.2

end XXZ.FusionPhysicalInteriorIdentity

namespace XXZ.FusionPhysicalInteriorIdentity
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionWidePhysical (W V)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionInteriorPhysicalWeight (weight)

private theorem quotient_list {q:ℂ} (nq:q≠0) (y:ℂ) (k:ℤ) (xs:Layers)
    (nd:(xs.map (den q y k)).prod≠0) :
    (xs.map (num q y k)).prod/(xs.map (den q y k)).prod =
      (xs.map fun a=>weight q y a.2 (a.1-k).toNat).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons] at nd ⊢
    rw [mul_div_mul_comm,point nq y k a (left_ne_zero_of_mul nd),ih (right_ne_zero_of_mul nd)]

private theorem glue (w v z u d ua t b c n:ℂ)
    (wrow:w=z/((-2:ℂ)⁻¹*d*u)) (vrow:v= -2*(c/t)/b) (fact:b*t=ua*n) :
    w/v=z/c*(ua/u)*(n/d) := by
  rw [wrow,vrow]
  calc
    _ = (z/(u*d))*((b*t)/c) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
      ring
    _ = _ := by rw [fact];simp only [div_eq_mul_inv,mul_inv_rev];ring

private theorem reversed_linear (zs:List ℂ) {y:ℂ} (old:(linear (zs.map Inv.inv)).eval y⁻¹≠0) :
    (linear zs).eval y≠0 := by
  simp only [lin_eval,List.map_map,Function.comp_def] at old ⊢
  apply List.prod_ne_zero
  intro zero
  obtain ⟨a,ha,ea⟩:=List.mem_map.mp zero
  have eq:a*y=1 := (sub_eq_zero.mp ea).symm
  have ie:a⁻¹*y⁻¹=1 := by simpa [mul_inv_rev,mul_comm] using congrArg Inv.inv eq
  apply old
  apply List.prod_eq_zero (List.mem_map.mpr ⟨a,ha,by simp [ie]⟩)

theorem wide_ratio {L r:ℕ} {A P J Jn:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ}
    (nq:q≠0) (uq:‖q‖≤1) (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A)
    (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) {s:ℝ} (gap:2*‖q‖<s) (y:ℂ)
    (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹) (outside:‖y‖<1/2 ∨ 2<‖y‖) (qy:‖q*y‖<1/2) {K:ℂ[X]}
    (fac:N r q A P xs=J*K) (at0:J.eval 0= -1) (atNext:Jn.eval 0= -1) (nJ:Jn.eval (q*y)≠0) :
    W L q A r y/V L q A ((r:ℤ)+2) y =
      J0 J y*(-K.eval y/(D L r q xs).eval y)/(J0 Jn (q*y)*Xi L q (q*y) (r+1:ℕ) xs Jn)*
      ((U (r+1)).eval (q*y)/(U r).eval y)*
      (xs.map fun a=>weight q y a.2 (a.1-((r:ℤ)-1)).toNat).prod := by
  let k:ℤ:=(r:ℤ)-1
  have nz:=marked_nonzero mon a0 marks
  have ok:=ordinary_on_annulus nq uq gap mon marks shell r y ly uy outside
  have a:=ok.2 r (by simp)
  have p:=ok.2 (r+1) (by simp)
  rw [show idx r r-1=(r:ℤ)-1 by unfold idx;ring] at a
  rw [show idx r (r+1)-1=edge r by unfold idx edge;push_cast;ring] at p
  have ab:=mul_ne_zero a p
  rw [shifted_pair mon a0 nq xs marks nz r y] at ab
  have ps:0<s := lt_of_le_of_lt (by positivity) gap
  have py:=ps.trans_le ly
  have rly:s≤‖y⁻¹‖ := by
    rw [norm_inv];simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr ps) py).mpr uy
  have ruy:‖y⁻¹‖≤ s⁻¹ := by rw [norm_inv];exact (inv_le_inv₀ py ps).mpr ly
  have rout:‖y⁻¹‖<1/2 ∨ 2<‖y⁻¹‖ := by
    rw [norm_inv];rcases outside with small|big
    · right;rw [lt_inv_comm₀ (by norm_num) py];simpa using small
    · left;rw [inv_lt_comm₀ py (by norm_num)];simpa using big
  have iok:=ordinary_on_annulus nq uq gap mon marks shell r y⁻¹ rly ruy rout
  have ia:=iok.2 r (by simp)
  have ip:=iok.2 (r+1) (by simp)
  rw [show idx r r-1=(r:ℤ)-1 by unfold idx;ring] at ia
  rw [show idx r (r+1)-1=edge r by unfold idx edge;push_cast;ring] at ip
  have iab:=mul_ne_zero ia ip
  rw [shifted_pair mon a0 nq xs marks nz r y⁻¹] at iab
  have lin:=reversed_linear _ (left_ne_zero_of_mul iab)
  have ufree:(U r).eval y≠0 := by
    by_cases even:Even r
    · simp only [U,ite_eq_left even,eval_add,eval_X,eval_one]
      intro eq
      have ey:y= -1 := eq_neg_of_add_eq_zero_left eq
      have no:‖y‖=1 := by simp [ey]
      rcases outside with l|l <;> linarith
    · simp [U,even]
  have hp:(xs.map (den q y k)).prod≠0 := by
    have f:=prev_factor nq y r xs nz
    rw [hnorm nq nz] at f
    have good:=mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ)⁻¹≠0) (left_ne_zero_of_mul ab)) lin
    rw [f] at good
    exact right_ne_zero_of_mul good
  have w0 := on_wide_circles (j:=r) mon deg recip nq uq wr marks shell gap y ly uy outside
  rw [fac,eval_mul,Z,prev_factor nq y r xs nz] at w0
  have we : W L q A r y=(J0 J y*(-K.eval y/(D L r q xs).eval y))/
      ((-2:ℂ)⁻¹*(xs.map (den q y k)).prod*(U r).eval y) := by
    apply (eq_div_iff <| mul_ne_zero (mul_ne_zero (by norm_num) hp) ufree).mpr
    rw [J0,at0]
    simp only [div_neg,div_one,neg_div,neg_mul_neg]
    dsimp only [k]
    linear_combination -w0
  have hnext:=FusionPhysicalInnerComparison.regular_denominator nq uq shell (r+1) qy
  have nJJ:J0 Jn (q*y)≠0:=div_ne_zero nJ (atNext ▸ neg_ne_zero.mpr one_ne_zero)
  have vv:=physical_row_compressed L mon a0 nq marks ((r+1:ℕ):ℤ) y Jn nJJ (left_ne_zero_of_mul hnext)
  let b:=middle y (k+2) xs*middle y (k+4) xs*deep q y (k+2) xs*deep q y (k+4) xs
  let t:=innerFactor q (q*y) (r+1:ℕ) xs*middle (q*y) (k+3) xs
  have ve:V L q A ((r:ℤ)+2) y =
      -2*(J0 Jn (q*y)*Xi L q (q*y) (r+1:ℕ) xs Jn/t)/b := by
    dsimp only [b,t]
    rw [show (r:ℤ)+2=((r+1:ℕ):ℤ)+1 by omega,
      show k+2=(((r+1:ℕ):ℤ)+1)-1 by dsimp[k];omega,
      show k+4=(((r+1:ℕ):ℤ)+1)+1 by dsimp[k];omega,
      show k+3=((r+1:ℕ):ℤ)+1 by dsimp[k];omega]
    exact vv
  rw [←quotient_list nq y k xs hp]
  exact glue _ _ _ _ _ _ t b _ _ we ve (next_factor q y r xs)

theorem actual_ratio {L r:ℕ} {A P J Jn:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ}
    (nq:q≠0) (uq:‖q‖≤1) (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A)
    (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) {s:ℝ} (gap:2*‖q‖<s) (y:ℂ)
    (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹) (innerY:‖y‖<1/2) {K:ℂ[X]}
    (fac:N r q A P xs=J*K) (at0:J.eval 0= -1) (atNext:Jn.eval 0= -1) (nJ:Jn.eval (q*y)≠0) :
    W L q A r y/V L q A ((r:ℤ)+2) y =
      J0 J y*(-K.eval y/(D L r q xs).eval y)/(J0 Jn (q*y)*Xi L q (q*y) (r+1:ℕ) xs Jn)*
      ((U (r+1)).eval (q*y)/(U r).eval y)*
      (xs.map fun a=>weight q y a.2 (a.1-((r:ℤ)-1)).toNat).prod := by
  apply wide_ratio mon deg a0 recip nq uq wr marks shell gap y ly uy (Or.inl innerY) _ fac at0 atNext nJ
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right uq (norm_nonneg y)]

end XXZ.FusionPhysicalInteriorIdentity

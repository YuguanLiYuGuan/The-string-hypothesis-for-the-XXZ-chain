import XXZ.PhaseThreeRadiusMarking

namespace XXZ.FusionWidePhysical
open Polynomial Finset
theorem W_first (L : ℕ) (q Y : ℂ) (A : ℂ[X]) :
    W L q A 1 Y=V L q A (-1) Y + V L q A 1 Y := by
  norm_num [W,sum_range_succ]
end XXZ.FusionWidePhysical
/-! From ../lean/XXZ/ (4.19). FusionPhysicalSmallerEndpoint supplies the
    endpoint factorization. StepTenNested and StepElevenBase prove the two
    inner-circle estimates uniformly at all occupied depths, at radius 256. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalSmallerEndpoint
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionWidePhysical FusionWideEndpoint
open FusionWideInterior (Inner)
open FusionPhysicalFirstUniform (markAt)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalRowComparison (lin_eval slopes)
open FusionPhysicalInnerComparison (slopes_right filtered deep_slopes equal_slopes)

def d (q : ℂ) (r : ℕ) (xs : Layers) :=
  count (markAt q (r:ℤ) xs)+count (markAt q ((r:ℤ)+2) xs)

def nums (J : ℂ[X]) := J.roots.toList.map Inv.inv

def dens (q : ℂ) (r : ℕ) (xs : Layers) :=
  (if Even r then [-1] else []) ++ high q r xs ++ (selected q (edge r) xs).map Inv.inv

private theorem ratios (xs : List ℂ) (z w : ℂ) :
    factors xs z w = (linear xs).eval z / (linear xs).eval w := by
  rw [lin_eval,lin_eval]
  induction xs with
  | nil => simp [factors]
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,mul_div_mul_comm]
    change (1-z*a)/(1-w*a)*factors xs z w=_
    rw [ih,mul_comm z a,mul_comm w a]

theorem j_linear {J : ℂ[X]} (mon : J.Monic) (at0 : J.eval 0= -1) (z : ℂ) :
    J0 J z=(linear (nums J)).eval z := by
  let a := J.roots.toList
  have eval (w : ℂ) : J.eval w=(a.map (fun u => w-u)).prod := by
    rw [(IsAlgClosed.splits J).eval_eq_prod_roots_of_monic mon]
    rw [←Multiset.prod_coe,←Multiset.map_coe];simp [a]
  have nz : ∀ u∈a, u≠0 := by
    intro u hu eq
    have hr:=isRoot_of_mem_roots (Multiset.mem_toList.mp hu)
    change J.eval u=0 at hr
    rw [eq,at0] at hr
    norm_num at hr
  rw [J0,eval,eval,lin_eval]
  change _=((a.map Inv.inv).map (fun x=>1-x*z)).prod
  generalize a=xs at nz ⊢
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.prod_cons,mul_div_mul_comm,zero_sub]
    have p : (z-u)/(-u)=1-u⁻¹*z := by field_simp [nz u (by simp)];ring
    rw [p]
    simpa only [zero_sub] using congrArg ((1-u⁻¹*z)*·) (ih (fun v hv => nz v (List.mem_cons_of_mem _ hv)))

private theorem middle_eq (q y : ℂ) (e : ℤ) (xs : Layers) :
    (linear ((selected q e xs).map Inv.inv)).eval y=middle y e xs := by
  simp only [lin_eval,selected,List.map_map,Function.comp_def,filtered,middle]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  by_cases h:a.1=e <;> simp [h,rootAt,div_eq_mul_inv,mul_comm]

private theorem den_eval (q y : ℂ) (r : ℕ) (xs : Layers) :
    (linear (dens q r xs)).eval y=innerFactor q y r xs*middle y ((r:ℤ)+1) xs := by
  have d0 (e:ℤ) : (linear ((xs.filter fun a=>e<a.1).map (rootAt q e))).eval y = reflectedDeep q y e xs :=
    deep_slopes q y e xs
  have ap (a b : List ℂ) : (linear (a++b)).eval y=(linear a).eval y*(linear b).eval y := by simp [linear]
  simp only [dens,high,tails,ap,d0,equal_slopes,middle_eq,innerFactor,Int.even_natCast]
  unfold edge
  by_cases ev:Even r <;> simp [ev,linear] <;> ring_nf <;> simp

private theorem raw_G (L : ℕ) {q : ℂ} (nq : q≠0) (j : ℤ) (xs : Layers) (z w : ℂ) :
    factors (List.replicate (2*L+1) (scaled q j)) (q*z) (q*w) *
      factors (negative q j ((markAt q (j-1) xs).shallow++(markAt q (j+1) xs).shallow)) (q*w) (q*z) =
    G L q z j xs/G L q w j xs := by
  have qs (y:ℂ) : q*y*scaled q j=q^j*y := by unfold scaled;field_simp
  have app (a b : List ℂ) (u v : ℂ) : factors (a++b) u v=factors a u v*factors b u v := by simp [factors]
  have sh (e:ℤ) (u v:ℂ) :
      factors ((markAt q e xs).shallow.map (fun a=>a⁻¹/q)) (q*u) (q*v) =
      shallow q u e xs/shallow q v e xs := by
    rw [←slopes_right q u e xs,←slopes_right q v e xs,←ratios]
    simp only [factors,markAt,FusionPhysicalRowComparison.shifted,List.map_map,Function.comp_def]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a ha
    have cancel (a b:ℂ) : q*b*(a/q)=b*a := by field_simp
    simp only [cancel]
  unfold negative
  simp only [List.map_append]
  change _*(((1-q*w*(-scaled q j))/(1-q*z*(-scaled q j)))*factors _ _ _)=_
  rw [app,sh,sh]
  simp only [factors,List.map_replicate,List.prod_replicate,qs,mul_neg,sub_neg_eq_add,div_pow,G]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem raw_endpoint (L : ℕ) (A : ℂ[X]) (mon : A.Monic) (at0 : A.eval 0=1) {q y : ℂ}
    (nq:q≠0) (ny:y≠0) (recip:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (r : ℕ)
    {xs : Layers} (marks : Marks q xs A) :
    let m:=markAt q (r:ℤ) xs
    let n:=markAt q ((r:ℤ)+2) xs
    V L q A (-((r:ℤ)+1)) y/V L q A ((r:ℤ)+1) y =
    -y^(d q r xs)*(G L q y⁻¹ ((r:ℤ)+1) xs/G L q y ((r:ℤ)+1) xs)*
      (((m.middle++n.middle).map (shellFactor y)).prod*factors (m.deep++n.deep) y⁻¹ y) := by
  dsimp only
  let j:ℤ:=(r:ℤ)+1
  have e1:j-1=(r:ℤ) := by dsimp [j];ring
  have e2:j+1=(r:ℤ)+2 := by dsimp [j];ring
  have nz:=marked_nonzero mon at0 marks
  have h:=direct_endpoint L A mon nq ny recip j (markAt q (j-1) xs) (markAt q (j+1) xs)
    (FusionPhysicalFirstUniform.marks_at nq marks _) (FusionPhysicalFirstUniform.marks_at nq marks _)
    (FusionPhysicalFirstUniform.roots_nonzero nq nz _) (FusionPhysicalFirstUniform.roots_nonzero nq nz _)
  simp only [endpoint,div_one,one_mul] at h
  rw [raw_G L nq j xs] at h
  simp only [e1,e2] at h
  exact h

theorem count_filter (xs : Layers) (p : ℤ × ℂ → Bool) :
    (xs.filter p).length = (xs.map fun a => if p a then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : p a <;> simp [h,ih,add_comm]

theorem coefficients_le (q : ℂ) (r : ℕ) (xs : Layers) :
    3*(high q r xs).length+(selected q (edge r) xs).length≤4*d q r xs := by
  induction xs with
  | nil => simp [high,tails,selected,d,count,markAt]
  | cons a xs ih =>
    simp only [high,tails,selected,List.length_append,List.length_map,d,count,markAt] at ih ⊢
    simp only [count_filter,List.map_cons,List.sum_cons,decide_eq_true_eq] at ih ⊢
    unfold edge at ih ⊢
    split_ifs <;> omega

theorem previous_count {q : ℂ} (r : ℕ) (xs : Layers) {J : ℂ[X]}
    (degree : J.natDegree=order q r xs) (active : 1≤d q r xs) :
    (nums J).length+(dens q r xs).length≤6*d q r xs := by
  have hc := coefficients_le q r xs
  have cap : (nums J).length≤2*(high q r xs).length+(if Even r then 1 else 0) := by
    have hr:=J.card_roots'
    rw [degree] at hr
    simpa only [nums,List.length_map,Multiset.length_toList,order,high,List.length_append,Nat.mul_add,
      Nat.add_assoc] using hr
  by_cases par:Even r <;> simp only [dens,par,ite_true,ite_false,List.length_append,List.length_map,
    List.length_cons,List.length_nil,Nat.zero_add] at cap ⊢ <;> omega

/-- The same two lists of slopes determine both the compressed angular log
and the ratio of positive endpoint terms evaluated at reciprocal probes. -/
theorem compressed_G {L r:ℕ} {A J:ℂ[X]} {q y:ℂ} {xs:Layers} {E:ℂ→ℂ} {R:ℝ}
    (prior : Prior L r q A xs (1/R) J E) (nq:q≠0) (uq:‖q‖≤1)
    (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) (large:8≤R)
    (p1 : ‖q*y‖≤2*(1/R)) (p2 : ‖q*y⁻¹‖≤2*(1/R)) :
    G L q y⁻¹ ((r:ℤ)+1) xs/G L q y ((r:ℤ)+1) xs =
    (Xi L q (q*y⁻¹) r xs J/Xi L q (q*y) r xs J)*
    (factors (nums J) (q*y⁻¹) (q*y)*factors (dens q r xs) (q*y) (q*y⁻¹)) := by
  have ps : 0<R := by linarith
  have little : 2*(1/R)<1/2 := by rw [mul_one_div,div_lt_iff₀ ps];linarith
  have comp (a:ℂ) (ha:‖q*a‖≤2*(1/R)) :
      G L q a ((r:ℤ)+1) xs=
      (linear (nums J)).eval (q*a)*Xi L q (q*a) r xs J/(linear (dens q r xs)).eval (q*a) := by
    rw [←j_linear prior.monic prior.origin,den_eval]
    apply compressed L nq
    · apply div_ne_zero _ (prior.origin ▸ (neg_ne_zero.mpr one_ne_zero))
      intro bad
      exact (not_lt_of_ge ha) (prior.location _ ((mem_roots prior.monic.ne_zero).mpr bad)).1
    · exact left_ne_zero_of_mul (FusionPhysicalInnerComparison.regular_denominator nq uq shell r (ha.trans_lt little))
  rw [comp _ p2,comp _ p1,ratios,ratios]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem d_positive (q : ℂ) (r : ℕ) (xs : Layers) (h : ∃a∈xs, (r:ℤ)≤a.1) : 1≤d q r xs := by
  obtain ⟨a,ha,low⟩:=h
  rcases eq_or_lt_of_le low with eq|lt
  · have m : a∈xs.filter (fun x => decide (x.1=(r:ℤ))) := List.mem_filter.mpr ⟨ha,by simp [eq]⟩
    have p:=List.length_pos_of_mem m
    simp only [d,count,markAt,selected,List.length_map]
    omega
  · have m : a∈xs.filter (fun x => decide ((r:ℤ)<x.1)) := List.mem_filter.mpr ⟨ha,by simp [lt]⟩
    have p:=List.length_pos_of_mem m
    simp only [d,count,markAt,selected,List.length_map]
    omega

end XXZ.FusionPhysicalSmallerEndpoint
end
noncomputable section
open Polynomial

namespace XXZ.StepTenInner
open FusionWideEndpoint
open FusionWideInterior (Inner)
open FusionAnnularRemainder (InShell)
open FusionWideEndpoint (bounded_prod)
open FusionWideInterior (radii)

private theorem frac {u v : ℂ} (hu:‖u‖≤1/10000) (hv:‖v‖≤1/10000) :
    ‖(1-u)/(1-v)‖≤1001/1000 := by
  have a:=norm_sub_le (1:ℂ) u
  have b:=norm_sub_norm_le (1:ℂ) v
  rw [norm_one] at a b
  rw [norm_div,div_le_iff₀ (by linarith)]
  linarith

private theorem sh {Y z:ℂ} (h:‖Y‖≤2/256) (p:InShell z) :
    ‖shellFactor Y z‖≤41/20 := by
  have nz:z≠0:=norm_pos_iff.mp (by linarith [p.1])
  have a:=norm_sub_le Y z
  have b:=norm_sub_norm_le (1:ℂ) (Y*z)
  rw [norm_one,norm_mul] at b
  have f:=mul_le_mul h p.2 (norm_nonneg z) (by norm_num)
  unfold shellFactor
  rw [show -z*(1-Y/z)=Y-z by field_simp;ring,norm_div,div_le_iff₀ (by linarith)]
  linarith [p.2]

theorem scaled {R:ℝ} (large:R=256) {q:ℂ} (tiny:‖q‖≤1/2^32) : ‖q‖*R^2≤1/4 := by
  subst R
  linarith

theorem ep (d:ℕ) (nums dens xs tail:List ℂ) {q Y xo xi:ℂ} {R:ℝ}
    (large:R=256) (tiny:‖q‖≤1/2^32) (hy:Inner R Y) (active:1≤d)
    (count:xs.length+2*tail.length=d) (shell:∀a∈xs,InShell a)
    (deeper:∀a∈tail,‖a‖≤2*‖q‖) (prev:Previous R d nums dens xo xi)
    (unit:‖xo/xi‖≤21/11) : ‖endpoint d nums dens xs tail q Y xo xi‖≤1/32 := by
  subst R
  obtain ⟨deg,ns,ds,_⟩:=prev
  obtain ⟨_,yi,_⟩:=radii (by norm_num) hy
  have ys:‖Y‖≤2/256:=by
    rcases hy with h|h <;> rw [h]
    norm_num
  have yy:‖Y‖≤256:=by linarith
  have j(w a:ℂ)(hw:‖w‖≤256)(ha:‖a‖≤256/2):‖q*w*a‖≤1/10000:=by
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul tiny hw (norm_nonneg _) (by positivity)) ha
      (norm_nonneg _) (by positivity)).trans (by norm_num)
  have t(w a:ℂ)(hw:‖w‖≤256)(ha:‖a‖≤2*‖q‖):‖w*a‖≤1/10000:=by
    rw [norm_mul]
    linarith [mul_le_mul hw ha (norm_nonneg _) (by norm_num)]
  have n:‖factors nums (q*Y⁻¹) (q*Y)‖≤(1001/1000)^nums.length:=
    bounded_prod (by norm_num) (fun a ha=>frac (j _ _ yi (ns a ha)) (j _ _ yy (ns a ha)))
  have m:‖factors dens (q*Y) (q*Y⁻¹)‖≤(1001/1000)^dens.length:=
    bounded_prod (by norm_num) (fun a ha=>frac (j _ _ yy (ds a ha)) (j _ _ yi (ds a ha)))
  have u:‖factors tail Y⁻¹ Y‖≤((41/20)^2)^tail.length:=
    bounded_prod (by norm_num) (fun a ha=>(frac (t _ _ yi (deeper a ha)) (t _ _ yy (deeper a ha))).trans (by norm_num))
  have v:‖(xs.map (shellFactor Y)).prod‖≤(41/20)^xs.length:=
    bounded_prod (by norm_num) (fun a ha=>sh ys (shell a ha))
  have nm:‖factors nums (q*Y⁻¹) (q*Y)*factors dens (q*Y) (q*Y⁻¹)‖≤((1001/1000)^6)^d:=by
    rw [norm_mul,←pow_mul]
    apply (mul_le_mul n m (norm_nonneg _) (by positivity)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) deg
  have vu:=mul_le_mul v u (norm_nonneg _) (by positivity)
  rw [←norm_mul,←pow_mul,←pow_add,count] at vu
  have unit':‖xo/xi‖≤(21/11)^d:=unit.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤21/11) active)
  unfold endpoint
  rw [norm_mul,norm_mul,norm_neg,norm_pow]
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ys d)
    (by rw [norm_mul]; exact mul_le_mul unit' nm (norm_nonneg _) (by positivity) :
      ‖xo/xi*(factors nums (q*Y⁻¹) (q*Y)*factors dens (q*Y) (q*Y⁻¹))‖≤(21/11)^d*((1001/1000)^6)^d)
    (norm_nonneg _) (by positivity)) vu (norm_nonneg _) (by positivity)).trans
  rw [←mul_pow,←mul_pow,←mul_pow]
  apply (pow_le_pow_left₀ (by positivity) (by norm_num : (2/256:ℝ)*(21/11*(1001/1000)^6)*(41/20)≤1/32) d).trans
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/32) (by norm_num : (1:ℝ)/32≤1) active
end XXZ.StepTenInner

namespace XXZ.FusionPhysicalFirstUniform
open FusionPhysicalShallowShift (Layers Marks actual marked_nonzero)
open FusionPhysicalAnnulus (rootAt selected)
open FusionWidePhysical (Mark count V W scaled negative)
open FusionAnnularRemainder (InShell)
open FusionWideInterior (Inner)
open FusionPhysicalBaseRow (flip)
theorem nearInnerTen {L : ℕ} (hL:0<L) {A:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0)
    {xs:Layers} (marks:Marks q xs A) (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2)
    {R:ℝ} (large:R=256) (tiny:‖q‖≤1/2^32) (Y:ℂ) (circ:Inner R Y) :
    ‖W L q A 1 Y/V L q A 1 Y-1‖≤1/32 := by
  have thin:=StepTenInner.scaled large tiny
  have rp:0<R := by linarith
  have R8 : 8≤R := by linarith
  have qR : ‖q‖*R≤1/4 := by
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (by linarith : 0≤R-1)]
  have qsmall : ‖q‖<1/4 := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad rp.le]
  have uq : ‖q‖≤1 := by linarith
  have mir := FusionPhysicalBaseRow.reciprocal_marks nq qsmall marks (FusionPhysicalBaseRow.reciprocal_roots mon deg a0 recip) shell
  let m := markAt q 0 xs
  let n := markAt q 2 xs
  let d := count m + count n
  have len := length_marks deg marks
  have cnt : count m=L := (center_count (q:=q) mir).trans len
  have act : 1≤d := by dsimp [d];omega
  have scale : scaled q 1=1 := by simp [scaled,nq]
  have ys : 1/R≤‖Y‖ ∧ ‖Y‖≤2/R := by
    rcases circ with h|h <;> rw [h] <;> constructor <;> first | exact le_rfl | (gcongr; norm_num)
  have yp : 0<‖Y‖ := (one_div_pos.mpr rp).trans_le ys.1
  have yh : ‖Y‖<1/2 := ys.2.trans_lt (by rw [div_lt_iff₀ rp];linarith)
  have gap : 2*‖q‖<1/R := by rw [lt_div_iff₀ rp];nlinarith
  have ok := FusionPhysicalAnnulus.ordinary_on_annulus nq uq gap mon marks shell 1 Y ys.1
    (by rw [one_div,inv_inv];linarith) (Or.inl yh)
  have v₀ := ok.2 1 (by simp)
  have v₂ := ok.2 2 (by simp)
  have bare := ok.1 1 (by simp)
  norm_num [FusionPhysicalAnnulus.idx] at v₀ v₂ bare
  have raw : q*Y-1 ≠0 := by
    have est:=mul_le_mul uq yh.le (norm_nonneg _) zero_le_one
    intro zero
    have ne := congrArg norm (sub_eq_zero.mp zero)
    rw [norm_one,norm_mul] at ne
    linarith
  have nv : V L q A 1 Y≠0 := by
    simp only [V,sub_self,one_mul,show (1:ℤ)+1=2 by decide,zpow_ofNat,pow_one,pow_zero]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ raw)) (mul_ne_zero (mul_ne_zero bare v₀) v₂)
  have nz := marked_nonzero mon a0 marks
  have est := FusionWidePhysical.direct_endpoint L A mon nq (norm_pos_iff.mp yp) recip 1 m n
    (marks_at nq marks 0) (marks_at nq marks 2) (roots_nonzero nq nz 0) (roots_nonzero nq nz 2)
  rw [FusionWidePhysical.W_first,add_div,div_self nv,add_sub_cancel_right,est]
  apply StepTenInner.ep d _ _ _ _ large tiny circ act
  · dsimp [d,count];simp only [List.length_append];omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (middle_bound shell 0 a) (middle_bound shell 2 a)
  · intro a ha
    exact (List.mem_append.mp ha).elim (deep_bound nq uq shell 0 a) (deep_bound nq uq shell 2 a)
  · refine ⟨?_,?_,?_,by norm_num,by norm_num⟩
    · have h0:=lengths q 0 xs
      have h2:=lengths q 2 xs
      simp only [negative,List.length_cons,List.length_map,List.length_replicate,List.length_append]
      change 2*L+1+((m.shallow.length+n.shallow.length)+1)≤6*d
      change m.deep.length+m.middle.length+m.shallow.length=xs.length at h0
      change n.deep.length+n.middle.length+n.shallow.length=xs.length at h2
      dsimp [d]
      omega
    · intro z hz
      have one:z=1 := (List.eq_of_mem_replicate hz).trans scale
      rw [one,norm_one];linarith
    · intro z hz
      rcases List.mem_cons.mp hz with eq|mem
      · rw [eq,scale,norm_neg,norm_one];linarith
      · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp mem
        have bound:‖a⁻¹/q‖≤2 := (List.mem_append.mp ha).elim (shallow_bound nq uq shell 0 a) (shallow_bound nq uq shell 2 a)
        linarith

  · norm_num
end XXZ.FusionPhysicalFirstUniform
namespace XXZ.FusionPhysicalSmallerEndpoint
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionWidePhysical FusionWideEndpoint
open FusionWideInterior (Inner)
open FusionPhysicalFirstUniform (markAt)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalRowComparison (lin_eval slopes)
open FusionPhysicalInnerComparison (slopes_right filtered deep_slopes equal_slopes)
open FusionWideInterior (radii)
theorem uniformInnerTen {L r:ℕ} {A J:ℂ[X]} {q:ℂ} {xs:Layers} {E:ℂ→ℂ} {R:ℝ}
    (mon:A.Monic) (at0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹)
    (nq:q≠0) (marks:Marks q xs A) (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2)
    (prior : Prior L r q A xs (1/R) J E) (large:R=256)
    (tiny:‖q‖≤1/2^32) (active:1≤d q r xs) (y:ℂ) (circ:Inner R y) :
    ‖V L q A (-((r:ℤ)+1)) y/V L q A ((r:ℤ)+1) y‖≤1/32 := by
  have thin:=StepTenInner.scaled large tiny
  let m:=markAt q (r:ℤ) xs
  let n:=markAt q ((r:ℤ)+2) xs
  have big : 8≤R := by linarith
  have rp : 0<R := by linarith
  obtain ⟨ys,yi,_⟩ := radii big circ
  have qr : ‖q‖*R≤1/4 := by
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (show 0≤R-1 by linarith)]
  have uq : ‖q‖≤1 := by nlinarith [mul_le_mul_of_nonneg_left big (norm_nonneg q)]
  have inside (a:ℂ) (ha:‖a‖≤R) : ‖q*a‖≤2*(1/R) := by
    rw [norm_mul,mul_one_div,le_div_iff₀ rp]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (norm_nonneg q)) rp.le]
  have p1 := inside y (by linarith)
  have p2 := inside y⁻¹ yi
  have prev : Previous R (d q r xs) (nums J) (dens q r xs)
      (Xi L q (q*y⁻¹) r xs J) (Xi L q (q*y) r xs J) := by
    refine ⟨previous_count r xs prior.degree active,?_,?_,?_,(prior.inner _ p1).2⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
      have bound:2/R<‖a‖ := by simpa only [mul_one_div] using (prior.location a (Multiset.mem_toList.mp ha)).1
      have ap:= (div_pos (by norm_num : (0:ℝ)<2) rp).trans bound
      rw [div_lt_iff₀ rp] at bound
      rw [norm_inv,←one_div,div_le_iff₀ ap]
      linarith
    · intro z hz
      change z∈(_++_++_) at hz
      rcases List.mem_append.mp hz with prev|mid
      · rcases List.mem_append.mp prev with parity|highz
        · by_cases ev:Even r
          · have zz:z= -1 := by simpa [ev] using parity
            rw [zz];norm_num;linarith
          · simp [ev] at parity
        · exact ((slopes nq uq shell r).1 _ highz).trans (by linarith)
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mid
        have loc:=FusionPhysicalFirstUniform.middle_bound (q:=q) shell (edge r) a ha
        have inv : ‖a⁻¹‖≤2 := by
          rw [norm_inv,←one_div,div_le_iff₀ (by linarith [loc.1] : 0<‖a‖)];linarith [loc.1]
        linarith
    · have z := (prior.inner _ p2).1
      have e := norm_sub_norm_le (Xi L q (q*y⁻¹) r xs J) (1:ℂ)
      rw [norm_one] at e
      linarith
  have ny : y≠0 := norm_pos_iff.mp (by rcases circ with h|h <;> rw [h] <;> positivity)
  rw [raw_endpoint L A mon at0 nq ny recip r marks,compressed_G prior nq uq shell big p1 p2]
  apply StepTenInner.ep (d q r xs) (nums J) (dens q r xs)
    (m.middle++n.middle) (m.deep++n.deep) large tiny circ active
  · simp [m,n,d,count];omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (FusionPhysicalFirstUniform.middle_bound shell _ a)
      (FusionPhysicalFirstUniform.middle_bound shell _ a)
  · intro a ha
    exact (List.mem_append.mp ha).elim (FusionPhysicalFirstUniform.deep_bound nq uq shell _ a)
      (FusionPhysicalFirstUniform.deep_bound nq uq shell _ a)
  · exact prev
  · have o:=(prior.inner _ p2).1
    have i:=(prior.inner _ p1).1
    have a:=norm_sub_norm_le (Xi L q (q*y⁻¹) r xs J) (1:ℂ)
    have b:=norm_sub_norm_le (1:ℂ) (Xi L q (q*y) r xs J)
    rw [norm_one] at a b
    rw [norm_sub_rev] at i
    rw [norm_div,div_le_iff₀ (by linarith)]
    linarith

end XXZ.FusionPhysicalSmallerEndpoint

namespace XXZ.FusionPhysicalRowInduction
open FusionPhysicalShallowShift (Layers Marks)
open FusionPhysicalAnnulus
open FusionWidePhysical (W V)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalInteriorDegrees (H)
open WronskianFusionEndpoint (ClearedWronskian)
theorem all_of_endpointInnerTen {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (tiny:‖q‖≤1/2^32)
    (last:Active xs D)
    (step:∀j:ℕ, j+2≤D → Active xs (j+2) →
      PhysicalRow L (j+1) q A P xs (1/R) (1/16) → Endpoint L q A R (j+2)) :
    ∀j≤D,PhysicalRow L j q A P xs (1/R) (1/16) := by
  have thin:=StepTenInner.scaled large tiny
  have r8:8≤R := by linarith
  have pR:0<R := by linarith
  have near:‖q‖*R≤1/4 := by
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) pR.le) (by linarith : 0≤R-1)]
  have gap:2*‖q‖<1/R := by rw [lt_div_iff₀ pR];linarith
  have s:1/R≤1/8 := one_div_le_one_div_of_le (by norm_num) r8
  have ps:0<1/R := one_div_pos.mpr pR
  have uq:‖q‖≤1 := by linarith
  have c:2048*R*‖q‖≤1/32 := by
    rw [large]; linarith only [tiny]
  have opts (y:ℂ) (hy:‖y‖=1/R ∨ ‖y‖=2*(1/R)) :
      1/R≤‖y‖ ∧ ‖y‖≤(1/R)⁻¹ ∧ ‖y‖<1/2 := by
    have ir:(1/R)⁻¹=R := by simp
    rw [ir]
    rcases hy with h|h <;> exact ⟨by linarith,by linarith,by linarith⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro leD
    apply FusionPhysicalRowComparison.physical src.monic src.degree src.origin src.reciprocal nq uq
      src.wronskian src.marks src.shell gap (by linarith) (by norm_num)
    intro y hy
    obtain ⟨ly,uy,yi⟩:=opts y hy
    have non:=regular (j:=j) src nq uq gap ly uy yi
    cases j with
    | zero =>
      change V L q A 0 y≠0 at non
      simp [W,non]
    | succ j =>
      cases j with
      | zero =>
        have inr:FusionWideInterior.Inner R y := by simpa [FusionWideInterior.Inner,div_eq_mul_inv] using hy
        exact (FusionPhysicalFirstUniform.nearInnerTen src.positive src.monic src.degree src.origin
          src.reciprocal nq src.marks src.shell large tiny y inr).trans (by norm_num)
      | succ j =>
        have active:Active xs (j+2) := by
          obtain ⟨a,ha,ord⟩:=last
          exact ⟨a,ha,by push_cast;omega⟩
        have p:=ih (j+1) (by omega) (by omega)
        have o:=ih j (by omega) (by omega)
        have i:=FusionPhysicalInteriorBound.actual src.monic src.degree src.origin src.reciprocal nq
          src.wronskian src.marks src.shell r8 near o p (active_H active) hy
        have e:=step j leD active p y hy
        have est:(2048*R*‖q‖)^(H j xs)≤1/32 := by
          apply (pow_le_pow_left₀ (by positivity) c _).trans
          simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/32) (by norm_num : (1/32:ℝ)≤1) (active_H active)
        have h:=FusionWidePhysical.normalized_sum L j q y A non
        rw [h]
        apply (norm_add_le _ _).trans
        have b₁:‖V L q A (-(↑(j+2):ℤ)) y/V L q A (↑(j+2):ℤ) y‖≤1/32 := e
        have b₂:‖W L q A j y/V L q A (↑(j+2):ℤ) y‖≤1/32 := by
          simpa only [Nat.cast_add,Nat.cast_ofNat] using i.trans est
        linarith

end XXZ.FusionPhysicalRowInduction

namespace XXZ.FusionPhysicalAllRows
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalPriorRow (Prior)

theorem allInnerTen {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (tiny:‖q‖≤1/2^32)
    (last:Active xs D) :
    ∀j≤D, PhysicalRow L j q A P xs (1/R) (1/16) := by
  have thin:=StepTenInner.scaled large tiny
  apply FusionPhysicalRowInduction.all_of_endpointInnerTen src nq large tiny last
  intro j _ act prev
  have rp:0<R := by linarith
  have qR:‖q‖*R≤1/4 := by
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (by linarith : 0≤R-1)]
  have gap:2*‖q‖<1/R := by rw [lt_div_iff₀ rp];linarith
  have small:1/R<1/4 := by rw [div_lt_iff₀ rp];linarith
  obtain ⟨J,E,p⟩:=FusionPhysicalPriorRow.from_row src.monic src.degree src.reciprocal nq (by linarith)
    src.wronskian src.marks src.shell gap small prev
  have active:1≤FusionPhysicalSmallerEndpoint.d q (j+1) xs := by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,h⟩:=act
    exact ⟨a,ha,by push_cast at h ⊢;omega⟩
  intro y hy
  have circles:FusionWideInterior.Inner R y := by simpa [FusionWideInterior.Inner,div_eq_mul_inv] using hy
  have b:=FusionPhysicalSmallerEndpoint.uniformInnerTen src.monic src.origin src.reciprocal nq
    src.marks src.shell p large tiny active y circles
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show ∀a:ℤ, a+1+1=a+2 from fun a=>by omega] using b

end XXZ.FusionPhysicalAllRows
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalAllRows
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalPriorRow (Prior)
/-- For an actual marked Wronskian solution the two fixed circles work at
every occupied depth at once. There is no initial error hypothesis or
induction hypothesis among the premises of the theorem. -/
theorem allEleven {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) :
    ∀j≤D, PhysicalRow L j q A P xs (1/R) (1/16) := by
  exact allInnerTen src nq large (by rw [large] at thin;linarith) last
end XXZ.FusionPhysicalAllRows

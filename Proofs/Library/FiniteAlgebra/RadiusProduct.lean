import XXZ.PhaseThreeRadiusAllRows
/-! From ../lean/XXZ/ (4.19): StepNineRatio (one_root and order_le),
    StepTenProduct, StepElevenProduct, StepElevenEstimate, StepElevenProductSharp,
    StepElevenWeight and StepElevenFactorsBound.coeff_boundEleven. -/
/-! The anti-reciprocal polynomial contributes one fixed linear factor.
For all the other roots, multiply estimates at y and its inverse and
keep a factor of the root modulus. Their product is one, independently of the degree. -/
noncomputable section
open Polynomial
namespace XXZ.StepNineRatio
open FusionPhysicalShallowShift
open FusionPhysicalAnnulus FusionPhysicalInteriorDegrees
theorem one_root {J:ℂ[X]} (m:J.Monic) (r:J.reverse= -J) : (1:ℂ)∈J.roots := by
  let _ : Invertible (1:ℂ) := invertibleOfNonzero one_ne_zero
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) (1:ℂ) J
  simp only [invOf_eq_inv,inv_one,one_pow,mul_one] at e
  have h:J.reverse.eval 1=J.eval 1:=e
  rw [r,eval_neg] at h
  apply (mem_roots m.ne_zero).mpr
  change J.eval 1=0
  linear_combination (-1/2:ℂ)*h

theorem order_le (q:ℂ) (r:ℕ) (xs:Layers) : order q r xs ≤ 2*H r xs+1 := by
  induction xs with
  | nil => by_cases h:Even r <;> simp [order,tails,selected,H,h]
  | cons a xs ih =>

    simp only [order,tails,selected,List.length_append,List.length_map,
      FusionPhysicalSmallerEndpoint.count_filter,List.map_cons,H,List.sum_cons,
      decide_eq_true_eq] at ih ⊢
    unfold edge at ih ⊢
    split_ifs <;> omega
end XXZ.StepNineRatio
end
noncomputable section
open Polynomial
namespace XXZ.StepTenProduct
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalInteriorDegrees
open FusionPhysicalRowInduction (Source Active)
open FusionWronskianRootShell (shell)
open StepNineRatio (one_root)
open FusionWronskianNormalized (rev_eval)
open FusionWideEndpoint (bounded_prod)

private theorem single {R:ℝ} (big:R=256) {y a:ℂ} (hy:‖y‖≤8) (low:1/8≤‖y‖) (ny:y≠0)
    (lo:2*(1/R)<‖a‖) (hi:‖a‖<(2*(1/R))⁻¹) :
    ‖y-a‖ * (‖y‖ * ‖y⁻¹-a‖) ≤ (140*‖y‖)*‖a‖ := by
  have rp:0<R:=by linarith
  rw [show 2*(1/R)=2/R by ring,div_lt_iff₀ rp] at lo
  rw [show (2*(1/R))⁻¹=R/2 by field_simp] at hi
  have j:‖y‖ * ‖y⁻¹-a‖≤1+‖y‖*‖a‖:=by
    rw [←norm_mul,mul_sub,mul_inv_cancel₀ ny]
    simpa only [norm_one,norm_mul] using norm_sub_le (1:ℂ) (y*a)
  apply (mul_le_mul (norm_sub_le y a) j (by positivity) (by positivity)).trans
  subst R
  have b:‖a‖^2+1≤129*‖a‖:=by
    nlinarith [mul_nonneg (show 0≤‖a‖-1/128 by linarith) (show 0≤128-‖a‖ by linarith)]
  have c:‖y‖^2+1≤9*‖y‖:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hy)]
  nlinarith only [mul_le_mul_of_nonneg_left b (norm_nonneg y),
    mul_le_mul_of_nonneg_left c (norm_nonneg a),mul_nonneg (norm_nonneg y) (norm_nonneg a)]

private theorem product_bound {R:ℝ} (big:R=256) {y:ℂ} (hy:‖y‖≤8) (low:1/8≤‖y‖) (ny:y≠0)
    (s:Multiset ℂ) (hs:∀a∈s,2*(1/R)<‖a‖ ∧ ‖a‖<(2*(1/R))⁻¹) :
    ‖(s.map (y-·)).prod‖ * (‖y‖^s.card * ‖(s.map (y⁻¹-·)).prod‖) ≤
      (140*‖y‖)^s.card * ‖(s.map ((0:ℂ)-·)).prod‖ := by
  have rp:0<R:=by linarith
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨u,v⟩:=hs a (by simp)
    have ha:=single big hy low ny u v
    have b:=ih (fun x hx=>hs x (Multiset.mem_cons_of_mem hx))
    have m:=mul_le_mul ha b (by positivity) (by positivity)
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,
      zero_sub,norm_neg,pow_succ] at m ⊢
    linarith only [m]

private theorem combine {k d n:ℕ} {x:ℝ} (hx:1/8≤x) (hk:k≤2*n) (hd:d≤3*n) :
    9^2*(140*x)^k*((1001/1000)^d)^2 ≤ (9*(141*x)^n)^2 := by
  have xp:0≤x:=by linarith
  have a:=pow_le_pow_right₀ (show 1≤140*x by linarith) hk
  have b:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤1001/1000) hd
  rw [mul_pow (9:ℝ) ((141*x)^n), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul a (pow_le_pow_left₀ (by positivity) b 2) (by positivity) (by positivity)).trans
  rw [mul_comm 2 n,pow_mul (140*x) n 2,pow_mul (1001/1000:ℝ),←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) n) 2

private theorem eval_ratio (p : ℂ[X]) (mon : p.Monic) (u v : ℂ)
    (each : ∀ a∈p.roots, ‖(u-a)/(v-a)‖≤1001/1000) :
    ‖p.eval u/p.eval v‖≤(1001/1000)^p.natDegree := by
  let xs := p.roots.toList
  have list (z : ℂ) : p.eval z=(xs.map (fun a => z-a)).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic mon]
    rw [←Multiset.prod_coe,←Multiset.map_coe]
    simp [xs]
  have ratio (ys : List ℂ) : (ys.map (u-·)).prod/(ys.map (v-·)).prod=(ys.map (fun a => (u-a)/(v-a))).prod := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.map_cons,List.prod_cons,mul_div_mul_comm,ih]
  rw [list,list,ratio]
  have e := bounded_prod (xs:=xs) (F:=fun a => (u-a)/(v-a)) (by norm_num : (0:ℝ)≤1001/1000)
    (fun a ha => each a (Multiset.mem_toList.mp ha))
  apply e.trans
  apply pow_le_pow_right₀ (by norm_num)
  simpa [xs] using p.card_roots'

set_option maxHeartbeats 900000 in
theorem sharper {R:ℝ} (big:R=256) {q y:ℂ} (qy:‖q*y‖≤1/1000000) (hy:‖y‖≤8) (low:1/8≤‖y‖)
    {J T:ℂ[X]} (mon:J.Monic) (mt:T.Monic) (j0:J.eval 0= -1) (rev:J.reverse= -J)
    (jl:∀a∈J.roots,2*(1/R)<‖a‖ ∧ ‖a‖<(2*(1/R))⁻¹)
    (tl:∀a∈T.roots,2*(1/R)<‖a‖) {n:ℕ} (_hn:1≤n)
    (dj:J.natDegree≤2*n+1) (dt:J.natDegree+T.natDegree≤3*n+1) :
    ‖J0 J y/J0 T (q*y)‖≤9*(141*‖y‖)^n := by
  have pos:0<R:=by linarith
  have ps:0<1/R:=one_div_pos.mpr pos
  have tb:‖T.eval 0/T.eval (q*y)‖≤(1001/1000)^T.natDegree := by
    apply eval_ratio T mt
    intro a ha
    have b:=tl a ha
    rw [big] at b
    have lo:=norm_sub_norm_le a (q*y)
    rw [norm_sub_rev] at lo
    rw [zero_sub,norm_div,norm_neg,div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨s,hs⟩:=Multiset.exists_cons_of_mem (one_root mon rev)
  have sz : J.roots.card=J.natDegree := by
    simpa using ((IsAlgClosed.splits J).natDegree_eq_card_roots).symm
  rw [hs,Multiset.card_cons] at sz
  have ny:y≠0:=by intro h;rw [h,norm_zero] at low;norm_num at low
  have e(z:ℂ):J.eval z=(z-1)*(s.map (z-·)).prod:=by
    rw [(IsAlgClosed.splits J).eval_eq_prod_roots_of_monic mon,hs,
      Multiset.map_cons,Multiset.prod_cons]
  have o:‖(s.map ((0:ℂ)-·)).prod‖=1:=by
    have a:=congrArg (fun z:ℂ=>‖z‖) ((e 0).symm.trans j0)
    simpa [norm_mul] using a
  have j:=product_bound big hy low ny s (fun a h=>jl a (by rw [hs];exact Multiset.mem_cons_of_mem h))
  rw [o,mul_one] at j
  have z:‖y-1‖≤9:=(norm_sub_le y 1).trans (by rw [norm_one];linarith)
  have z':‖y‖*‖y⁻¹-1‖≤9:=by
    rw [←norm_mul,mul_sub,mul_inv_cancel₀ ny,mul_one,norm_sub_rev]
    exact z
  have jb:‖J.eval y‖^2≤9^2*(140*‖y‖)^s.card:=by
    have w:=congrArg (fun z:ℂ=>‖z‖) (rev_eval J ny)
    simp only [rev,eval_neg,norm_neg,norm_mul,norm_pow] at w
    rw [sq]
    conv_lhs => rhs; rw [w]
    rw [e,e,←sz,pow_succ,norm_mul,norm_mul]
    have l:=mul_le_mul (mul_le_mul z z' (by positivity) (by norm_num)) j (by positivity) (by norm_num)
    linarith only [l]
  rw [div_eq_mul_inv,norm_mul,show (J0 T (q*y))⁻¹=T.eval 0/T.eval (q*y) by simp [J0],
    J0,j0,norm_div,norm_neg,norm_one,div_one]
  have yp:0<‖y‖:=by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul jb (pow_le_pow_left₀ (norm_nonneg _) tb 2) (sq_nonneg _) (by positivity)).trans
    (combine low (by omega) (by omega))
theorem ratioEleven {L D r:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) (hy:‖y‖≤8) (low:1/8≤‖y‖)
    {J T:ℂ[X]} (m:J.Monic) (mt:T.Monic) (at0:J.eval 0= -1) (rev:J.reverse= -J)
    (cj:J.roots=shell (N r q A P xs) (1/R) (1/R)⁻¹)
    (ct:T.roots=shell (N (r+1) q A P xs) (1/R) (1/R)⁻¹)
    (h:J.natDegree=order q r xs) (ht:T.natDegree=order q (r+1) xs) :
    ‖J0 J y/J0 T (q*y)‖≤9*(141*‖y‖)^(H r xs) := by
  have tiny:‖q‖≤1/2^32:=by
    rw [large] at thin;linarith
  subst R
  have rows:=FusionPhysicalAllRows.allInnerTen src nq (R:=256) rfl tiny last
  obtain ⟨J',_,m',h',cj',jl,_⟩:=FusionWronskianNormalized.normalized (rows r (by omega))
  obtain ⟨T',_,mt',ht',ct',tl,_⟩:=FusionWronskianNormalized.normalized (rows (r+1) inside)
  have a:=cj.trans cj'.symm
  have b:=ct.trans ct'.symm
  have qy:‖q*y‖≤1/1000000:=by
    rw [norm_mul]
    exact (mul_le_mul tiny hy (norm_nonneg _) (by positivity)).trans (by norm_num)
  exact sharper (R:=256) rfl qy hy low m mt at0 rev (by rw [a];exact jl)
    (fun z hz=>(tl z (b ▸ hz)).1) active (by rw [h];exact StepNineRatio.order_le q r xs)
    (by rw [h,ht];exact adjacent_order q r xs)
end XXZ.StepTenProduct
end
noncomputable section
open Polynomial
namespace XXZ.StepElevenProduct
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalInteriorDegrees
open FusionPhysicalRowInduction (Source Active)
open FusionWronskianRootShell (shell)

structure Estimate where
  k : ℝ
  positive : 0<k
  ratio : ∀ {L D r:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (_src:Source L q A P xs) (_nq:q≠0) (_large:R=256) (_thin:‖q‖*R^2≤1/65536)
    (_last:Active xs D) (_active:1≤H r xs) (_inside:r+1≤D) (_hy:‖y‖≤8) (_low:1/8≤‖y‖)
    {J T:ℂ[X]} (_m:J.Monic) (_mt:T.Monic) (_at0:J.eval 0= -1) (_rev:J.reverse= -J)
    (_cj:J.roots=shell (N r q A P xs) (1/R) (1/R)⁻¹)
    (_ct:T.roots=shell (N (r+1) q A P xs) (1/R) (1/R)⁻¹)
    (_h:J.natDegree=order q r xs) (_ht:T.natDegree=order q (r+1) xs),
    ‖J0 J y/J0 T (q*y)‖≤9*(k*‖y‖)^(H r xs)

def coarse : Estimate := ⟨141,by norm_num,@StepTenProduct.ratioEleven⟩
end XXZ.StepElevenProduct
end
noncomputable section
open Polynomial
namespace XXZ.StepElevenProductSharp
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalInteriorDegrees
open FusionPhysicalRowInduction (Source Active)
open FusionWronskianRootShell (shell)
open StepNineRatio (one_root)
open FusionWronskianNormalized (rev_eval)
open FusionWideEndpoint (bounded_prod)

/-- Reciprocal pairing costs at most (4+1/4)+(8+1/8) on these two annuli. -/
private theorem single {y a:ℂ} (hy:‖y‖≤8) (low:1/8≤‖y‖) (ny:y≠0)
    (lo:1/4≤‖a‖) (hi:‖a‖≤4) :
    ‖y-a‖ * (‖y‖ * ‖y⁻¹-a‖) ≤ ((25/2)*‖y‖)*‖a‖ := by
  have j:‖y‖ * ‖y⁻¹-a‖≤1+‖y‖*‖a‖:=by
    rw [←norm_mul,mul_sub,mul_inv_cancel₀ ny]
    simpa only [norm_one,norm_mul] using norm_sub_le (1:ℂ) (y*a)
  apply (mul_le_mul (norm_sub_le y a) j (by positivity) (by positivity)).trans
  have b:‖a‖^2+1≤(17/4)*‖a‖:=by
    nlinarith [mul_nonneg (show 0≤‖a‖-1/4 by linarith) (show 0≤4-‖a‖ by linarith)]
  have c:‖y‖^2+1≤(65/8)*‖y‖:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hy)]
  nlinarith only [mul_le_mul_of_nonneg_left b (norm_nonneg y),
    mul_le_mul_of_nonneg_left c (norm_nonneg a),mul_nonneg (norm_nonneg y) (norm_nonneg a)]

private theorem product_bound {y:ℂ} (hy:‖y‖≤8) (low:1/8≤‖y‖) (ny:y≠0)
    (s:Multiset ℂ) (hs:∀a∈s,1/4≤‖a‖ ∧ ‖a‖≤4) :
    ‖(s.map (y-·)).prod‖ * (‖y‖^s.card * ‖(s.map (y⁻¹-·)).prod‖) ≤
      ((25/2)*‖y‖)^s.card * ‖(s.map ((0:ℂ)-·)).prod‖ := by

  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨u,v⟩:=hs a (by simp)
    have ha:=single hy low ny u v
    have b:=ih (fun x hx=>hs x (Multiset.mem_cons_of_mem hx))
    have m:=mul_le_mul ha b (by positivity) (by positivity)
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,
      zero_sub,norm_neg,pow_succ] at m ⊢
    linarith only [m]

private theorem combine {k d n:ℕ} {x:ℝ} (hx:1/8≤x) (hk:k≤2*n) (hd:d≤3*n) :
    9^2*((25/2)*x)^k*((1001/1000)^d)^2 ≤ (9*(13*x)^n)^2 := by
  have xp:0≤x:=by linarith
  have a:=pow_le_pow_right₀ (show 1≤(25/2)*x by linarith) hk
  have b:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤1001/1000) hd
  rw [mul_pow (9:ℝ) ((13*x)^n), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul a (pow_le_pow_left₀ (by positivity) b 2) (by positivity) (by positivity)).trans
  rw [mul_comm 2 n,pow_mul ((25/2)*x) n 2,pow_mul (1001/1000:ℝ),←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) n) 2

private theorem eval_ratio (p : ℂ[X]) (mon : p.Monic) (u v : ℂ)
    (each : ∀ a∈p.roots, ‖(u-a)/(v-a)‖≤1001/1000) :
    ‖p.eval u/p.eval v‖≤(1001/1000)^p.natDegree := by
  let xs := p.roots.toList
  have list (z : ℂ) : p.eval z=(xs.map (fun a => z-a)).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic mon]
    rw [←Multiset.prod_coe,←Multiset.map_coe]
    simp [xs]
  have ratio (ys : List ℂ) : (ys.map (u-·)).prod/(ys.map (v-·)).prod=(ys.map (fun a => (u-a)/(v-a))).prod := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.map_cons,List.prod_cons,mul_div_mul_comm,ih]
  rw [list,list,ratio]
  have e := bounded_prod (xs:=xs) (F:=fun a => (u-a)/(v-a)) (by norm_num : (0:ℝ)≤1001/1000)
    (fun a ha => each a (Multiset.mem_toList.mp ha))
  apply e.trans
  apply pow_le_pow_right₀ (by norm_num)
  simpa [xs] using p.card_roots'

theorem sharper {R:ℝ} (big:R=256) {q y:ℂ} (qy:‖q*y‖≤1/1000000) (hy:‖y‖≤8) (low:1/8≤‖y‖)
    {J T:ℂ[X]} (mon:J.Monic) (mt:T.Monic) (j0:J.eval 0= -1) (rev:J.reverse= -J)
    (jl:∀a∈J.roots,1/4≤‖a‖ ∧ ‖a‖≤4)
    (tl:∀a∈T.roots,2*(1/R)<‖a‖) {n:ℕ} (_hn:1≤n)
    (dj:J.natDegree≤2*n+1) (dt:J.natDegree+T.natDegree≤3*n+1) :
    ‖J0 J y/J0 T (q*y)‖≤9*(13*‖y‖)^n := by

  have tb:‖T.eval 0/T.eval (q*y)‖≤(1001/1000)^T.natDegree := by
    apply eval_ratio T mt
    intro a ha
    have b:=tl a ha
    rw [big] at b
    have lo:=norm_sub_norm_le a (q*y)
    rw [norm_sub_rev] at lo
    rw [zero_sub,norm_div,norm_neg,div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨s,hs⟩:=Multiset.exists_cons_of_mem (one_root mon rev)
  have sz : J.roots.card=J.natDegree := by
    simpa using ((IsAlgClosed.splits J).natDegree_eq_card_roots).symm
  rw [hs,Multiset.card_cons] at sz
  have ny:y≠0:=by intro h;rw [h,norm_zero] at low;norm_num at low
  have e(z:ℂ):J.eval z=(z-1)*(s.map (z-·)).prod:=by
    rw [(IsAlgClosed.splits J).eval_eq_prod_roots_of_monic mon,hs,
      Multiset.map_cons,Multiset.prod_cons]
  have o:‖(s.map ((0:ℂ)-·)).prod‖=1:=by
    have a:=congrArg (fun z:ℂ=>‖z‖) ((e 0).symm.trans j0)
    simpa [norm_mul] using a
  have j:=product_bound hy low ny s (fun a h=>jl a (by rw [hs];exact Multiset.mem_cons_of_mem h))
  rw [o,mul_one] at j
  have z:‖y-1‖≤9:=(norm_sub_le y 1).trans (by rw [norm_one];linarith)
  have z':‖y‖*‖y⁻¹-1‖≤9:=by
    rw [←norm_mul,mul_sub,mul_inv_cancel₀ ny,mul_one,norm_sub_rev]
    exact z
  have jb:‖J.eval y‖^2≤9^2*((25/2)*‖y‖)^s.card:=by
    have w:=congrArg (fun z:ℂ=>‖z‖) (rev_eval J ny)
    simp only [rev,eval_neg,norm_neg,norm_mul,norm_pow] at w
    rw [sq]
    conv_lhs => rhs; rw [w]
    rw [e,e,←sz,pow_succ,norm_mul,norm_mul]
    have l:=mul_le_mul (mul_le_mul z z' (by positivity) (by norm_num)) j (by positivity) (by norm_num)
    linarith only [l]
  rw [div_eq_mul_inv,norm_mul,show (J0 T (q*y))⁻¹=T.eval 0/T.eval (q*y) by simp [J0],
    J0,j0,norm_div,norm_neg,norm_one,div_one]
  have yp:0<‖y‖:=by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul jb (pow_le_pow_left₀ (norm_nonneg _) tb 2) (sq_nonneg _) (by positivity)).trans
    (combine low (by omega) (by omega))

end XXZ.StepElevenProductSharp
end
noncomputable section
namespace XXZ.StepElevenWeight
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionInteriorPhysicalWeight (weight)

set_option maxHeartbeats 600000 in
/-- On both probe annuli the factor for d ≥ 4 approaches q^4 times
a bounded function. Keeping the denominator close to one saves the
loss from bounding it by two at the outermost probe. -/
theorem bound_at_probe {R:ℝ} {q Y ξ:ℂ} (large:1/8≤R) (qR:‖q‖*R≤1/128) (nq:q≠0)
    (lo:1/R≤‖Y‖) (hi:‖q‖*‖Y‖≤1/128) (q1:‖q‖≤1) (middle:‖(1-ξ*Y)⁻¹‖≤2) (shell:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) (d:ℕ) :
    ‖weight q Y ξ d‖≤(9*R*‖q‖)^(min 4 d) := by
  have pR : 0<R := by linarith
  have py : 0<‖Y‖ := (one_div_pos.mpr pR).trans_le lo
  have ny := norm_pos_iff.mp py
  have nx := norm_pos_iff.mp (by linarith [shell.1] : 0<‖ξ‖)
  have iy : ‖Y⁻¹‖≤R := by rw [norm_inv,inv_le_comm₀ py pR,←one_div];exact lo
  have xi : ‖ξ⁻¹‖≤2 := by rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr nx) (by norm_num)];norm_num;linarith [shell.1]
  have unit {a:ℂ} (ha:‖a‖≤1/64) : 1-a≠0 ∧ ‖(1-a)⁻¹‖≤64/63 := by
    have sub := norm_sub_norm_le (1:ℂ) a
    rw [norm_one] at sub
    have v : 0<‖1-a‖ := by linarith
    refine ⟨norm_pos_iff.mp v,?_⟩
    rw [norm_inv,inv_le_comm₀ v (by norm_num)]
    norm_num
    linarith
  have powers (m:ℕ) : ‖q^m‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg q) q1
  have prop (m:ℕ) (hm:1≤ m) : ‖q^m*ξ/Y‖≤1/64 := by
    rw [div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
    have u:‖q‖^m≤‖q‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg q) q1 hm
    have b:=mul_le_mul (mul_le_mul u shell.2 (norm_nonneg _) (norm_nonneg _)) iy (norm_nonneg _) (by positivity)
    linarith
  have shrink (m:ℕ) (hm:1≤ m) : ‖(1-Y/(q^m*ξ))⁻¹‖≤4*R*‖q‖^m := by
    let a:=q^m*ξ
    have na:a≠0 := mul_ne_zero (pow_ne_zero _ nq) nx
    have eq : (1-Y/a)⁻¹= -(a*Y⁻¹)*(1-a/Y)⁻¹ := by
      rw [show 1-Y/a= -(Y/a)*(1-a/Y) by field_simp [na,ny];ring,mul_inv_rev,inv_neg,inv_div]
      ring
    rw [show q^m*ξ=a by rfl,eq,norm_mul,norm_neg,norm_mul]
    have ua:= (unit (prop m hm)).2
    have b:‖a‖≤‖q‖^m*2 := by
      rw [show a=q^m*ξ by rfl,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left shell.2 (by positivity)
    have total:=mul_le_mul (mul_le_mul b iy (norm_nonneg _) (by positivity)) ua (norm_nonneg _) (by positivity)
    linarith [show 0≤R*‖q‖^m by positivity]
  have phase : ‖(1-q*ξ*Y)⁻¹‖≤64/63 := by
    apply (unit _).2
    rw [norm_mul,norm_mul]
    have h:=hi
    nlinarith [mul_le_mul_of_nonneg_left shell.2 (mul_nonneg (norm_nonneg q) (norm_nonneg Y))]
  have numeral (m:ℕ) (hm:1≤ m) : 9*R*‖q‖^m≤(9*R*‖q‖)^m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by linarith : 1≤9*R) hm) (by positivity)
  rcases d with _|d
  · simp [weight]
  rcases d with _|d
  · change ‖((1-q*ξ*Y)*(1-Y/(q*ξ)))⁻¹‖≤(9*R*‖q‖)^1
    rw [pow_one]
    rw [mul_inv_rev,norm_mul]
    have h:=mul_le_mul (shrink 1 (by decide)) phase (norm_nonneg _) (by positivity)
    simp only [pow_one] at h
    linarith [show 0≤R*‖q‖ by positivity]
  rcases d with _|d
  · change ‖((1-ξ*Y)*(1-Y/(q^2*ξ)))⁻¹‖≤(9*R*‖q‖)^2
    rw [mul_inv_rev,norm_mul]
    have h:=mul_le_mul (shrink 2 (by decide)) middle (norm_nonneg _) (by positivity)
    exact (by linarith [show 0≤R*‖q‖^2 by positivity] : _≤9*R*‖q‖^2) |>.trans (numeral 2 (by decide))
  rcases d with _|d
  · change ‖(1-q*Y/ξ)/(1-Y/(q^3*ξ))‖≤(9*R*‖q‖)^3
    have top:‖1-q*Y/ξ‖≤2 := by
      have qy:‖q‖*‖Y‖≤1/128 := hi
      have b:=mul_le_mul qy xi (norm_nonneg _) (by norm_num)
      have tri:=norm_sub_le (1:ℂ) (q*Y/ξ)
      rw [norm_one,div_eq_mul_inv,norm_mul,norm_mul] at tri
      rw [div_eq_mul_inv]
      linarith
    rw [div_eq_mul_inv,norm_mul]
    have h:=mul_le_mul top (shrink 3 (by decide)) (norm_nonneg _) (by norm_num)
    exact (by linarith [show 0≤R*‖q‖^3 by positivity] : _≤9*R*‖q‖^3) |>.trans (numeral 3 (by decide))
  · change ‖(1-Y/(q^d*ξ))/(1-Y/(q^(d+4)*ξ))‖≤(9*R*‖q‖)^(min 4 (d+4))
    rw [min_eq_left (by omega)]
    have nb:= (unit (prop (d+4) (by omega))).1
    have identity : (1-Y/(q^d*ξ))/(1-Y/(q^(d+4)*ξ)) =
        q^4*(1-q^d*ξ/Y)/(1-q^(d+4)*ξ/Y) := by
      have a := mul_ne_zero (pow_ne_zero d nq) nx
      have b := mul_ne_zero (pow_ne_zero (d+4) nq) nx
      have eq:1-Y/(q^(d+4)*ξ)= -(Y/(q^(d+4)*ξ))*(1-q^(d+4)*ξ/Y) := by
        field_simp [b,ny];ring
      have den:1-Y/(q^(d+4)*ξ)≠0 := eq ▸ mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ny b)) nb
      apply (div_eq_div_iff den nb).mpr
      field_simp [a,b,ny,pow_ne_zero d nq,pow_ne_zero 4 nq,nx,pow_add]
      ring
    have top:‖1-q^d*ξ/Y‖≤1+2*R := by
      have b:=mul_le_mul (mul_le_mul (powers d) shell.2 (norm_nonneg _) zero_le_one) iy (norm_nonneg _) (by norm_num)
      have tri:=norm_sub_le (1:ℂ) (q^d*ξ/Y)
      rw [norm_one,div_eq_mul_inv,norm_mul,norm_mul] at tri
      rw [div_eq_mul_inv]
      linarith
    rw [identity,div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
    have b:=mul_le_mul (mul_le_mul_of_nonneg_left top (by positivity : 0≤‖q‖^4))
      (unit (prop (d+4) (by omega))).2 (norm_nonneg _) (by positivity)
    have four : (1+2*R)*(64/63) ≤ (9*R)^4 := by
      have h : (9/8:ℝ)^3 ≤ (9*R)^3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have hh := mul_le_mul_of_nonneg_right h (show 0≤9*R by positivity)
      nlinarith
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right four (by positivity : 0≤‖q‖^4)]

theorem on_probes {q Y ξ:ℂ} (nq:q≠0) (small:‖q‖≤1/1024)
    (cy:(1/8≤‖Y‖ ∧ ‖Y‖≤1/4) ∨ (4≤‖Y‖ ∧ ‖Y‖≤8))
    (shell:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) (d:ℕ) :
    ‖weight q Y ξ d‖≤(9/‖Y‖*‖q‖)^(min 4 d) := by
  have lo:1/8≤‖Y‖ := by rcases cy with h|h <;> linarith
  have hi:‖Y‖≤8 := by rcases cy with h|h <;> linarith
  have py:0<‖Y‖ := by linarith
  have middle:‖(1-ξ*Y)⁻¹‖≤2 := by
    rcases cy with h|h
    · have t:=norm_sub_norm_le (1:ℂ) (ξ*Y)
      rw [norm_one,norm_mul] at t
      have b:=mul_le_mul shell.2 h.2 (norm_nonneg _) (by norm_num)
      rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    · have t:=norm_sub_norm_le (ξ*Y) (1:ℂ)
      rw [norm_one,norm_mul,norm_sub_rev] at t
      have b:=mul_le_mul shell.1 h.1 (by norm_num) (norm_nonneg _)
      rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
  rw [div_eq_mul_inv 9]
  apply bound_at_probe _ _ nq _ _ (by linarith) middle shell
  · rw [le_inv_comm₀ (by norm_num) py]
    norm_num
    exact hi
  · rw [← div_eq_mul_inv,div_le_iff₀ py]
    linarith
  · simp
  · nlinarith [mul_le_mul small hi (norm_nonneg Y) (by norm_num)]

theorem prod_w {q y:ℂ} (q0:q≠0) (bq:‖q‖≤1/1024) (cy:(1/8≤‖y‖ ∧ ‖y‖≤1/4) ∨ (4≤‖y‖ ∧ ‖y‖≤8))
    (r:ℕ) (xs:Layers) (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) :
    ‖(xs.map fun a=>weight q y a.2 (a.1-((r:ℤ)-1)).toNat).prod‖≤(9/‖y‖*‖q‖)^(H r xs) := by
  induction xs with
  | nil => simp [H]
  | cons a xs ih =>
    simp only [H,List.map_cons,List.sum_cons,List.prod_cons,norm_mul,pow_add] at ih ⊢
    have b:=on_probes q0 bq cy (shell a (by simp)) (a.1-((r:ℤ)-1)).toNat
    rw [show a.1-((r:ℤ)-1)=a.1-r+1 by omega] at b
    exact mul_le_mul (by simpa only [show a.1-((r:ℤ)-1)=a.1-r+1 by omega] using b) (ih (fun z hz=>shell _ (List.mem_cons_of_mem _ hz))) (norm_nonneg _) (by positivity)

end XXZ.StepElevenWeight
end
namespace XXZ.StepTenProduct
theorem coeff_boundEleven {l n:ℕ} (count:2*l≤n) (hn:2≤n) {x:ℝ} (hx:0≤x) :
    25^l*(18*x^n)≤22^n*x^n := by
  have a:(25:ℝ)^l≤5^n:=by
    rw [show (25:ℝ)=5^2 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) count
  have b:(18:ℝ)≤(22/5)^n:=(show (18:ℝ)≤(22/5)^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [←mul_pow,show (5:ℝ)*(22/5)=22 by norm_num] using mul_le_mul a b (by norm_num) (by positivity)
end XXZ.StepTenProduct

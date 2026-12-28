import XXZ.PhaseThreeRadiusNormalized
import XXZ.PhaseThreeRadiusIdentity
/-! From ../lean/XXZ/ (4.19), FusionPhysicalPriorRow, FusionPhysicalInteriorDegrees
    through from_rows, FusionPhysicalInteriorBound and the general input for
    FusionPhysicalRowInduction. The finite product bound is from FusionWideEndpoint. -/
noncomputable section
namespace XXZ.FusionWideEndpoint
theorem bounded_prod {K : ℝ} {xs : List ℂ} {F : ℂ→ℂ} (pos : 0≤K)
    (pt : ∀ a∈xs, ‖F a‖≤K) : ‖(xs.map F).prod‖≤K^xs.length := by
  induction xs with
  | nil => simp [norm_one]
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (pt a (by simp)) (ih fun a ha => pt a (by simp [ha])) (norm_nonneg _) pos
end XXZ.FusionWideEndpoint
end
noncomputable section
open Polynomial Metric Set
namespace XXZ.FusionPhysicalPriorRow
open FusionPhysicalShallowShift FusionPhysicalRowComparison FusionPhysicalAnnulus
open FusionWronskianNormalized (Row Band)
open WronskianFusionEndpoint (ClearedWronskian)

/-- Data from the actual preceding fusion row, on the same annulus and circles
that the next row uses. -/
structure Prior (L j:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) (s:ℝ) (J:ℂ[X]) (E:ℂ→ℂ) : Prop where
  monic : J.Monic
  degree : J.natDegree=order q j xs
  origin : J.eval 0= -1
  location : ∀z∈J.roots,2*s<‖z‖ ∧ ‖z‖<(2*s)⁻¹
  factor : ∀Y:ℂ, ‖Y‖=s ∨ ‖Y‖=2*s → Z L j q A xs Y=J0 J Y*E Y
  outer : ∀Y:ℂ, ‖Y‖=s ∨ ‖Y‖=2*s → ‖E Y‖≤2
  inner : ∀z:ℂ, ‖z‖≤2*s → ‖Xi L q z j xs J-1‖≤5/16 ∧ ‖(Xi L q z j xs J)⁻¹‖≤2

theorem inner_closure {s : ℝ} (ps:0<s) (sm:s<1/4) {y:ℂ} (hy:‖y‖=s ∨ ‖y‖=2*s) :
    y∈closure (FusionAnnularUnits.annulus s) := by
  have ly:s≤‖y‖ := by rcases hy with h|h <;> linarith
  have uy:‖y‖<s⁻¹ := by
    have big:1<s⁻¹ := (one_lt_inv₀ ps).mpr (by linarith)
    rcases hy with h|h <;> linarith
  rw [FusionAnnularUnits.annulus,inter_comm]
  apply isOpen_ball.closure_inter
  simp only [mem_inter_iff,closure_compl,interior_closedBall (0:ℂ) ps.ne',
    mem_compl_iff,mem_ball,dist_zero_right,not_lt]
  exact ⟨ly,uy⟩

theorem from_row {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (mon:A.Monic) (deg:A.natDegree=L) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹)
    (nq:q≠0) (uq:‖q‖≤1) (wr:ClearedWronskian L q A P) (marks:Marks q xs A)
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (gap:2*‖q‖<s) (sm:s<1/4)
    (row:Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs)) :
    ∃J:ℂ[X],∃E:ℂ→ℂ, Prior L j q A xs s J E := by
  obtain ⟨J,K,m,h,_,loc,fac,_,at0,_,bound,close⟩ := FusionWronskianNormalized.normalized row
  let E (y:ℂ) := -K.eval y/(D L j q xs).eval y
  have ps:=row.positive
  refine ⟨J,E,m,h,at0,loc,?_,?_,?_⟩
  · intro y hy
    have low:s≤‖y‖ ∧ ‖y‖<1/2 := by rcases hy with e|e <;> constructor <;> linarith
    have hi:‖y‖≤ s⁻¹ := low.2.le.trans (by linarith [(one_lt_inv₀ ps).mpr (by linarith : s<1)])
    rw [←on_wide_circles mon deg recip nq uq wr marks shell gap y low.1 hi (Or.inl low.2),fac,eval_mul]
    simp [J0,E,at0];ring
  · intro y hy
    have b := bound y (inner_closure ps sm hy)
    change ‖E y-1‖≤4*ε at b
    have t:=norm_sub_norm_le (E y) (1:ℂ)
    rw [norm_one] at t
    linarith [row.error.2]
  · intro z hz
    have b:=close z (by simpa [mem_closedBall] using hz)
    rw [←FusionPhysicalInnerComparison.xi_eq L j q _ xs J at0] at b
    have sm':‖Xi L q z j xs J-1‖≤5/16 := by linarith [row.error.2]
    have lo:=norm_sub_norm_le (1:ℂ) (Xi L q z j xs J)
    rw [norm_one,norm_sub_rev] at lo
    refine ⟨sm',?_⟩
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith

end XXZ.FusionPhysicalPriorRow
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalInteriorDegrees
open FusionPhysicalShallowShift (Layers J0)
open FusionPhysicalAnnulus
open FusionWronskianNormalized (Row)
open FusionWideEndpoint (bounded_prod)

def H (r : ℕ) (xs : Layers) := (xs.map (fun a => min 4 (a.1-(r:ℤ)+1).toNat)).sum

private def contribution (r : ℕ) (f : ℤ) :=
  (if (r:ℤ)-1<f then 2 else 0) + (if (r:ℤ)+1≤f then 2 else 0)

private theorem one (q : ℂ) (r : ℕ) (a : ℤ × ℂ) (xs : Layers) :
    order q r (a::xs)=order q r xs+contribution r a.1 := by
  unfold order tails selected edge contribution
  simp only [List.length_append,List.length_map,List.filter_cons]
  rcases lt_trichotomy a.1 ((r:ℤ)+1) with h|h|h
  all_goals by_cases lower : (r:ℤ)-1<a.1
  all_goals simp (disch:=omega) [lower,h,ite_eq_left,ite_eq_right]
  all_goals omega

/-- A single mark contributes respectively 0,2,6,8,8,... to the sum
of the adjacent physical orders, as f-r+1 increases from zero. -/
theorem adjacent_order (q : ℂ) (r : ℕ) (xs : Layers) :
    order q r xs+order q (r+1) xs≤3*H r xs+1 := by
  induction xs with
  | nil =>
    by_cases e : Even r <;> simp [order,tails,selected,H,e,Nat.even_add_one]
  | cons a xs ih =>
    have single : contribution r a.1+contribution (r+1) a.1≤3*min 4 (a.1-(r:ℤ)+1).toNat := by
      unfold contribution
      push_cast
      split_ifs <;> omega
    rw [one,one]
    change _≤3*(min 4 (a.1-(r:ℤ)+1).toNat+H r xs)+1
    omega

private theorem eval_ratio (p : ℂ[X]) (mon : p.Monic) (u v : ℂ)
    (each : ∀ a∈p.roots, ‖(u-a)/(v-a)‖≤2) :
    ‖p.eval u/p.eval v‖≤2^p.natDegree := by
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
  have e := bounded_prod (xs:=xs) (F:=fun a => (u-a)/(v-a)) (by norm_num : (0:ℝ)≤2)
    (fun a ha => each a (Multiset.mem_toList.mp ha))
  apply e.trans
  apply pow_le_pow_right₀ (by norm_num)
  simpa [xs] using p.card_roots'

/-- The previous row is evaluated on the inner circle and the next
normalized root factor is evaluated at the smaller argument q*y. -/
theorem normalized_ratio {r : ℕ} {q y : ℂ} {xs : Layers} {s : ℝ}
    (hq : ‖q‖≤1/2) (hy : ‖y‖≤2*s)
    {J K : ℂ[X]} (mj : J.Monic) (mk : K.Monic)
    (dj : J.natDegree≤order q r xs) (dk : K.natDegree≤order q (r+1) xs)
    (locj : ∀ a∈J.roots, 2*s<‖a‖) (lock : ∀ a∈K.roots, 2*s<‖a‖) :
    ‖J0 J y/J0 K (q*y)‖ ≤ 2^(3*H r xs+1) := by
  have num : ‖J.eval y/J.eval 0‖ ≤2^J.natDegree := by
    apply eval_ratio J mj
    intro a ha
    have aa := hy.trans_lt (locj _ ha)
    have pos := (norm_nonneg y).trans_lt aa
    rw [zero_sub,norm_div,norm_neg,div_le_iff₀ pos]
    linarith [norm_sub_le y a]
  have den : ‖K.eval 0/K.eval (q*y)‖ ≤2^K.natDegree := by
    apply eval_ratio K mk
    intro a ha
    have aa := hy.trans_lt (lock _ ha)
    have pos := (norm_nonneg y).trans_lt aa
    have small := mul_le_mul_of_nonneg_right hq (norm_nonneg y)
    have lower := norm_sub_norm_le a (q*y)
    rw [norm_sub_rev a,norm_mul] at lower
    rw [zero_sub,norm_div,norm_neg,div_le_iff₀ (by linarith)]
    linarith
  rw [J0,J0,div_eq_mul_inv,inv_div,norm_mul]
  calc
    _ ≤ (2:ℝ)^J.natDegree*2^K.natDegree := mul_le_mul num den (norm_nonneg _) (by positivity)
    _ = 2^(J.natDegree+K.natDegree) := (pow_add ..).symm
    _ ≤ 2^(3*H r xs+1) := pow_le_pow_right₀ (by norm_num) ((Nat.add_le_add dj dk).trans (adjacent_order q r xs))

/-- Obtain the two genuine complete factors directly from the two physical
rows. No prior naming of the roots in either factor is used. -/
theorem from_rows {L r : ℕ} {q : ℂ} {A P : ℂ[X]} {xs : Layers} {s ε δ : ℝ}
    (j : Row (N r q A P xs) (D L r q xs) (FusionPhysicalRowComparison.mainNum L r q xs)
      (FusionPhysicalRowComparison.mainDen r q xs) s ε (order q r xs))
    (k : Row (N (r+1) q A P xs) (D L (r+1) q xs) (FusionPhysicalRowComparison.mainNum L (r+1) q xs)
      (FusionPhysicalRowComparison.mainDen (r+1) q xs) s δ (order q (r+1) xs)) (hq : ‖q‖≤1/2) :
    ∃ J K : ℂ[X], J.Monic ∧ K.Monic ∧
      J.roots=FusionWronskianRootShell.shell (N r q A P xs) s s⁻¹ ∧
      K.roots=FusionWronskianRootShell.shell (N (r+1) q A P xs) s s⁻¹ ∧
      ∀ y : ℂ, ‖y‖≤2*s → ‖J0 J y/J0 K (q*y)‖ ≤ 2^(3*H r xs+1) := by
  obtain ⟨J,_,mj,dj,rootsj,locj,_⟩ := FusionWronskianNormalized.normalized j
  obtain ⟨K,_,mk,dk,rootsk,lock,_⟩ := FusionWronskianNormalized.normalized k
  exact ⟨J,K,mj,mk,rootsj,rootsk,fun _ hy => normalized_ratio hq hy mj mk dj.le dk.le
    (fun a ha => (locj _ ha).1) (fun a ha => (lock _ ha).1)⟩
end XXZ.FusionPhysicalInteriorDegrees
end
noncomputable section
open Polynomial Metric
namespace XXZ.FusionPhysicalInteriorBound
open FusionPhysicalAnnulus FusionPhysicalRowComparison FusionPhysicalShallowShift
open FusionWidePhysical (W V)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionWronskianNormalized (Row)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalPriorRow (inner_closure)

abbrev PhysicalRow (L j:ℕ) (q : ℂ) (A P:ℂ[X]) (xs:Layers) (s ε:ℝ) :=
  Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs)

private theorem bare (r:ℕ) {z:ℂ} (small:‖z‖≤1/4) :
    ‖(U r).eval z‖≤2 ∧ ‖((U r).eval z)⁻¹‖≤2 := by
  by_cases e:Even r
  · have low:=norm_sub_norm_le (1:ℂ) (-z)
    simp only [norm_one,norm_neg,sub_neg_eq_add,add_comm (1:ℂ)] at low
    have hi:=norm_add_le z (1:ℂ)
    rw [norm_one] at hi
    simp only [U,ite_eq_left e,eval_add,eval_X,eval_one,norm_inv]
    exact ⟨by linarith,(inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
  · simp [U,e]

/-- Two earlier physical rows control the complete interior contribution of
the next row. The root shell and circle radius are the same for both rows. -/
theorem actual {L r:ℕ} {q:ℂ} {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L) (a0:A.eval 0=1)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (nq:q≠0)
    (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A)
    (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) {R ε η:ℝ} (large:8≤R) (near:‖q‖*R≤1/4)
    (old:PhysicalRow L r q A P xs (1/R) ε) (prev:PhysicalRow L (r+1) q A P xs (1/R) η)
    (active:1≤H r xs) {y:ℂ} (hy:‖y‖=1/R ∨ ‖y‖=2*(1/R)) :
    ‖W L q A r y/V L q A ((r:ℤ)+2) y‖≤(2048*R*‖q‖)^(H r xs) := by
  let s:ℝ:=1/R
  have pR:0<R := by linarith
  have ps:0<s := one_div_pos.mpr pR
  have sy:s≤1/8 := one_div_le_one_div_of_le (by norm_num) large
  have gap:2*‖q‖<s := by dsimp [s];rw [lt_div_iff₀ pR];linarith
  have uq:‖q‖≤1/2 := by linarith
  have b:s≤‖y‖ ∧ ‖y‖≤2*s := by
    change ‖y‖=s ∨ ‖y‖=2*s at hy
    rcases hy with h|h <;> constructor <;> linarith
  have sm:s<1/4 := by linarith
  have yi:‖y‖≤1/4 := by linarith [b.2]
  have yo:‖y‖≤ s⁻¹ := by linarith [(one_lt_inv₀ ps).mpr (by linarith : s<1)]
  have qy:‖q*y‖≤2*s := by rw [norm_mul];nlinarith [mul_le_mul_of_nonneg_right uq (norm_nonneg y),b.2]
  obtain ⟨J,K,m,h,_,loc,fac,_,at0,_,E,_⟩:= FusionWronskianNormalized.normalized old
  obtain ⟨Jn,Kn,mn,hn,_,locn,facn,_,atn,_,_,Xn⟩:= FusionWronskianNormalized.normalized prev
  have nJ:Jn.eval (q*y)≠0 := fun z=> (not_lt_of_ge qy) (locn _ ((mem_roots mn.ne_zero).mpr z)).1
  have id:=FusionPhysicalInteriorIdentity.actual_ratio mon deg a0 recip nq (by linarith) wr marks shell gap y
    b.1 yo (by linarith) fac at0 atn nJ
  rw [id]
  have ej:= E y (inner_closure ps sm hy)
  let eu:ℂ:= -K.eval y/(D L r q xs).eval y
  have eb:‖eu‖≤2 := by
    change ‖eu-1‖≤4*ε at ej
    have lo:=norm_sub_norm_le eu (1:ℂ)
    rw [norm_one] at lo
    linarith [old.error.2]
  let xu:=Xi L q (q*y) (r+1:ℕ) xs Jn
  have xb:‖xu⁻¹‖≤2 := by
    have xx:=Xn (q*y) (by simpa [mem_closedBall,s] using qy)
    rw [←FusionPhysicalInnerComparison.xi_eq L (r+1) q _ xs Jn atn] at xx
    change ‖xu-1‖≤5*η at xx
    have lo:=norm_sub_norm_le (1:ℂ) xu
    rw [norm_one,norm_sub_rev] at lo
    have lower : 1/2≤‖xu‖ := by linarith [prev.error.2]
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have jr:=FusionPhysicalInteriorDegrees.normalized_ratio uq b.2 m mn h.le hn.le
    (fun a ha=>(loc a ha).1) (fun a ha=>(locn a ha).1)
  have ub:‖(U (r+1)).eval (q*y)/(U r).eval y‖≤4 := by
    rw [div_eq_mul_inv,norm_mul]
    have v:‖q*y‖≤1/4 := by linarith
    exact (mul_le_mul (bare (r+1) v).1 (bare r yi).2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have w:=FusionInteriorPhysicalWeight.product_bound large near nq b.1 yi r xs shell
  simp_rw [show ∀a:ℤ,a-((r:ℤ)-1)=a-r+1 from fun _=>by omega]
  change ‖J0 J y*eu/(J0 Jn (q*y)*xu)*_ * _‖ ≤ _
  rw [mul_div_mul_comm,div_eq_mul_inv eu xu,norm_mul,norm_mul,norm_mul,norm_mul]
  have e:=mul_le_mul eb xb (norm_nonneg _) (by norm_num)
  have c:=mul_le_mul jr e (by positivity) (by positivity)
  have m':=mul_le_mul c ub (norm_nonneg _) (by positivity)
  have fin:=mul_le_mul m' w (norm_nonneg _) (by positivity)
  apply fin.trans
  change (2:ℝ)^(3*H r xs+1)*(2*2)*4*(8*R*‖q‖)^(H r xs)≤_
  rw [pow_succ,pow_mul]
  have k:(32:ℝ)≤32^(H r xs) := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤32) active
  calc
    _ = 32*((2:ℝ)^3)^(H r xs)*(8*R*‖q‖)^(H r xs) := by ring
    _ ≤ 32^(H r xs)*((2:ℝ)^3)^(H r xs)*(8*R*‖q‖)^(H r xs) := by gcongr
    _ = _ := by rw [←mul_pow,←mul_pow];congr 1;ring

end XXZ.FusionPhysicalInteriorBound
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalRowInduction
open FusionPhysicalShallowShift (Layers Marks)
open FusionPhysicalAnnulus
open FusionWidePhysical (W V)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalInteriorDegrees (H)
open WronskianFusionEndpoint (ClearedWronskian)

/-- The same source and the same list, counted with multiplicities, are used
at every depth. -/
structure Source (L:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) : Prop where
  positive:0<L
  monic:A.Monic
  degree:A.natDegree=L
  origin:A.eval 0=1
  reciprocal:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹
  wronskian:ClearedWronskian L q A P
  marks:Marks q xs A
  shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2

def Active (xs:Layers) (j:ℕ) : Prop := ∃a∈xs,(j:ℤ)-1≤a.1

theorem active_H {xs:Layers} {r:ℕ} (active:Active xs (r+2)) : 1≤H r xs := by
  obtain ⟨a,ha,h⟩:=active
  have positive:1≤ min 4 (a.1-(r:ℤ)+1).toNat := by push_cast at h;omega
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [H,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with eq|mem
    · subst x;omega
    · have t:=ih mem
      unfold H at t
      omega

/-- An estimate only on the smaller endpoint contribution of the actual row. -/
def Endpoint (L:ℕ) (q:ℂ) (A:ℂ[X]) (R:ℝ) (j:ℕ) : Prop :=
  ∀y:ℂ, ‖y‖=1/R ∨ ‖y‖=2*(1/R) →
    ‖V L q A (-(j:ℤ)) y / V L q A (j:ℤ) y‖≤1/32

theorem regular {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (uq:‖q‖≤1) {s:ℝ} (gap:2*‖q‖<s) {y:ℂ} (ly:s≤‖y‖) (uy:‖y‖≤ s⁻¹) (yi:‖y‖<1/2) :
    V L q A (j:ℤ) y≠0 := by
  have ok:=ordinary_on_annulus nq uq gap src.monic src.marks src.shell j y ly uy (Or.inl yi)
  have a:=ok.2 j (by simp)
  have b:=ok.2 (j+1) (by simp)
  have bare:=ok.1 j (by simp)
  rw [show idx j j=(j:ℤ) by unfold idx;ring] at a bare
  rw [show idx j (j+1)-1=(j:ℤ)+1 by unfold idx;push_cast;ring] at b
  have non:q^(j:ℤ)*y-1≠0 := by
    intro e
    have n:=congrArg norm (sub_eq_zero.mp e)
    rw [norm_mul,zpow_natCast,norm_pow,norm_one] at n
    have u:=mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) uq (n:=j)) (norm_nonneg y)
    linarith
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ non)) (mul_ne_zero (mul_ne_zero bare a) b)
end XXZ.FusionPhysicalRowInduction

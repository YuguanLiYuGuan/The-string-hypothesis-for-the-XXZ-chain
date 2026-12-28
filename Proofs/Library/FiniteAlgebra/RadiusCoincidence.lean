import XXZ.PhaseThreeRadiusDisk
/-! From ../lean/XXZ/ (4.19). The zeroth row is given by
    FusionPhysicalBaseRow and StepElevenQuarterZero. The Wronskian restriction
    at coincident roots is FusionPhysicalHoleCoincidence, followed by
    StepElevenRow.allEleven and FusionPhysicalAdjacentSquare. -/
noncomputable section
open Polynomial Filter Set
namespace XXZ.FusionPhysicalBaseRow
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison FusionWidePhysical
open WronskianFusionEndpoint (ClearedWronskian)
open FusionPhysicalInnerComparison (filtered)
open FusionPhysicalAnnulus (ev_ordinary)
private theorem scales_match (q : ℂ) (xs : Layers) (mir : (xs.map flip).Perm xs) (y : ℂ) :
    (linear (high q 0 xs)).eval y=(linear ((low q 0 xs).map Inv.inv)).eval y := by
  have p : (low q 0 (xs.map flip)).Perm (low q 0 xs) :=
    ((mir.filter _).map _).append ((mir.filter _).map _)
  rw [lin_eval,lin_eval,← ((p.map Inv.inv).map (fun a:ℂ => 1-a*y)).prod_eq]
  simp only [high,low,FusionPhysicalRowComparison.shifted,tails,selected,List.map_append,List.prod_append,List.map_map,
    Function.comp_def,filtered,←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  have f (e : ℤ) : (rootAt q (-e) (flip r))⁻¹=rootAt q e r := by
    simp only [rootAt,flip,mul_inv_rev,inv_inv,←zpow_neg,show -(-r.1- -e)=r.1-e by omega]
    ring
  have f1 := f 1
  have f2 := f (-1)
  norm_num [edge] at f1 f2 ⊢
  simp only [flip] at *
  rcases le_or_gt r.1 (-1) with h | h
  · simp (disch:=omega) [ite_eq_left,ite_eq_right]
  rcases lt_trichotomy r.1 1 with a | a | a
  all_goals simp (disch:=omega) [ite_eq_left,ite_eq_right,f1,f2]
  all_goals ring

theorem ordinary {L : ℕ} {A : ℂ[X]} (mon : A.Monic) (a0 : A.eval 0=1)
    {q : ℂ} (nq:q≠0) {xs : Layers} (marks : Marks q xs A) (mir:(xs.map flip).Perm xs)
    (y:ℂ) (ok:Ordinary q A 0 y) : Z L 0 q A xs y=(1-y)^(2*L+1) := by
  have nz := marked_nonzero mon a0 marks
  have hp := shifted_pair mon a0 nq xs marks nz 0 y
  have hm := hnorm nq nz 0 y
  have ma := scales_match q xs mir y
  rw [ma] at hm
  rw [mul_assoc ((-2:ℂ)⁻¹),←hp] at hm
  have a := ok.2 0 (by simp)
  have b := ok.2 1 (by simp)
  have o := ok.1 0 (by simp)
  norm_num [idx,edge] at a b o hm
  rw [Z,show edge 0=1 by decide,hm]
  simp only [U,Even.zero,ite_eq_left,eval_add,eval_X,eval_one,W,zero_add,Finset.sum_range_one,
    Nat.cast_zero,mul_zero,sub_zero,V,zpow_zero,one_mul,zero_sub,zero_add,zpow_neg_one,zpow_one]
  rw [show y-1= -(1-y) by ring,Odd.neg_pow (by exact ⟨L,by omega⟩ : Odd (2*L+1))]
  have cancel (u v w : ℂ) (nu:u≠0) (nv:v≠0) :
      -(1/2*(u*v))*(y+1)*(2* -w/((y+1)*u*v))=w := by
    rw [←mul_div_assoc,div_eq_iff (mul_ne_zero (mul_ne_zero o nu) nv)]
    ring
  exact cancel _ _ _ a b

/-- The expression using raw quotients agrees outside a finite set, even without
a Wronskian companion. -/
theorem eventually_base {L : ℕ} {A : ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ}
    (nq:q≠0) (small:‖q‖<1/4) {xs:Layers}
    (marks:Marks q xs A) (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    ∀ᶠ y:ℂ in cofinite,Z L 0 q A xs y=(1-y)^(2*L+1) :=
  (ev_ordinary nq A mon.ne_zero 0).mono
    (ordinary mon a0 nq marks (reciprocal_marks nq small marks (reciprocal_roots mon deg a0 recip) shell))

theorem polynomial_identity {L : ℕ} {A P : ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ}
    (nq:q≠0) (small:‖q‖<1/4) (wr:ClearedWronskian L q A P) {xs:Layers}
    (marks:Marks q xs A) (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    N 0 q A P xs=(1-X)^(2*L+1)*D L 0 q xs := by
  have mir:=reciprocal_marks nq small marks (reciprocal_roots mon deg a0 recip) shell
  apply Polynomial.eq_of_infinite_eval_eq
  rw [←compl_compl {x : ℂ | _}]
  apply Set.Finite.infinite_compl
  apply mem_cofinite.mp
  filter_upwards [ev_ordinary nq A mon.ne_zero 0,eventually_cofinite_ne (0:ℂ)] with y ok ny
  simp only [eval_mul,eval_pow,eval_sub,eval_one,eval_X]
  rw [←numerator_on_ordinary mon deg recip nq wr marks y ny ok,ordinary mon a0 nq marks mir y ok]

theorem on_band {L : ℕ} {A P : ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L)
    (a0:A.eval 0=1) (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ}
    (nq:q≠0) (small:‖q‖<1/4) (wr:ClearedWronskian L q A P) {xs:Layers}
    (marks:Marks q xs A) (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2)
    {s : ℝ} (gap:2*‖q‖<s) (y:ℂ) (lo:s≤‖y‖) (hi:‖y‖≤ s⁻¹) :
    (N 0 q A P xs).eval y/(D L 0 q xs).eval y=(1-y)^(2*L+1) := by
  rw [polynomial_identity mon deg a0 recip nq small wr marks shell,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
  exact mul_div_cancel_right₀ _ (denominator_nonzero nq (by linarith) gap shell y lo hi)
end XXZ.FusionPhysicalBaseRow
end
noncomputable section
open Polynomial
namespace XXZ.StepElevenQuarterZero
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (N)
open FusionPhysicalRowInduction (Source)
open FusionWronskianRootShell (shell)

/-- The Wronskian fixes every zero in the zeroth annulus at 1. -/
theorem zero {L:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (sz:‖q‖≤1/2^32)
    (cj:J.roots=shell (N 0 q A P xs) (1/256) (1/256)⁻¹) :
    ∀z∈J.roots, 1/4 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 := by
  intro z hz
  rw [cj] at hz
  obtain ⟨root,band⟩ := Multiset.mem_filter.mp hz
  have nr : (N 0 q A P xs).eval z = 0 := isRoot_of_mem_roots root
  change 1/256 < ‖z‖ ∧ ‖z‖ < (1/256:ℝ)⁻¹ at band
  have eq := FusionPhysicalBaseRow.on_band src.monic src.degree src.origin
    src.reciprocal nq (by linarith) src.wronskian src.marks src.shell
    (s:=1/256) (by linarith) z band.1.le band.2.le
  rw [nr,zero_div] at eq
  have h : 1-z=0 := by
    by_contra h
    exact pow_ne_zero _ h eq.symm
  rw [← sub_eq_zero.mp h]
  norm_num

end XXZ.StepElevenQuarterZero
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalHoleCoincidence
open FusionPhysicalAnnulus hiding pair
open FusionPhysicalShallowShift FusionPhysicalRowInduction
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalAdjacentTelescope (marked B)
open FusionPhysicalAdjacentTelescope (plus eval_marked)
open FusionPhysicalAnnulus (off_layer)
open WronskianFusionEndpoint (ClearedWronskian)

/-- Adjacent zeros of the physical Baxter polynomial are confined to the
single point where the right hand side of the Wronskian vanishes. -/
theorem adjacent_zero {L:ℕ} {q x:ℂ} {A P:ℂ[X]} (w:ClearedWronskian L q A P)
    (l:A.eval (q⁻¹*x)=0) (r:A.eval (q*x)=0) : x=1 := by
  have h:=w x
  rw [l,r] at h
  exact sub_eq_zero.mp (by simpa using h)

/-- No common zero of the physical Baxter polynomial and its companion. -/
theorem companion_nonzero {L:ℕ} {q z:ℂ} {A P:ℂ[X]} (nq:q≠0) (small:‖q‖<1)
    (w:ClearedWronskian L q A P) (az:A.eval z=0) : P.eval z≠0 := by
  intro pz
  have left:=w (q*z)
  have right:=w (q⁻¹*z)
  rw [inv_mul_cancel_left₀ nq,az,pz] at left
  rw [mul_inv_cancel_left₀ nq,az,pz] at right
  have force (v:ℂ) (h:2*(v-1)^(2*L+1)=0) : v=1 := by
    by_contra bad
    exact mul_ne_zero (by norm_num : (2:ℂ)≠0) (pow_ne_zero _ (sub_ne_zero.mpr bad)) h
  have a:=force (q*z) (by simpa using left)
  have b:=force (q⁻¹*z) (by simpa using right)
  have zz:z=q := by rw [←mul_inv_cancel_left₀ nq z,b,mul_one]
  rw [zz] at a
  have normeq:=congrArg norm a
  rw [norm_mul,norm_one] at normeq
  nlinarith [mul_lt_mul_of_pos_left small (norm_pos_iff.mpr nq)]

theorem marked_iff {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) (e:ℤ) {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    A.eval (q^e*y)=0 ↔ (marked (selected q e xs)).eval y=0 := by
  have yi:1/4≤‖y⁻¹‖ := by rw [norm_inv,le_inv_comm₀ (by norm_num) (by linarith)];norm_num;exact hi
  have rem:(marked (remaining q e xs)).eval y≠0 := by
    rw [eval_marked]
    apply List.prod_ne_zero
    intro mem
    obtain ⟨a,ha,eq⟩:=List.mem_map.mp mem
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
    obtain ⟨h,nt⟩:=List.mem_filter.mp ht
    have diff:t.1≠e := by simpa using nt
    exact off_layer nq (by linarith [norm_nonneg q]) gap (sub_ne_zero.mpr diff)
      (src.shell t h).1 (src.shell t h).2 lo yi (sub_eq_zero.mp eq).symm
  rw [plus nq src.monic src.degree src.marks e y]
  simp [rem,pow_ne_zero _ (zpow_ne_zero e nq)]

/-- The two adjacent marked Baxter factors P_(j-1) and P_(j+1) are
disjoint on the entire fixed annulus. -/
theorem adjacent_disjoint {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) (jpos:1≤j) {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4)
    (bzero:(B q j xs).eval y=0) : (marked (selected q ((j:ℤ)-1) xs)).eval y≠0 := by
  intro pzero
  have left: A.eval (q^((j:ℤ)-1)*y)=0 := (marked_iff src nq gap _ lo hi).mpr pzero
  have right: A.eval (q^(edge j)*y)=0 := (marked_iff src nq gap _ lo hi).mpr bzero
  let x:=q^(j:ℤ)*y
  have lx:q⁻¹*x=q^((j:ℤ)-1)*y := by rw [zpow_sub₀ nq,zpow_one];dsimp [x];ring
  have rx:q*x=q^(edge j)*y := by rw [edge,zpow_add₀ nq,zpow_one];dsimp [x];ring
  have force:=adjacent_zero src.wronskian (lx ▸ left) (rx ▸ right)
  have size:=congrArg norm force
  simp only [x,norm_mul,zpow_natCast,norm_pow,norm_one] at size
  have le:‖q‖^j≤‖q‖ := by
    simpa using pow_le_pow_of_le_one (norm_nonneg q) (by linarith [norm_nonneg q]:‖q‖≤1) jpos
  nlinarith [mul_le_mul le hi (norm_nonneg y) (norm_nonneg q)]

theorem prefactor {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    normConstant q j xs*(pairs (tails q j xs)).eval y*(bareProd j q).eval y≠0 := by
  have uq:‖q‖≤1 := by linarith [norm_nonneg q]
  let m:=FusionPhysicalFirstUniform.markAt q ((j:ℤ)-1) xs
  let n:=FusionPhysicalFirstUniform.markAt q (edge j) xs
  have deep (a:ℂ) (ha:a∈tails q j xs) : ‖a‖≤2*‖q‖ := by
    rcases List.mem_append.mp ha with h|h
    · exact FusionPhysicalFirstUniform.deep_bound nq uq src.shell _ a h
    · exact FusionPhysicalFirstUniform.deep_bound nq uq src.shell _ a h
  have nz (e:ℤ) (a:ℂ) (h:a∈(FusionPhysicalFirstUniform.markAt q e xs).roots) := FusionPhysicalFirstUniform.roots_nonzero nq
    (marked_nonzero src.monic src.origin src.marks) e a h
  have d0:∀a∈tails q j xs,a≠0 := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact nz ((j:ℤ)-1) a (by change a∈m.deep++m.middle++m.shallow;simp [show a∈m.deep from h])
    · exact nz (edge j) a (by change a∈n.deep++n.middle++n.shallow;simp [show a∈n.deep from h])
  have m0:∀a∈selected q (edge j) xs,a≠0 := by
    intro a ha
    exact nz (edge j) a (by change a∈n.deep++n.middle++n.shallow;simp [show a∈n.middle from ha])
  have pr (as:List ℂ) (h:∀a∈as,a≠0) : (as.map Neg.neg).prod≠0 := by
    apply List.prod_ne_zero
    rintro mem
    obtain ⟨a,ha,eq⟩:=List.mem_map.mp mem
    exact h _ ha (neg_eq_zero.mp eq)
  have cn:normConstant q j xs≠0 := inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pr _ d0)) (pr _ m0))
  have T:(pairs (tails q j xs)).eval y≠0 := by
    rw [pairs,eval_list_prod]
    apply List.prod_ne_zero
    rintro mem
    obtain ⟨f,hf,hz⟩:=List.mem_map.mp mem
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hf
    have small:‖a‖<1/4 := (deep a ha).trans_lt gap
    have lo':y≠a := by intro e;rw [e] at lo;linarith
    have hi':1-a*y≠0 := by
      intro eq
      have h:=congrArg norm (sub_eq_zero.mp eq)
      rw [norm_one,norm_mul] at h
      nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg a)]
    exact mul_ne_zero (sub_ne_zero.mpr lo') hi' (by simpa [FusionPhysicalAnnulus.pair] using hz)
  have bd:=denominator_nonzero (L:=L) (j:=j) nq uq gap src.shell y lo (by norm_num;exact hi)
  simp only [D,eval_mul] at bd
  exact mul_ne_zero (mul_ne_zero cn T) (right_ne_zero_of_mul bd)

/-- At a marked root of B the cleared physical numerator vanishes precisely
when the reciprocal point is also a root of that same marked polynomial. -/
theorem numerator_iff {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4)
    (by0:(B q j xs).eval y=0) :
    (N j q A P xs).eval y=0 ↔ (B q j xs).eval y⁻¹=0 := by
  have nz:y≠0 := norm_pos_iff.mp (by linarith)
  have yi:1/4≤‖y⁻¹‖ := by rw [norm_inv,le_inv_comm₀ (by norm_num) (by linarith)];norm_num;exact hi
  have yi':‖y⁻¹‖≤4 := by rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)];norm_num;exact lo
  have b0: A.eval (q^(edge j)*y)=0 := (marked_iff src nq gap _ lo hi).mpr by0
  have comp:=companion_nonzero nq (by linarith [norm_nonneg q]) src.wronskian b0
  have p:=prefactor (j:=j) src nq gap lo hi
  have ref:=src.reciprocal (q^(-(edge j))*y) (mul_ne_zero (zpow_ne_zero _ nq) nz)
  rw [show (q^(-(edge j))*y)⁻¹=q^(edge j)*y⁻¹ by simp [zpow_neg,mul_comm]] at ref
  have i0:A.eval (q^(-(edge j))*y)=0 ↔ (B q j xs).eval y⁻¹=0 := by
    rw [ref,mul_eq_zero,or_iff_right (pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ nq) nz))]
    exact marked_iff src nq gap (edge j) yi yi'
  have eq:(N j q A P xs).eval y= -(normConstant q j xs*(pairs (tails q j xs)).eval y*(bareProd j q).eval y)*
      (U j).eval y*P.eval (q^(edge j)*y)*A.eval (q^(-(edge j))*y) := by
    simp only [N,shiftP,eval_mul,eval_C,eval_comp,eval_X,eval_sub,eval_add,b0]
    ring
  rw [eq]
  by_cases b:(U j).eval y=0
  · have neg:y=(-1:ℂ) := by
      by_cases ev:Even j
      · simp [U,ev] at b
        linear_combination b
      · simp [U,ev] at b
    subst y
    simp [b,by0]
  · simp only [mul_eq_zero,neg_eq_zero,p,b,comp,false_or,i0]

private theorem middle_bare (j:ℕ) (q:ℂ) : (bareSum (2*j) q).eval (-1)=
    -4*(bareProd (2*j) q).eval (-1) := by
  classical
  have mem:j∈Finset.range (2*j+1) := Finset.mem_range.mpr (by omega)
  have cent:idx (2*j) j=0 := by unfold idx;push_cast;ring
  have ev:Even (2*j) := ⟨j,by omega⟩
  simp only [bareSum,eval_finsetSum,eval_mul]
  rw [Finset.sum_eq_single j]
  · rw [bareProd,←Finset.mul_prod_erase _ _ mem,eval_mul]
    simp [bareN,bareD,cent]
    ring
  · intro b _ bne
    have diff:idx (2*j) b≠0 := by unfold idx;push_cast;omega
    simp [bareN,diff,U,ev]
  · exact fun h=>(h mem).elim

/-- At the even endpoint the bare central pole contributes the factor -4.
All other summands have a factor Y+1. -/
theorem even_endpoint_iff {L k:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) :
    (N (2*k) q A P xs).eval (-1)=0 ↔ (B q (2*k) xs).eval (-1)=0 := by
  let j:=2*k
  have ev:Even j:=⟨k,by dsimp [j];omega⟩
  have p:=prefactor (j:=j) (y:=(-1:ℂ)) src nq gap (by norm_num) (by norm_num)
  have pos:q^(-(edge j))*(-1)≠0 := mul_ne_zero (zpow_ne_zero _ nq) (by norm_num)
  have mir:=src.reciprocal _ pos
  rw [show (q^(-(edge j))*(-1))⁻¹=q^(edge j)*(-1) by simp [zpow_neg]] at mir
  have eq:(N j q A P xs).eval (-1)= (-4)*(normConstant q j xs*(pairs (tails q j xs)).eval (-1)*(bareProd j q).eval (-1))*
      A.eval (q^(-(edge j))*(-1))*A.eval (q^(edge j)*(-1)) := by
    simp only [N,shiftP,eval_mul,eval_C,eval_comp,eval_X,eval_sub,eval_add,
      show (U j).eval (-1)=0 by simp [U,ev]]
    rw [show (bareSum j q).eval (-1)= -4*(bareProd j q).eval (-1) from middle_bare k q]
    ring
  change (N j q A P xs).eval (-1)=0 ↔ _
  rw [eq,mir]
  have m:=marked_iff src nq gap (edge j) (y:=(-1:ℂ)) (by norm_num) (by norm_num)
  rw [←show A.eval (q^(edge j)*(-1))=0 ↔ (B q j xs).eval (-1)=0 from m]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with raw|root
    · exact ((mul_eq_zero.mp ((mul_eq_zero.mp raw).resolve_left (mul_ne_zero (by norm_num) p))).resolve_left (pow_ne_zero _ pos))
    · exact root
  · intro h
    rw [h,mul_zero]

/-- Every common polynomial divisor of the two shifted endpoints survives
before extracting the annular zeros. This includes arbitrary root powers. -/
theorem common_divisor {j:ℕ} (q:ℂ) (A P H:ℂ[X]) (xs:Layers)
    (left:H∣shiftP q (-(edge j)) A) (right:H∣shiftP q (edge j) A) : H∣N j q A P xs := by
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right right _) (dvd_mul_of_dvd_right left _)) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left left _) _)) _

/-- The central bare term makes a shared even endpoint zero at least one
order more degenerate than the common lower bound on its two endpoints. -/
theorem even_common_power {j m:ℕ} (ev:Even j) (pos:1≤ m)
    (q:ℂ) (A P:ℂ[X]) (xs:Layers)
    (left:(X+1)^m ∣ shiftP q (-(edge j)) A) (right:(X+1)^m ∣ shiftP q (edge j) A) :
    (X+1)^(m+1)∣N j q A P xs := by
  let t:ℂ[X]:=X+1
  let a:=shiftP q (-(edge j)) A
  let b:=shiftP q (edge j) A
  let f:=shiftP q (-(edge j)) P
  let g:=shiftP q (edge j) P
  have lone:t∣a := by simpa only [pow_one] using (pow_dvd_pow t pos).trans left
  have x:t^m∣f*b-g*a := dvd_sub (dvd_mul_of_dvd_right right _) (dvd_mul_of_dvd_right left _)
  have first:t^(m+1)∣ (t*bareProd j q)*(f*b-g*a) := by
    rw [pow_succ,show t^m*t=t*t^m by ring,show t*bareProd j q*(f*b-g*a)=t*(f*b-g*a)*bareProd j q by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl t) x) _
  have second:t^(m+1)∣a*b*bareSum j q := by
    rw [pow_succ,show t^m*t=t*t^m by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul lone right) _
  unfold N
  rw [U,ite_eq_left ev]
  exact dvd_mul_of_dvd_right (dvd_add first second) _

structure PhysicalHoles (j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) (s:ℝ) (J:ℂ[X]) : Prop where
  monic : J.Monic
  degree : J.natDegree=order q j xs
  complete : J.roots=FusionWronskianRootShell.shell (N j q A P xs) s s⁻¹
  positive_endpoint : J.eval 1=0
  odd_endpoint : Odd j → J.eval (-1)=0
  even_endpoint : Even j → (J.eval (-1)=0 ↔ (B q j xs).eval (-1)=0)
  common : ∀y:ℂ, 1/4≤‖y‖ → ‖y‖≤4 → (B q j xs).eval y=0 →
    (J.eval y=0 ↔ (B q j xs).eval y⁻¹=0)
  multiple : ∀ (y:ℂ) (m:ℕ), 1/4≤‖y‖ → ‖y‖≤4 →
    (X-C y)^m ∣ shiftP q (-(edge j)) A → (X-C y)^m ∣ shiftP q (edge j) A →
    m≤J.rootMultiplicity y
  multiple_endpoint : Even j → ∀m:ℕ, 1≤ m → (X+1)^m ∣ shiftP q (-(edge j)) A →
    (X+1)^m ∣ shiftP q (edge j) A → m+1≤J.rootMultiplicity (-1)

open FusionWronskianNormalized (rev_eval)
set_option maxHeartbeats 1000000 in
theorem of_row {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/4)
    (row:PhysicalRow L j q A P xs s ε) : ∃J:ℂ[X],PhysicalHoles j q A P xs s J := by
  obtain ⟨J,K,mon,deg,complete,_,fac,rev,_,regular,_,_⟩:=FusionWronskianNormalized.normalized row
  have heq {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) : FusionWronskianNormalized.Band s y := by
    refine ⟨row.small.trans lo,hi.trans ?_⟩
    rw [le_inv_comm₀ (by norm_num) row.positive]
    norm_num
    exact row.small
  have evaleq {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
      (N j q A P xs).eval y=0 ↔ J.eval y=0 := by
    rw [fac,eval_mul,mul_eq_zero,or_iff_left (regular _ (heq lo hi)).1]
  have one:=congrArg (Polynomial.eval (1:ℂ)) rev
  simp only [rev_eval _ one_ne_zero,one_pow,inv_one,one_mul,eval_neg] at one
  have transfer {y:ℂ} {m:ℕ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) (div:(X-C y)^m∣N j q A P xs) :
      m≤J.rootMultiplicity y := by
    have nk:=(regular y (heq lo hi)).1
    have k0:K≠0 := by rintro rfl;exact nk (by simp)
    have n0:N j q A P xs≠0 := by rw [fac];exact mul_ne_zero mon.ne_zero k0
    have rm:K.rootMultiplicity y=0 := rootMultiplicity_eq_zero (show ¬IsRoot K y from nk)
    have est: m≤(N j q A P xs).rootMultiplicity y := (le_rootMultiplicity_iff n0).mpr div
    simpa only [fac,rootMultiplicity_mul (mul_ne_zero mon.ne_zero k0),rm,add_zero] using est
  refine ⟨J,mon,deg,complete,by linear_combination (1/2:ℂ)*one,?_,?_,?_,?_,?_⟩
  · intro odd
    have no:¬Even j := by rintro ⟨k,h⟩;obtain ⟨l,h'⟩:=odd;omega
    have er:Even (order q j xs) := by
      refine ⟨(tails q j xs).length+(selected q (edge j) xs).length,?_⟩
      simp only [order,ite_eq_right no];omega
    have neg:=congrArg (Polynomial.eval (-1:ℂ)) rev
    simp only [rev_eval _ (by norm_num : (-1:ℂ)≠0),deg,er.neg_one_pow,inv_neg,inv_one,one_mul,
      eval_neg] at neg
    linear_combination (1/2:ℂ)*neg
  · rintro ⟨k,hk⟩
    have id:j=2*k := by omega
    have ep:=even_endpoint_iff (k:=k) src nq gap
    rw [←id] at ep
    exact (evaleq (y:=(-1:ℂ)) (by norm_num) (by norm_num)).symm.trans ep
  · intro y lo hi root
    exact (evaleq lo hi).symm.trans (numerator_iff (j:=j) src nq gap lo hi root)
  · intro y m lo hi left right
    exact transfer lo hi (common_divisor q A P _ xs left right)
  · intro ev m pos left right
    apply transfer (by norm_num) (by norm_num)
    simpa using even_common_power ev pos q A P xs left right
/-- No additional source or localization premise is needed after the radial
marking at all depths and the uniform parameter bound have been verified. -/
theorem allEleven {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) :
    ∀j≤D,∃J:ℂ[X],PhysicalHoles j q A P xs (1/R) J := by
  have big:4≤R^2 := by nlinarith [sq_nonneg (R-2)]
  have th:=mul_le_mul_of_nonneg_left big (norm_nonneg q)
  have gap:2*‖q‖<1/4 := by linarith
  exact fun j hj=>of_row src nq gap (XXZ.FusionPhysicalAllRows.allEleven src nq large thin last j hj)
end XXZ.FusionPhysicalHoleCoincidence
end
noncomputable section
open Polynomial Set Metric
namespace XXZ.FusionPhysicalAdjacentSquare
open FusionPhysicalAnnulus
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAdjacentTelescope (marked B)
open FusionPhysicalRowInduction (Source)
open FusionWidePhysical (V W)
open FusionAnnularRemainder (annulus)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionPhysicalAdjacentTelescope (plus origin pairs_split rev_linear)
open FusionPhysicalHoleCoincidence (prefactor)
open FusionWronskianNormalized (rev_eval quotient_regular)

private def node (q:ℂ) (j:ℤ) : ℂ[X] := C (q^j)*X
private def vacuum (L:ℕ) (x:ℂ[X]) := 2*(x-1)^(2*L+1)

private def brace (x v a b f g:ℂ[X]) :=
  (x+1)*(v+1)*(f*b-g*a)+
    ((x+1)*2*(v-1)+(v+1)*2*(x-1))*a*b

def numerator (L j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) : ℂ[X] :=
  (C ((q^(edge j))^L)*marked (remaining q (edge j) xs))^2*
  brace (node q j) (node q ((j:ℤ)+2)) (shiftP q ((j:ℤ)-1) A)
    (shiftP q ((j:ℤ)+3) A) (shiftP q ((j:ℤ)-1) P) (shiftP q ((j:ℤ)+3) P)

def denominator (L j:ℕ) (q:ℂ) : ℂ[X] :=
  vacuum L (node q j)*vacuum L (node q ((j:ℤ)+2))

private theorem scalar (x v a b c f k g n m:ℂ) (hn:n≠0) (hm:m≠0)
    (row:n=(x+1)*(f*b-k*a)+2*(x-1)*a*b)
    (next:m=(v+1)*(k*c-g*b)+2*(v-1)*b*c) :
    (n/((x+1)*a*b))⁻¹+(m/((v+1)*b*c))⁻¹ =
    b^2*(((x+1)*(v+1)*(f*c-g*a)+((x+1)*2*(v-1)+(v+1)*2*(x-1))*a*c)/(n*m)) := by
  simp only [inv_div]
  field_simp [hn,hm]
  linear_combination (v+1)*b*c*row+(x+1)*a*b*next

private theorem probe {q:ℂ} (nq:q≠0) (j:ℤ) (y:ℂ) :
    q⁻¹*(q^j*y)=q^(j-1)*y ∧ q*(q^j*y)=q^(j+1)*y := by
  rw [zpow_sub₀ nq,zpow_add₀ nq,zpow_one]
  constructor <;> ring

/-- The sum of two inverse physical endpoints is divisible by the square
of the complete middle layer. Both Wronskian identities are used before
division. The formula holds at the zeros of any shifted Baxter polynomial. -/
theorem square {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs) (nq:q≠0)
    (left:q^(j:ℤ)*y≠1) (right:q^((j:ℤ)+2)*y≠1) :
    (V L q A j y)⁻¹+(V L q A ((j:ℤ)+2) y)⁻¹ =
      ((B q j xs).eval y)^2*((numerator L j q A P xs).eval y/(denominator L j q).eval y) := by
  have a:=src.wronskian (q^(j:ℤ)*y)
  have b:=src.wronskian (q^((j:ℤ)+2)*y)
  rw [(probe nq j y).1,(probe nq j y).2] at a
  rw [(probe nq ((j:ℤ)+2) y).1,(probe nq ((j:ℤ)+2) y).2,
    show (j:ℤ)+2-1=j+1 by ring,show (j:ℤ)+2+1=j+3 by ring] at b
  have n:=mul_ne_zero (by norm_num:(2:ℂ)≠0) (pow_ne_zero (2*L+1) (sub_ne_zero.mpr left))
  have m:=mul_ne_zero (by norm_num:(2:ℂ)≠0) (pow_ne_zero (2*L+1) (sub_ne_zero.mpr right))
  have core:=scalar _ _ _ _ _ _ _ _ _ _ n m a b
  have fac:=plus nq src.monic src.degree src.marks (edge j) y
  unfold V
  rw [show (j:ℤ)+2-1=j+1 by ring,show (j:ℤ)+2+1=j+3 by ring,core]
  simp only [numerator,denominator,brace,vacuum,node,shiftP,eval_mul,eval_C,eval_X,
    eval_pow,eval_add,eval_sub,eval_ofNat,eval_one,eval_comp]
  rw [show (j:ℤ)+1=edge j from rfl,fac]
  dsimp only [B]
  ring

theorem safe {j:ℕ} {q y:ℂ} (nq:q≠0) (gap:2*‖q‖<1/4) (pos:1≤j) (hi:‖y‖≤4) :
    q^(j:ℤ)*y≠1 ∧ q^((j:ℤ)+2)*y≠1 := by
  have one (d:ℤ) (hd:1≤d) : q^d*y≠1:=by
    intro e
    have eq:=congrArg norm e
    rw [norm_mul,norm_zpow,norm_one] at eq
    have b:=zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) (by linarith [norm_nonneg q]:‖q‖≤1) hd
    rw [zpow_one] at b
    nlinarith [mul_le_mul b hi (norm_nonneg y) (norm_nonneg q)]
  exact ⟨one _ (by omega),one _ (by omega)⟩

def scale (j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  C ((B q j xs).coeff 0*normConstant q j xs)*pairs (tails q j xs)

def multiplier (L j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) (y:ℂ) : ℂ :=
  (numerator L j q A P xs).eval y/((denominator L j q*scale j q xs).eval y)

theorem denominator_nonzero {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/4) (pos:1≤j)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) : (denominator L j q*scale j q xs).eval y≠0 := by
  obtain ⟨l,r⟩:=safe nq gap pos hi
  have b:=origin src.monic src.origin nq src.marks j
  have c:=left_ne_zero_of_mul (prefactor (j:=j) src nq gap lo hi)
  simp only [eval_mul,denominator,vacuum,node,scale,eval_pow,eval_sub,eval_one,eval_ofNat,eval_X,eval_C]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr l)))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr r)))) ?_
  rw [mul_assoc]
  exact mul_ne_zero b c

theorem regular {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/4) (pos:1≤j) :
    DiffContOnCl ℂ (multiplier L j q A P xs) annulus := by
  apply quotient_regular
  have sub:closure annulus⊆{z:ℂ | 1/4≤‖z‖ ∧ ‖z‖≤4} := by
    apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro z hz
    simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le] at hz
    exact ⟨hz.2.le,hz.1.le⟩
  intro z hz
  exact denominator_nonzero src nq gap pos (sub hz).1 (sub hz).2

/-- This is the regular quotient left when the scalar angular equation is
expressed as the physical fused zero polynomial times a holomorphic function. -/
theorem scaled {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/4) (pos:1≤j)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) (nb:(B q j xs).eval y≠0) :
    (U j).eval y*(FusionReciprocalRemainder.reciprocal (B q j xs)).eval y/(B q j xs).eval y*
      W L q A j y*((V L q A j y)⁻¹+(V L q A ((j:ℤ)+2) y)⁻¹) =
      Z L j q A xs y*multiplier L j q A P xs y := by
  let b:=B q j xs
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have b0:=origin src.monic src.origin nq src.marks j
  have ns:=denominator_nonzero src nq gap pos lo hi
  rw [eval_mul] at ns
  obtain ⟨nv,nh⟩:=mul_ne_zero_iff.mp ns
  have u:(pairs (selected q (edge j) xs)).eval y =
      b.eval y*((b.coeff 0)*(FusionReciprocalRemainder.reciprocal b).eval y) := by
    rw [pairs_split,eval_mul,FusionReciprocalRemainder.reciprocal,eval_mul,eval_C]
    dsimp only [b,B] at b0 ⊢
    rw [rev_linear _ ny]
    rw [mul_inv_cancel_left₀ b0]
  have z:Z L j q A xs y=(scale j q xs).eval y*b.eval y*
    (FusionReciprocalRemainder.reciprocal b).eval y*(U j).eval y*W L q A j y := by
    simp only [Z,scale,eval_mul,eval_C,u]
    dsimp only [b];ring
  have safe':=safe nq gap pos hi
  rw [z,square src nq safe'.1 safe'.2,multiplier,eval_mul]
  change _*_/b.eval y*_*((b.eval y)^2*(_/_))=_*b.eval y*_*_*_*(_/(_*_))
  change b.eval y≠0 at nb
  field_simp [nb,nh,nv]
  ring

end XXZ.FusionPhysicalAdjacentSquare

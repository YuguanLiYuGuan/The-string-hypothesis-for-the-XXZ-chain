import XXZ.PhaseThreeRadiusTerminal
/-! Testing the extra circle, from ../lean/XXZ/FusionPhysicalHoleQuarter
    and StepElevenTransfer lines 122–187. The disk count identity uses
    Multiset.filter_add_not directly, at a radius free of roots. -/
noncomputable section
open Polynomial Metric
namespace XXZ.FusionPhysicalHoleQuarter
open FusionPhysicalAnnulus FusionPhysicalRowComparison FusionPhysicalRowInduction
open FusionPhysicalShallowShift FusionWronskianRootShell
open FusionWidePhysical (V W)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionWronskianNormalized (Row Band)
open FusionWronskianNormalized (circles b_inv)
open FusionPhysicalRowComparison (inner_units shifted_pair hnorm)

/-- The only additional estimate on the physical fusion sum. -/
def QuarterComparison (L j : ℕ) (q : ℂ) (A : ℂ[X]) : Prop :=
  ∀ y : ℂ, ‖y‖=1/4 → ‖W L q A j y/V L q A (j:ℤ) y-1‖<1

private theorem shell_count {P : ℂ[X]} {a b : ℝ} (ab : a<b)
    (off : ∀ z, ‖z‖=a → P.eval z≠0) :
    (shell P a b).card+spectrumDiskCount P 0 a=spectrumDiskCount P 0 b := by
  classical
  unfold shell spectrumDiskCount
  rw [← Multiset.card_add]
  apply congrArg Multiset.card
  refine Eq.trans ?_ (Multiset.filter_add_not (fun z : ℂ => a < ‖z‖) _)
  rw [Multiset.filter_filter, Multiset.filter_filter]
  congr 1
  · apply Multiset.filter_congr
    intro z _
    simp [mem_ball]
  · apply Multiset.filter_congr
    intro z hz
    have hne : ‖z‖ ≠ a := fun e => off z e (isRoot_of_mem_roots hz)
    simp only [mem_ball, dist_zero_right, not_lt]
    exact ⟨fun h => ⟨h.le,h.trans ab⟩,fun h => lt_of_le_of_ne h.1 hne⟩

/-- A further circle with zero winding removes both reciprocal parts of
the original root shell, retaining multiplicities. -/
theorem refine_shell {N D P Q : ℂ[X]} {s ε r : ℝ} {h : ℕ}
    (row : Row N D P Q s ε h) (sr : s≤r) (rr : r<1)
    (test : Comparison N D r 0) :
    ∀ z ∈ shell N s s⁻¹, r<‖z‖ ∧ ‖z‖<r⁻¹ := by
  have ps:=row.positive
  have pr:=ps.trans_le sr
  have big:1<s⁻¹ := (one_lt_inv₀ ps).mpr (sr.trans_lt rr)
  obtain ⟨noSmall,cs⟩:=signed_count ps ((circles row).inner s (Or.inl rfl))
  obtain ⟨noTest,cr⟩:=signed_count pr test
  have lower {z:ℂ} (root:z∈N.roots) (lo:s<‖z‖) : r<‖z‖ := by
    have ne: ‖z‖≠r := fun e=>noTest z e (isRoot_of_mem_roots root)
    by_contra bad
    have lt:‖z‖<r:=lt_of_le_of_ne (le_of_not_gt bad) ne
    have sr':s<r:=lo.trans lt
    have dz:shell D s r=0 := Multiset.filter_eq_nil.mpr (by
      rintro a ha ⟨l,u⟩
      exact row.poles _ ⟨l.le,(u.trans (rr.trans big)).le⟩ (isRoot_of_mem_roots ha))
    have ds:=shell_count sr' ((circles row).inner s (Or.inl rfl)).1
    have ns:=shell_count sr' noSmall
    rw [dz,Multiset.card_zero,zero_add] at ds
    have empty:(shell N s r).card=0 := by omega
    have mem:z∈shell N s r:=Multiset.mem_filter.mpr ⟨root,lo,lt⟩
    rw [Multiset.card_eq_zero.mp empty] at mem
    simp at mem
  intro z hz
  obtain ⟨root,lo,hi⟩:=Multiset.mem_filter.mp hz
  have invband:=b_inv ps (show Band s z from ⟨lo.le,hi.le⟩)
  have nz:=norm_pos_iff.mp (ps.trans lo)
  have w:=row.inversion z ⟨lo.le,hi.le⟩
  rw [show N.eval z=0 from isRoot_of_mem_roots root,zero_div,eq_comm,mul_eq_zero] at w
  have ev:N.eval z⁻¹=0 := (div_eq_zero_iff.mp (w.resolve_left (neg_ne_zero.mpr (pow_ne_zero _ nz)))).resolve_right (row.poles _ invband)
  have nN:N≠0 := ne_zero_of_mem_roots root
  have il:s<‖z⁻¹‖ := by rw [norm_inv,lt_inv_comm₀ ps (ps.trans lo)];exact hi
  have ilo:=lower ((mem_roots nN).mpr ev) il
  rw [norm_inv,lt_inv_comm₀ pr (ps.trans lo)] at ilo
  exact ⟨lower root lo,ilo⟩

/-- On this circle the polynomials from the row give precisely W/V.
All cancellations use the original marked roots. -/
private theorem ratio {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {s:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (uq:‖q‖≤1) (gap:2*‖q‖<s)
    (b:Band s y) (hy:‖y‖<1/2) :
    ((N j q A P xs).eval y/(D L j q xs).eval y)/
      ((mainNum L j q xs).eval y/(mainDen j q xs).eval y)=W L q A j y/V L q A (j:ℤ) y := by
  obtain ⟨_,mon,deg,a0,recip,wr,marks,shell⟩:=src
  have nz:=marked_nonzero mon a0 marks
  have hys:=And.intro b.1 hy
  rw [on_wide_circles mon deg recip nq uq wr marks shell gap y b.1 b.2 (Or.inl hys.2)]
  let g:ℂ:=normConstant q j xs*(pairs (tails q j xs)).eval y*(pairs (selected q (edge j) xs)).eval y*(U j).eval y
  have eq : g*V L q A (j:ℤ) y=(mainNum L j q xs).eval y/(mainDen j q xs).eval y := by
    have ok := ordinary_on_annulus nq uq gap mon marks shell j y b.1 b.2 (Or.inl hys.2)
    have a := ok.2 j (by simp)
    have b' := ok.2 (j+1) (by simp)
    rw [show idx j j-1=(j:ℤ)-1 by unfold idx;ring] at a
    rw [show idx j (j+1)-1=edge j by unfold idx edge;push_cast;ring] at b'
    have ab := mul_ne_zero a b'
    have part := shifted_pair mon a0 nq xs marks nz j y
    have okH := left_ne_zero_of_mul (part ▸ ab)
    have okL := right_ne_zero_of_mul (part ▸ ab)
    have oneq : (1+(q^j)*y)≠0 := by
      have bare:=ok.1 j (by simp)
      rw [show idx j j=(j:ℤ) by unfold idx;ring,zpow_natCast,add_comm] at bare
      exact bare
    dsimp [g]
    rw [hnorm nq nz]
    simp only [V,mainNum,mainDen,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,zpow_natCast]
    rw [show q^((j:ℤ)+1)=q^(edge j) by rfl,
      mul_assoc (q^j*y+1),part,show q^j*y-1= -(1-q^j*y) by ring,
      Odd.neg_pow (by exact ⟨L,by omega⟩ : Odd (2*L+1)),add_comm (q^j*y) 1]
    field_simp [okH,okL,oneq]
  have unit:=inner_units nq uq shell L j hys.2
  have gn := left_ne_zero_of_mul (eq ▸ div_ne_zero unit.1 unit.2)
  change g*W L q A j y/(_/_)=_
  rw [←eq,mul_div_mul_left _ _ gn]

theorem location {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<s)
    (row:PhysicalRow L j q A P xs s ε) (probe:QuarterComparison L j q A)
    (complete:J.roots=shell (N j q A P xs) s s⁻¹) :
    ∀a∈J.roots, 1/4<‖a‖ ∧ ‖a‖<4 := by
  have sm:=row.small
  have uq:‖q‖≤1:=by linarith
  have large:1<s⁻¹:=(one_lt_inv₀ row.positive).mpr (by linarith)
  have band (y:ℂ) (h:‖y‖=1/4) : Band s y:=⟨by linarith,by linarith⟩
  have test : Comparison (N j q A P xs) (D L j q xs) (1/4) 0 := by
    refine ⟨fun y hy=>row.poles y (band y hy),_,disk_unit (by norm_num) (le_refl (1/4:ℝ))
      (fun y hy=>inner_units nq uq src.shell L j (by linarith)),?_⟩
    intro y hy
    rw [ratio src nq uq gap (band y hy) (by linarith)]
    exact probe y hy
  intro a ha
  have hh:=refine_shell row sm (by norm_num) test a (complete ▸ ha)
  norm_num at hh
  exact hh

theorem of_holes {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<s)
    (row:PhysicalRow L j q A P xs s ε) (probe:QuarterComparison L j q A)
    (holes:PhysicalHoles j q A P xs s J) :
    ∀a∈J.roots, 1/4<‖a‖ ∧ ‖a‖<4 := location src nq gap row probe holes.complete

open FusionPhysicalPriorRow (Prior)
open FusionPhysicalPriorRow (inner_closure)

/-- A specified monic *complete* factor can be used for the preceding-row
bounds. This does not claim uniqueness of a factor merely satisfying Prior. -/
theorem prior_of_complete {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<s) (sm:s<1/4)
    (row:PhysicalRow L j q A P xs s ε) (monic:J.Monic)
    (complete:J.roots=shell (N j q A P xs) s s⁻¹) : ∃E:ℂ→ℂ, Prior L j q A xs s J E := by
  have uq:‖q‖≤1:=by linarith
  obtain ⟨_,mon,deg,_,recip,wr,marks,shell⟩:=src
  obtain ⟨J',K,m,h,roots,loc,fac,_,at0,_,bound,close⟩ := FusionWronskianNormalized.normalized row
  have eq : J=J' := by
    have one:=(IsAlgClosed.splits J).eq_prod_roots
    have two:=(IsAlgClosed.splits J').eq_prod_roots
    rw [monic.leadingCoeff,map_one,one_mul,complete] at one
    rw [m.leadingCoeff,map_one,one_mul,roots] at two
    exact one.trans two.symm
  subst J'
  let E (y:ℂ) := -K.eval y/(D L j q xs).eval y
  have ps:=row.positive
  refine ⟨E,m,h,at0,loc,?_,?_,?_⟩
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

open FusionPhysicalRowInduction (regular)

theorem zero_probe {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/4) : QuarterComparison L 0 q A := by
  intro y hy
  have non:=regular (j:=0) src nq (by linarith) gap hy.ge (by norm_num;linarith) (by linarith)
  change V L q A 0 y≠0 at non
  simp [W,div_self non]
end XXZ.FusionPhysicalHoleQuarter
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalTerminalHole
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (order N)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalPriorRow (Prior)
open FusionWronskianRootShell (shell)
/-- The physical source and a highest mark give the exact terminal factor.
The complete root list and the preceding-row estimates use that same factor. -/
theorem from_sourceEleven {L j:ℕ} {xs:Layers} {R:ℝ} {q:ℂ} {A P:ℂ[X]}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (top:∀a∈xs,a.1≤(j:ℤ)-1) (attained:∃a∈xs,a.1=(j:ℤ)-1) :
    Even j ∧ PhysicalHoles j q A P xs (1/R) (X-1) ∧
    shell (N j q A P xs) (1/R) (1/R)⁻¹={1} ∧ ∃E:ℂ→ℂ,Prior L j q A xs (1/R) (X-1) E := by
  obtain ⟨a,ha,atj⟩:=attained
  have act:Active xs j:=⟨a,ha,atj.ge⟩
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin act j (le_refl j)
  have hy:=XXZ.FusionPhysicalHoleCoincidence.allEleven src nq large thin act j (le_refl j)
  obtain ⟨J,holes⟩:=hy
  obtain ⟨even,eq,roots⟩:=terminal top holes
  subst J
  have rp:0<R:=by linarith
  have gap:2*‖q‖<1/R:=by
    rw [lt_div_iff₀ rp]
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (show 0≤R-2 by linarith),thin]
  have sm:1/R<1/4:=by rw [div_lt_iff₀ rp];linarith
  exact ⟨even,holes,holes.complete.symm.trans roots,
    FusionPhysicalHoleQuarter.prior_of_complete src nq gap sm row holes.monic holes.complete⟩
open FusionPhysicalFirstUniform (length_marks)
/-- The terminal index need not be supplied. Reflection of the complete
marking makes its largest level nonnegative. The endpoint at 1 then
forces the index one above this largest level to be positive and even. -/
theorem exists_terminalEleven {L:ℕ} {xs:Layers} {R:ℝ} {q:ℂ} {A P:ℂ[X]}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) :
    ∃ j:ℕ, 0<j ∧ Even j ∧ (∀a∈xs,a.1≤(j:ℤ)-1) ∧ (∃a∈xs,a.1=(j:ℤ)-1) ∧
      PhysicalHoles j q A P xs (1/R) (X-1) ∧ shell (N j q A P xs) (1/R) (1/R)⁻¹={1} ∧
      ∃E:ℂ→ℂ,Prior L j q A xs (1/R) (X-1) E := by
  classical
  have len:=length_marks src.degree src.marks
  have pos:=src.positive
  have ne:xs.toFinset.Nonempty:=by
    cases xs with
    | nil => simp at len;omega
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨a,ha,upper⟩:=xs.toFinset.exists_max_image Prod.fst ne
  have member:a∈xs:=List.mem_toFinset.mp ha
  have small:‖q‖<1/4:=by
    have h:2≤R^2:=by nlinarith [sq_nonneg (R-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg q),thin]
  have inv:=FusionPhysicalBaseRow.reciprocal_roots src.monic src.degree src.origin src.reciprocal
  have reflect:=FusionPhysicalBaseRow.reciprocal_marks nq small src.marks inv src.shell
  have mate:FusionPhysicalBaseRow.flip a∈xs:=reflect.mem_iff.mp (List.mem_map_of_mem member)
  have e:=upper _ (List.mem_toFinset.mpr mate)
  change -a.1≤a.1 at e
  let j:=a.1.toNat+1
  have eq:a.1=(j:ℤ)-1:=by dsimp [j];omega
  have top:∀b∈xs,b.1≤(j:ℤ)-1:=fun b hb=>(upper b (List.mem_toFinset.mpr hb)).trans_eq eq
  have hit:∃b∈xs,b.1=(j:ℤ)-1:=⟨a,member,eq⟩
  obtain ⟨even,holes,roots,prior⟩:=XXZ.FusionPhysicalTerminalHole.from_sourceEleven src nq large thin top hit
  exact ⟨j,Nat.zero_lt_succ _,even,top,hit,holes,roots,prior⟩
end XXZ.FusionPhysicalTerminalHole
end

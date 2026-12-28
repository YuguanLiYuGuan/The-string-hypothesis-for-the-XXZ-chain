import XXZ.PhaseThreeRadiusRowBounds
/-! Port of the first-row estimate and improved product bound from
    ../lean/XXZ/ (4.19): FusionPhysicalPreviousLayer.first,
    FusionPhysicalFirstHoleLocation.central, StepElevenFirstProbe, StepElevenImproved,
    FusionPhysicalFirstAngularIdentity, StepElevenTransfer lines 272–395,
    and StepElevenRadialBound lines 47–101. -/
noncomputable section
open Polynomial Set Metric
namespace XXZ.FusionPhysicalPreviousLayer
open FusionPhysicalAnnulus (U)
open FusionPhysicalAdjacentTelescope (B)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionAnnularRemainder (OnBoundary annulus)
open FusionWidePhysical (W V)
open FusionAnnularRemainder (boundary)
open FusionWronskianNormalized (rev_eval)
open FusionPhysicalAdjacentTelescope (eval_marked origin)
open FusionPhysicalReciprocalRatio (lower)
private theorem zero_flip (q:ℂ) (xs:Layers) :
    FusionPhysicalAnnulus.selected q 0 (xs.map FusionPhysicalBaseRow.flip)=
      (FusionPhysicalAnnulus.selected q 0 xs).map Inv.inv := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases e:a.1=0 <;>
      simp [FusionPhysicalAnnulus.selected,FusionPhysicalBaseRow.flip,FusionPhysicalAnnulus.rootAt,e] at ih ⊢ <;>
      exact ih

/-- The first paper row has no interior term. Its previous layer is exactly
reciprocal as a monic polynomial, including any roots at either fixed point. -/
theorem first {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (small:‖q‖<1/4) :
    let b:=FusionPhysicalAdjacentTelescope.marked (FusionPhysicalAnnulus.selected q 0 xs)
    reciprocal b=b ∧ ∀y,OnBoundary y → b.eval y/(reciprocal b).eval y=1 := by
  let zs:=FusionPhysicalAnnulus.selected q 0 xs
  let b:=FusionPhysicalAdjacentTelescope.marked zs
  have mir:=FusionPhysicalBaseRow.reciprocal_marks nq small src.marks
    (FusionPhysicalBaseRow.reciprocal_roots src.monic src.degree src.origin src.reciprocal) src.shell
  have p:(FusionPhysicalAnnulus.selected q 0 (xs.map FusionPhysicalBaseRow.flip)).Perm zs:=
    (mir.filter _).map _
  rw [zero_flip] at p
  have sh:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell 0
  have nz:∀a∈zs,a≠0:=fun a ha=>norm_pos_iff.mp (by linarith [(sh a ha).1])
  have rb:reciprocal b=b:=by
    apply Polynomial.funext
    intro y
    rw [FusionPhysicalAdjacentTelescope.reciprocal_marked _ nz]
    rw [show b=FusionPhysicalAdjacentTelescope.marked zs by rfl,
      eval_marked]
    exact (by simpa [List.map_map,Function.comp_def] using (p.map (fun z=>y-z)).prod_eq)
  refine ⟨rb,?_⟩
  intro y cy
  change b.eval y/(reciprocal b).eval y=1
  rw [rb,div_self]
  exact norm_pos_iff.mp ((pow_pos (by norm_num : (0:ℝ)<1/4) _).trans_le
    (lower zs sh (cy.imp (fun v=>v.le) id)))
end XXZ.FusionPhysicalPreviousLayer
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalFirstHoleLocation
open FusionPhysicalAnnulus (selected edge U N D)
open FusionPhysicalAdjacentTelescope (B marked)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalAngularInverse (middleRoots logarithm)
open FusionAngularInverse (phase)
open FusionWidePhysical (V W)
open FusionWideEndpoint (shellFactor)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalHoleQuarter (QuarterComparison)
open FusionPhysicalAdjacentTelescope (eval_marked rev_linear)
open FusionPhysicalRowComparison (lin_eval)
open FusionPhysicalAngularDifference (atoms layer_product)
open FusionPhysicalRowInduction (regular)
theorem central {L:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (sm:‖q‖<1/4) (ny:y≠0)
    (nb:(marked (selected q 0 xs)).eval y≠0) :
    ((selected q 0 xs).map (shellFactor y)).prod=1 := by
  let zs:=selected q 0 xs
  let b:=marked zs
  have nz:∀a∈zs,a≠0:=fun a ha=>norm_pos_iff.mp (by linarith [(FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell 0 a ha).1])
  have unit:b.coeff 0=1:=by simpa only [b,zs,coeff_zero_eq_eval_zero,FusionPhysicalLayerZero.constant] using FusionPhysicalLayerZero.at_origin src nq sm
  have self:reciprocal b=b:=(FusionPhysicalPreviousLayer.first src nq sm).1
  have rev:b.reverse=b:=by simpa only [reciprocal,unit,inv_one,map_one,one_mul] using self
  rw [atoms _ nz,←eval_marked,←lin_eval,←rev_linear _ ny]
  change b.eval y/b.reverse.eval y=1
  rw [rev,div_self nb]
theorem firstNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (tiny:65536*‖q‖*R^2≤1)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (active:Active xs 1) : QuarterComparison L 1 q A := by
  have kpositive11:=budget11.positive
  have thin:‖q‖*R^2≤1/65536:=by nlinarith only [tiny]
  have w:=XXZ.FusionPhysicalWidePhaseModulus.allEleven src nq large tiny active
  obtain ⟨J,E,prior,ang,est⟩:=w 0 (by omega)
  have gap:2*‖q‖<1/4:=by
    have h:=mul_le_mul_of_nonneg_left (show 8≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
    linarith
  have qs:‖q‖<1/4:=by linarith [norm_nonneg q]
  have p:0<d q 0 xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,idx⟩:=active
    exact ⟨a,ha,by omega⟩
  intro y cy
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have rp:0<R:=by linarith
  have pos:=regular (s:=1/4) (j:=1) src nq (by linarith) gap cy.ge (by rw [cy];norm_num) (by linarith)
  change V L q A 1 y≠0 at pos
  obtain ⟨equ,delta⟩:=est y (by rw [cy,div_le_iff₀ rp];linarith) (by linarith)
  let F:=phase (logarithm L 0 q xs J) y
  have ampl:‖F‖≤1/3:=by
    have t:=norm_sub_norm_le (F/y) (1:ℂ)
    rw [norm_one,norm_div] at t
    change ‖F/y-1‖≤_ at delta
    rw [cy] at t
    linarith
  have deg:‖F‖^d q 0 xs≤1/3:=by
    have h:=pow_le_pow_of_le_one (norm_nonneg F) (show ‖F‖≤1 by linarith) p
    rw [pow_one] at h
    exact h.trans ampl
  have cz:(marked (selected q 0 xs)).eval y≠0:=by
    have h:=FusionPhysicalPreviousLayer.first src nq qs
    have eq:=h.2 y (Or.inl cy)
    intro z
    rw [z,zero_div] at eq
    exact zero_ne_one eq
  have lis:middleRoots q 0 xs=selected q 0 xs++selected q (edge 1) xs:=by rfl
  have e:V L q A (-1) y/V L q A 1 y= -F^(d q 0 xs)*((B q 1 xs).eval y/((B q 1 xs).coeff 0*(reciprocal (B q 1 xs)).eval y)):=by
    change V L q A (-1) y/V L q A 1 y= -F^(d q 0 xs)*_ at equ
    rw [lis,List.map_append,List.prod_append,central src nq qs ny cz,one_mul,layer_product (j:=1) src nq ny] at equ
    exact equ
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  let b:=(B q 1 xs).eval y/(reciprocal (B q 1 xs)).eval y
  have bn:‖b‖≤2:=by
    have dist:‖b-1‖≤(9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^FusionPhysicalInteriorDegrees.H 1 xs:=(XXZ.FusionPhysicalReciprocalRatio.bothNineEleven budget11 src nq large thin (by linarith) 1 y (Or.inl cy.le)).2
    have le:=norm_sub_norm_le b (1:ℂ)
    rw [norm_one] at le
    linarith [pow_le_one₀ (by positivity : 0≤9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (show 9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1 by linarith) (n:=FusionPhysicalInteriorDegrees.H 1 xs)]
  have cn:15/16≤‖(B q 1 xs).coeff 0‖:=by
    simpa only [B,edge,coeff_zero_eq_eval_zero,FusionPhysicalLayerZero.constant,Nat.cast_one,Nat.cast_ofNat,show (1:ℤ)+1=2 by decide] using (XXZ.FusionPhysicalMarkedGrid.layerNineEleven budget11 src nq large thin small 2).1
  change ‖W L q A 1 y/V L q A 1 y-1‖<1
  rw [FusionWidePhysical.W_first,add_div,div_self pos,add_sub_cancel_right,e,norm_mul,norm_neg,norm_pow]
  rw [show (B q 1 xs).eval y/((B q 1 xs).coeff 0*(reciprocal (B q 1 xs)).eval y)=b/(B q 1 xs).coeff 0 by unfold b;ring,norm_div]
  have bound:=div_le_div₀ (by norm_num) bn (by norm_num : (0:ℝ)<15/16) cn
  exact (mul_le_mul deg bound (by positivity) (by norm_num)).trans_lt (by norm_num)
end XXZ.FusionPhysicalFirstHoleLocation
end
noncomputable section
open Polynomial
namespace XXZ.StepElevenProduct
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalInteriorDegrees
open FusionPhysicalRowInduction (Source Active)
open FusionWronskianRootShell (shell)
open FusionPhysicalLayerConstant (etaNineEleven)

/-- The first estimate already places *every* numerator root of the selected
annulus between 1/4 and 4. Only 192 times the first error has to be small here.
The stronger angular separation tests will use the resulting second estimate. -/
theorem quarter {L D r:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (thin:‖q‖*256^2≤1/65536)
    (last:Active xs D) (inside:r+1≤D)
    (cj:J.roots=shell (N r q A P xs) (1/256) (1/256)⁻¹) :
    ∀z∈J.roots,1/4≤‖z‖ ∧ ‖z‖≤4 := by
  have sz:‖q‖≤1/2^32:=by linarith
  cases r with
  | zero => exact StepElevenQuarterZero.zero src nq sz cj
  | succ i =>
    have active:Active xs (i+1):=by
      obtain ⟨x,hx,f⟩:=last
      exact ⟨x,hx,by omega⟩
    have gap:2*‖q‖<1/256:=by linarith
    have sm:192*etaNineEleven coarse 256 q≤1:=by
      rw [mul_comm,←le_div_iff₀ (by norm_num : (0:ℝ)<192)]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num,max_le ?_ ?_⟩
      · change 594*141*‖q‖≤_
        linarith
      · linarith
    have row:=FusionPhysicalAllRows.allEleven src nq rfl thin active (i+1) le_rfl
    have probe:FusionPhysicalHoleQuarter.QuarterComparison L (i+1) q A:=by
      cases i with
      | zero => exact FusionPhysicalFirstHoleLocation.firstNineEleven coarse src nq rfl (by linarith) sm active
      | succ j => exact FusionPhysicalInteriorHoleLocation.comparisonNineEleven coarse src nq rfl thin sm active
    intro z hz
    have t:=FusionPhysicalHoleQuarter.location src nq gap row probe cj z hz
    exact ⟨t.1.le,t.2.le⟩

def improved : Estimate where
  k := 13
  positive := by norm_num
  ratio := by
    intro L D r q y A P xs R src nq large thin last active inside hy low J T m mt at0 rev cj ct h ht
    subst R
    have tiny:‖q‖≤1/2^32:=by linarith
    have rows:=FusionPhysicalAllRows.allEleven src nq rfl thin last
    obtain ⟨T',_,_,_,ct',tl,_⟩:=FusionWronskianNormalized.normalized (rows (r+1) inside)
    have b:=ct.trans ct'.symm
    have qy:‖q*y‖≤1/1000000:=by
      rw [norm_mul]
      exact (mul_le_mul tiny hy (norm_nonneg _) (by positivity)).trans (by norm_num)
    exact StepElevenProductSharp.sharper (R:=256) rfl qy hy low m mt at0 rev
      (quarter src nq thin last inside cj) (fun z hz=>(tl z (b ▸ hz)).1) active
      (by rw [h];exact StepNineRatio.order_le q r xs) (by rw [h,ht];exact FusionPhysicalInteriorDegrees.adjacent_order q r xs)
end XXZ.StepElevenProduct
end
noncomputable section
open Polynomial Set Metric Filter
open scoped Topology
namespace XXZ.FusionPhysicalFirstAngularIdentity
open FusionPhysicalAnnulus
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAdjacentTelescope (marked B)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalAngularInverse (Angular logarithm middleRoots)
open FusionPhysicalAngularDifference (in_closure)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalSmallerEndpoint (d)
open FusionAngularInverse (phase Shell)
open FusionWidePhysical (W V)
open FusionWideEndpoint (shellFactor)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalPositiveEndpoint (G)
open FusionPhysicalAngularDifference (combine genericV extend_shell phase_cont shell_in endpoint_safe layer_product)
open FusionPhysicalFirstHoleLocation (central)
open FusionPhysicalAnnulus (ev_ordinary)
open FusionPhysicalAdjacentTelescope (plus origin)
open FusionWronskianNormalized (rev_eval)
open FusionPhysicalInteriorHoleLocation (displacement)
def power (L:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) (y:ℂ) :=
  (phase (logarithm L 0 q xs J) y)^(d q 0 xs)
def discrepancy (L:ℕ) (q:ℂ) (xs:Layers) (A P J:ℂ[X]) (y:ℂ) :=
  G L 1 q xs A P y-power L q xs J y/(B q 1 xs).coeff 0
theorem ordinaryEleven {L:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) (o:Ordinary q A 1 y) (o':Ordinary q A 3 y)
    (vp:V L q A 1 y≠0) (vm:V L q A (-1) y≠0) (vn:V L q A 3 y≠0)
    (nr:(reciprocal (B q 1 xs)).eval y≠0)
    (ang:V L q A (-1) y/V L q A 1 y= -power L q xs J y*((middleRoots q 0 xs).map (shellFactor y)).prod) :
    discrepancy L q xs A P J y=(N 1 q A P xs).eval y/(D L 1 q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L 1 q A P xs y := by
  have t:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have free (k:ℕ) (hk:k∈Finset.range 3):=o.2 k hk
  have cz: (marked (selected q 0 xs)).eval y≠0:=by
    have f:=free 1 (by decide)
    rw [show idx 1 1-1=0 by decide,plus nq src.monic src.degree src.marks] at f
    exact right_ne_zero_of_mul (left_ne_zero_of_mul f)
  have b:(B q 1 xs).eval y≠0:=by
    have f:=free 2 (by decide)
    rw [show idx 1 2-1=edge 1 by decide,plus nq src.monic src.degree src.marks] at f
    exact right_ne_zero_of_mul (left_ne_zero_of_mul f)
  change _= -power L q xs J y*((selected q 0 xs++selected q (edge 1) xs).map (shellFactor y)).prod at ang
  rw [List.map_append,List.prod_append,central src nq (by linarith [norm_nonneg q]) ny cz,
    one_mul,layer_product (j:=1) src nq ny] at ang
  have ratio: V L q A (-1) y/V L q A 1 y =
      -(power L q xs J y/(B q 1 xs).coeff 0)*1*((B q 1 xs).eval y/(reciprocal (B q 1 xs)).eval y):=by
    rw [ang];simp only [div_eq_mul_inv,mul_inv_rev];ring
  have z:=FusionWidePhysical.W_first L q y A
  have sum: W L q A 1 y=V L q A (-1) y+0+V L q A 1 y:=by simpa using z
  have e:=combine (1:ℂ) _ _ 1 _ _ 0 _ _ _ b nr vp vm vn ratio sum
  have eq:=FusionPhysicalAdjacentSquare.scaled (j:=1) src nq gap (by decide) lo hi b
  have den:(D L 1 q xs).eval y≠0:=FusionPhysicalAnnulus.denominator_nonzero nq (by linarith) gap src.shell y lo (by norm_num;exact hi)
  have z1: Z L 1 q A xs y=(N 1 q A P xs).eval y/(D L 1 q xs).eval y:=(eq_div_iff den).mpr
    (numerator_on_ordinary src.monic src.degree src.reciprocal nq src.wronskian src.marks y ny o)
  rw [z1] at eq
  rw [discrepancy,XXZ.FusionPhysicalPositiveEndpoint.on_ordinaryEleven src nq large thin lo hi o o']
  have u:(U 1).eval y=1:=by norm_num [U]
  simp only [u,FusionPhysicalPositiveEndpoint.factor,one_mul] at eq ⊢
  simp only [one_mul,zero_div,add_zero,mul_one] at e
  exact e.trans eq
theorem coreEleven {L:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L 0 q A xs J) (sy:Shell y) :
    discrepancy L q xs A P J y=(N 1 q A P xs).eval y/(D L 1 q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L 1 q A P xs y := by
  have t:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have se:=Set.Subset.trans shell_in subset_closure
  have reg:ContinuousOn (discrepancy L q xs A P J) {z|Shell z}:=
    ((XXZ.FusionPhysicalPositiveEndpoint.regularEleven (j:=1) src nq large thin).2.mono se).sub
      (((phase_cont ang.1).pow _).div_const _)
  have den (z:ℂ) (h:Shell z):(D L 1 q xs).eval z≠0:=FusionPhysicalAnnulus.denominator_nonzero nq
    (by linarith) gap src.shell z (by linarith [h.1]) (by norm_num;linarith [h.2])
  have mult:=FusionPhysicalAdjacentSquare.regular (j:=1) src nq gap (by decide)
  apply extend_shell reg (((N 1 q A P xs).continuous.continuousOn.div
    (D L 1 q xs).continuous.continuousOn den).mul (mult.2.mono se)) _ sy
  have ord:=ev_ordinary nq A src.monic.ne_zero
  have v:=genericV (L:=L) nq src.monic.ne_zero
  have nr:reciprocal (B q 1 xs)≠0:=mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (origin src.monic src.origin nq src.marks _)))
    (mt reverse_eq_zero.mp (FusionPhysicalAdjacentTelescope.marked_monic _).ne_zero)
  filter_upwards [ord 1,ord 3,v 1,v (-1),v 3,(finite_setOfPred_isRoot nr).compl_mem_cofinite] with z o o' p m n h
  intro sh
  exact XXZ.FusionPhysicalFirstAngularIdentity.ordinaryEleven src nq large thin (by linarith [sh.1]) (by linarith [sh.2]) o o' p m n h (ang.2.1 z sh)
theorem identityEleven {L:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers} {E:ℂ→ℂ} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:Prior L 0 q A xs (1/R) J E) (ang:Angular L 0 q A xs J) (act:0<d q 0 xs)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    discrepancy L q xs A P J y=(N 1 q A P xs).eval y/(D L 1 q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L 1 q A P xs y := by
  by_cases sh:Shell y
  · exact XXZ.FusionPhysicalFirstAngularIdentity.coreEleven src nq large thin ang sh
  have out:‖y‖<1/2 ∨ 2<‖y‖:=by by_cases l:‖y‖<1/2;exact Or.inl l;exact Or.inr (by by_contra! h;exact sh ⟨by linarith,h⟩)
  have t:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have p:=norm_pos_iff.mpr ny
  have li:1/4≤‖y⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ p];linarith
  have ui:‖y⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ p];linarith
  have io:‖y⁻¹‖<1/2 ∨ 2<‖y⁻¹‖:=by
    rw [norm_inv,←one_div];rcases out with h|h
    · right;rw [lt_div_iff₀ p];linarith
    · left;rw [div_lt_iff₀ p];linarith
  have ord (k:ℕ):=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell k y lo
    (by norm_num;exact hi) out
  have oi:=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell 1 y⁻¹ li
    (by norm_num;simpa only [norm_inv] using ui) io
  have f:=oi.2 2 (by decide)
  rw [show idx 1 2-1=edge 1 by decide,plus nq src.monic src.degree src.marks] at f
  have rb:(reciprocal (B q 1 xs)).eval y≠0:=by
    rw [reciprocal,eval_mul,eval_C,rev_eval _ ny]
    exact mul_ne_zero (inv_ne_zero (origin src.monic src.origin nq src.marks _))
      (mul_ne_zero (pow_ne_zero _ ny) (right_ne_zero_of_mul (left_ne_zero_of_mul f)))
  have vm:V L q A (-1) y≠0:=by
    rw [show (-1:ℤ)= -(1:ℤ) by ring,FusionWidePhysical.flip L nq ny A src.reciprocal,neg_ne_zero]
    exact endpoint_safe nq gap (by decide:1≤1) ui oi
  exact XXZ.FusionPhysicalFirstAngularIdentity.ordinaryEleven src nq large thin lo hi (ord _) (ord _) (endpoint_safe nq gap (by decide:1≤1) hi (ord _))
    vm (endpoint_safe nq gap (by decide:1≤3) hi (ord _)) rb
    (XXZ.FusionPhysicalWidePhase.identityEleven src nq large thin prior act ny (by linarith) (by linarith))
/-- The first physical fused row has a constant negative endpoint.
Its positive endpoint and the physical angular power agree at every zero,
including coincidences with the central Baxter layer. -/
theorem allNineEleven {L:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (holes:PhysicalHoles 1 q A P xs (1/R) K) :
    ∃J:ℂ[X], Angular L 0 q A xs J ∧ ∀y∈K.roots,
      (B q 1 xs).coeff 0*G L 1 q xs A P y=power L q xs J y ∧ 4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have later:Active xs 2:=by
    by_contra h
    have top:∀a∈xs,a.1≤((1:ℕ):ℤ)-1:=by intro a ha;by_contra n;exact h ⟨a,ha,by omega⟩
    exact (by decide : ¬Even 1) (FusionPhysicalTerminalHole.terminal top holes).1
  have active:Active xs 1:=by obtain ⟨a,ha,h⟩:=later;exact ⟨a,ha,by omega⟩
  have act:=FusionPhysicalSmallerEndpoint.d_positive q 0 xs (by
    obtain ⟨a,ha,h⟩:=active;exact ⟨a,ha,by omega⟩)
  obtain ⟨J,E,prior,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin active 0 (by decide)
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have sm:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1:=by linarith
  have tiny:=XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin
  have rp:0<R:=by linarith
  have qR:‖q‖*R≤1/4:=by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (show 0≤R-1 by linarith)]
  have gap:2*‖q‖<1/R:=by rw [lt_div_iff₀ rp];linarith
  have qs:‖q‖<1/4:=by nlinarith [mul_le_mul_of_nonneg_left (show 2≤R by linarith) (norm_nonneg q)]
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin active
  have probe:=XXZ.FusionPhysicalFirstHoleLocation.firstNineEleven XXZ.StepElevenProduct.improved src nq large tiny sm active
  have allLoc:=FusionPhysicalHoleQuarter.of_holes src nq gap (row 1 le_rfl) probe holes
  have size:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin sm 0
  have den: FusionPhysicalMarkedGrid.target q 0 xs=(B q 1 xs).coeff 0:=by
    change FusionPhysicalLayerZero.constant q 0 xs*FusionPhysicalLayerZero.constant q 2 xs=_
    rw [FusionPhysicalLayerZero.at_origin src nq qs,one_mul,coeff_zero_eq_eval_zero]
    rfl
  rw [den] at size
  have nz:(B q 1 xs).coeff 0≠0:=origin src.monic src.origin nq src.marks _
  refine ⟨J,ang,?_⟩
  intro y root
  obtain ⟨lo,hi⟩:=allLoc y root
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr ny)];linarith
  have near:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large tiny (row 0 (by decide)) prior act ny (by linarith) (by linarith)
  have diff:=displacement ny near
  have g:=XXZ.FusionPhysicalPositiveEndpoint.uniformSharp XXZ.StepElevenProduct.improved (j:=1) src nq large thin (by linarith) later (in_closure lo.le hi.le)
  have h:=FusionPhysicalPreviousLayer.occupied_H (j:=1) later
  have en':0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have pow:=StepElevenEndpoint.loss_small en' small h
  have sq:=pow_le_pow_left₀ en' (show XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1/744 by linarith) 2
  have eq:=XXZ.FusionPhysicalFirstAngularIdentity.identityEleven src nq large thin prior ang act lo.le hi.le
  rw [holes.complete] at root
  have nr:(N 1 q A P xs).eval y=0:=isRoot_of_mem_roots (Multiset.mem_filter.mp root).1
  rw [nr,zero_div,zero_mul,discrepancy,sub_eq_zero,eq_div_iff nz,mul_comm] at eq
  refine ⟨eq,?_⟩
  apply FusionPhysicalRadialSeparation.of_displacement act (diff.trans (by linarith)) 1 size.1 size.2
    (g.trans (by linarith)) (w:=1) (by norm_num [U])
  simpa only [mul_one,power] using eq
end XXZ.FusionPhysicalFirstAngularIdentity
end

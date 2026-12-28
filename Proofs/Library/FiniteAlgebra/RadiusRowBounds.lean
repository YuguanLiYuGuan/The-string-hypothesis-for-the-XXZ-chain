import XXZ.PhaseThreeRadiusQuarter
import XXZ.PhaseThreeRadiusModulus
import XXZ.PhaseThreeRadiusEndpoint
/-! Ported from ../lean/XXZ/ (4.19), StepElevenRowsBound lines 302–593.
    The supporting lemmas are from FusionPhysical{RadialSeparation,
    AdjacentMarkedRoot,QuarterComparison,InteriorHoleLocation,LastMarkedLayer}
    and StepElevenTransfer.prior_dataEleven. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalRadialSeparation
open FusionAngularInverse (Shell phase SmallLog displacement)
open FusionPhysicalAnnulus (U)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalRowInduction (Source)

theorem ratio {u v w:ℂ} (lb:1/5≤‖u‖) (pv:‖v-u‖≤1/512) (pw:‖w-u‖≤1/512) :
    (19/20:ℝ)*‖w‖≤‖v‖ ∧ ‖v‖≤(21/20:ℝ)*‖w‖ ∧ 0<‖w‖ := by
  have a:=norm_sub_norm_le v u
  have b:=norm_sub_norm_le u v
  have c:=norm_sub_norm_le w u
  have d':=norm_sub_norm_le u w
  rw [norm_sub_rev] at b d'
  refine ⟨by linarith,by linarith,by linarith⟩

/-- Away from the unit circle, the two physical endpoints cannot cancel
even if their relative phase, or the number of other angular targets, varies. -/
theorem of_displacement {n:ℕ} (hn:0<n)
    {y τ v w F:ℂ} (delta:‖F-y‖≤1/64) (j:ℕ) (low:225/256≤‖τ‖) (high:‖τ‖≤289/256)
    (vp:‖v-(U j).eval y‖≤1/512) (wp:‖w-(U j).eval y‖≤1/512)
    (eqn:τ*v=(F)^n*w) : 4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have up:=norm_sub_norm_le (F) y
  have lo:=norm_sub_norm_le y (F)
  rw [norm_sub_rev] at lo
  have modEq:=congrArg norm eqn
  simp only [norm_mul,norm_pow] at modEq
  have unitLo (bad:‖y‖≤4/5 ∨ 5/4≤‖y‖) : 1/5≤‖(U j).eval y‖ := by
    by_cases ev:Even j
    · simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one]
      have a:=norm_sub_norm_le y (-1:ℂ)
      have b:=norm_sub_norm_le (-1:ℂ) y
      rw [norm_sub_rev] at b
      simp only [norm_neg,norm_one,sub_neg_eq_add] at a b
      rcases bad with h|h <;> linarith
    · simp [U,ev]; norm_num
  constructor
  · apply lt_of_not_ge
    intro badRad
    obtain ⟨rat,_,pw'⟩:=ratio (unitLo (Or.inl badRad)) vp wp
    have fp:‖F‖≤4/5+1/64:=by linarith
    have fp':‖F‖^n≤4/5+1/64:=by
      apply (pow_le_pow_left₀ (norm_nonneg _) fp n).trans
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤4/5+1/64) (by norm_num) hn
    have a:=mul_le_mul low rat (by positivity) (norm_nonneg _)
    have b:=mul_le_mul_of_nonneg_right fp' pw'.le
    linarith
  · apply lt_of_not_ge
    intro badRad
    obtain ⟨_,rat,pw'⟩:=ratio (unitLo (Or.inr badRad)) vp wp
    have fp:5/4-1/64≤‖F‖:=by linarith
    have fp':5/4-1/64≤‖F‖^n:=by
      apply fp.trans
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤‖F‖ by linarith) hn
    have a:=mul_le_mul high rat (norm_nonneg _) (by norm_num)
    have b:=mul_le_mul_of_nonneg_right fp' pw'.le
    linarith

theorem exclude {l:ℂ→ℂ} (logsmall:SmallLog l) {n:ℕ} (hn:0<n)
    {y τ v w:ℂ} (shell:Shell y) (j:ℕ) (low:225/256≤‖τ‖) (high:‖τ‖≤289/256)
    (vp:‖v-(U j).eval y‖≤1/512) (wp:‖w-(U j).eval y‖≤1/512)
    (eqn:τ*v=(phase l y)^n*w) : 4/5<‖y‖ ∧ ‖y‖<5/4 := by
  exact of_displacement hn ((displacement logsmall shell).trans (by norm_num)) j low high vp wp eqn
end XXZ.FusionPhysicalRadialSeparation
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalAdjacentMarkedRoot
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (U edge selected)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAdjacentTelescope (B marked)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalAngularDifference (negative)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionAngularInverse (Shell phase)
open FusionPhysicalAdjacentTelescope (eval_marked)
theorem product_bound (zs:List ℂ) (y:ℂ) {δ:ℝ} (pos:0≤δ)
    (separated:∀z∈zs,δ<‖y-z‖) :
    δ^zs.length≤‖(marked zs).eval y‖ ∧ (marked zs).eval y≠0 := by
  rw [eval_marked]
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have sep:=separated z (by simp)
    obtain ⟨lo,nz⟩:=ih (fun a ha=>separated a (by simp [ha]))
    simp only [List.length_cons,List.map_cons,List.prod_cons,norm_mul,pow_succ']
    exact ⟨mul_le_mul sep.le lo (pow_nonneg pos _) (norm_nonneg _),
      mul_ne_zero (norm_pos_iff.mp (pos.trans_lt sep)) nz⟩
theorem source_active {q y:ℂ} {j:ℕ} {xs:Layers} (hy:y∈selected q (edge j) xs) : Active xs (j+2) := by
  obtain ⟨z,hz,_⟩:=List.mem_map.mp hy
  obtain ⟨mem,h⟩:=List.mem_filter.mp hz
  have he:z.1=edge j:=by simpa using h
  exact ⟨z,mem,by rw [he];unfold edge;omega⟩
/-- Division away from every listed root retains the exponent H/N. Repeated
roots occur in the product with their full multiplicity. -/
theorem ratioNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L r h:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (hy:‖y‖≤4) (order:h*(selected q (edge r) xs).length≤H r xs)
    (sep:∀z∈selected q (edge r) xs,16384*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^h<‖y-z‖) :
    (B q r xs).eval y≠0 ∧ ‖(reciprocal (B q r xs)).eval y/(B q r xs).eval y-1‖≤1/768 := by
  have kpositive11:=budget11.positive
  let zs:=selected q (edge r) xs
  have en : 0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  obtain ⟨lower,nonzero⟩:=product_bound zs y (by positivity : 0≤16384*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^h) sep
  refine ⟨nonzero,?_⟩
  by_cases nil:zs=[]
  · have eq:B q r xs=1:=by change marked zs=1;rw [nil];simp [marked]
    have rev:(1:ℂ[X]).reverse=1:=by simpa only [map_one] using (Polynomial.reverse_C (1:ℂ))
    simp [eq,reciprocal,rev]
  have n:1≤zs.length:=List.length_pos_of_ne_nil nil
  have base:=XXZ.FusionPhysicalReciprocalRootDisk.disk_orderNineEleven budget11 src nq large thin small r y hy
  have power:=pow_le_pow_of_le_one en small order
  rw [pow_mul] at power
  have num:(18/16384:ℝ)^zs.length≤1/768:=by
    have a:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤18/16384) (by norm_num) n
    rw [pow_one] at a
    linarith
  change (B q r xs).eval y≠0 at nonzero
  rw [show (reciprocal (B q r xs)).eval y/(B q r xs).eval y-1=
    ((reciprocal (B q r xs)).eval y-(B q r xs).eval y)/(B q r xs).eval y by field_simp,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr nonzero)]
  calc
    _ ≤ 18^zs.length*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := base
    _ ≤ (18*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^h)^zs.length := by rw [mul_pow];gcongr
    _ = (18/16384:ℝ)^zs.length*(16384*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^h)^zs.length := by rw [←mul_pow];ring
    _ ≤ (1/768:ℝ)*‖(B q r xs).eval y‖ := mul_le_mul num lower (by positivity) (by norm_num)
end XXZ.FusionPhysicalAdjacentMarkedRoot
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalQuarterComparison
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (U edge selected Ordinary idx ordinary_on_annulus)
open FusionWidePhysical (V W)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalAngularInverse (logarithm)
open FusionPhysicalAngularDifference (frequency)
open FusionPhysicalPriorRow (Prior)
open FusionReciprocalRemainder (reciprocal)
open FusionAngularInverse (phase)
open FusionPhysicalRowInduction (regular active_H)
theorem negative_regular {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/4) (pj:0<j) (cy:‖y‖=1/4) :
    V L q A (-(j:ℤ)) y≠0 := by
  have uq:‖q‖≤1:=by linarith
  have no:=ordinary_on_annulus (s:=1/4) nq uq gap src.monic src.marks src.shell j y cy.ge
    (by rw [cy];norm_num) (Or.inl (by linarith))
  have a:=no.2 0 (by simp)
  have b:=no.2 1 (by simp)
  have bare:=no.1 0 (by simp)
  rw [show idx j 0=-(j:ℤ) by simp [idx]] at a bare
  rw [show idx j 1-1= -(j:ℤ)+1 by simp [idx];ring] at b
  have vac:q^(-(j:ℤ))*y-1≠0:=by
    intro bad
    rw [sub_eq_zero,zpow_neg,zpow_natCast,inv_mul_eq_one₀ (pow_ne_zero _ nq)] at bad
    have le:=pow_le_pow_of_le_one (norm_nonneg q) uq pj
    rw [pow_one] at le
    rw [←bad,norm_pow] at cy
    linarith
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ vac)) (mul_ne_zero (mul_ne_zero bare a) b)

theorem regroup (n u w:ℂ) (nu:n≠0) :
    n/u+w/u=(n/u)*(1+w/n) := by
  by_cases nz:u=0
  · simp [nz]
  · field_simp
theorem interiorNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (act:Active xs (j+2))
    (prior:Prior L (j+1) q A xs (1/R) J E) (cy:‖y‖=1/4)
    (amplitude:‖phase (logarithm L (j+1) q xs J) y‖≤1/3) :
    ‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y-1‖<1 := by
  have kpositive11:=budget11.positive
  let b:=(B q (j+2) xs).eval y/(reciprocal (B q (j+2) xs)).eval y
  let c:=FusionPhysicalPreviousLayer.factor L j q A xs y
  let f:=frequency L j q xs J y
  have g8:8≤R^2:=by nlinarith [sq_nonneg (R-1)]
  have h:=mul_le_mul_of_nonneg_left g8 (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have uq:‖q‖≤1:=by linarith
  have npos:=regular (s:=1/4) (j:=j+2) src nq uq gap cy.ge (by rw [cy];norm_num) (by linarith)
  have nneg:=negative_regular (j:=j+2) src nq gap (by omega) cy
  push_cast at npos nneg
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  have pos:0<d q (j+1) xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,ord⟩:=act
    exact ⟨a,ha,by omega⟩
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤R/2:=by rw [norm_inv,cy];norm_num;linarith
  have ph:=XXZ.FusionPhysicalAngularDifference.phi_wideEleven (j:=j) src nq large thin prior pos ny (by linarith) iy
  have equ:W L q A (j+2) y/V L q A ((j:ℤ)+2) y-1= -f*b*c := by
    have z:=FusionWidePhysical.normalized_sum L j q y A npos
    push_cast at z
    rw [z,regroup _ _ _ nneg,ph]
    unfold b c f FusionPhysicalPreviousLayer.factor
    ring
  have bsize:‖b‖≤2:=by
    have x:‖b-1‖≤(9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H (j+2) xs):=
      (XXZ.FusionPhysicalReciprocalRatio.bothNineEleven budget11 src nq large thin (by linarith) (j+2) y (Or.inl cy.le)).2
    have dlt:=norm_sub_norm_le b (1:ℂ)
    rw [norm_one] at dlt
    linarith [pow_le_one₀ (by positivity : 0≤9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (show 9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1 by linarith) (n:=H (j+2) xs)]
  have csize:‖c‖≤9/8:=by
    have x:‖c-1‖≤(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H j xs):=XXZ.FusionPhysicalPreviousLayer.fixedNineEleven budget11 src nq large thin (by linarith) act (Or.inl cy)
    have dlt:=norm_sub_norm_le c (1:ℂ)
    rw [norm_one] at dlt
    have pw:=pow_le_pow_of_le_one (by positivity : 0≤11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (show 11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1 by linarith) (active_H act)
    rw [pow_one] at pw
    linarith
  have freq:‖f‖≤(1/3)/(225/256):=by
    have mod:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven budget11 src nq large thin small (j+1)
    have den:(B q j xs).coeff 0*(B q (j+2) xs).coeff 0=FusionPhysicalMarkedGrid.target q (j+1) xs:=by
      simp only [FusionPhysicalMarkedGrid.target,FusionPhysicalLayerZero.constant,B,edge,coeff_zero_eq_eval_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [show (j:ℤ)+2+1=(j:ℤ)+1+2 by ring]
    dsimp only [f,frequency]
    rw [norm_div,norm_pow,den]
    apply div_le_div₀ (by norm_num) _ (by norm_num) mod.1
    simpa only [pow_one] using (pow_le_pow_of_le_one (norm_nonneg _) (show ‖phase (logarithm L (j+1) q xs J) y‖≤1 by linarith) pos).trans (show ‖phase (logarithm L (j+1) q xs J) y‖^1≤1/3 by simpa only [pow_one] using amplitude)
  rw [equ,norm_mul,norm_mul,norm_neg]
  calc
    _ ≤ ((1/3:ℝ)/(225/256)*2)*(9/8) :=
      mul_le_mul (mul_le_mul freq bsize (norm_nonneg _) (by norm_num)) csize (norm_nonneg _) (by norm_num)
    _ < 1 := by norm_num
end XXZ.FusionPhysicalQuarterComparison
end
noncomputable section
open Polynomial Complex Set
namespace XXZ.FusionPhysicalInteriorHoleLocation
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalAnnulus (U N D)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalHoleQuarter (QuarterComparison)
open FusionAngularInverse (phase Shell)
open FusionPhysicalAngularDifference (frequency difference negative)
open FusionPhysicalPositiveEndpoint (G)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalMarkedGrid (target)
theorem displacement {F y:ℂ} (ny:y≠0) (near:‖F/y-1‖≤1/256) :
    ‖F-y‖≤‖y‖/256 := by
  rw [show F/y-1=(F-y)/y by field_simp,norm_div,div_le_iff₀ (norm_pos_iff.mpr ny)] at near
  linarith
theorem prior_dataEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (last:Active xs (j+2)) :
    ∃J:ℂ[X],∃E:ℂ→ℂ, Prior L (j+1) q A xs (1/R) J E ∧ Angular L (j+1) q A xs J ∧ 0<d q (j+1) xs := by
  obtain ⟨J,E,p,a⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin last (j+1) (by omega)
  refine ⟨J,E,p,a,FusionPhysicalSmallerEndpoint.d_positive _ _ _ ?_⟩
  obtain ⟨v,mem,h⟩:=last
  exact ⟨v,mem,by omega⟩
theorem wideNineEleven {R:ℝ} {q:ℂ} (thin:‖q‖*R^2≤1/65536) :
    65536*‖q‖*R^2≤1 := by linarith
theorem comparisonNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (last:Active xs (j+2)) : QuarterComparison L (j+2) q A := by
  have kpositive11:=budget11.positive
  obtain ⟨J,E,prior,_,act⟩:=XXZ.FusionPhysicalInteriorHoleLocation.prior_dataEleven src nq large thin last
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin last (j+1) (by omega)
  intro y cy
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤R/2 := by rw [norm_inv,cy];norm_num;linarith
  have near:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) row prior act ny (by linarith) iy
  have diff:=displacement ny near
  have est:=norm_sub_norm_le (phase (logarithm L (j+1) q xs J) y) y
  exact XXZ.FusionPhysicalQuarterComparison.interiorNineEleven budget11 src nq large thin small last prior cy (by linarith)
theorem quarterNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (last:Active xs (j+2))
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∀y∈K.roots,1/4<‖y‖ ∧ ‖y‖<4 := by
  have kpositive11:=budget11.positive
  have gap:2*‖q‖<1/R := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith only [thin,mul_le_mul_of_nonneg_left (show R≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)]
  exact FusionPhysicalHoleQuarter.of_holes src nq gap (XXZ.FusionPhysicalAllRows.allEleven src nq large thin last (j+2) le_rfl)
    (XXZ.FusionPhysicalInteriorHoleLocation.comparisonNineEleven budget11 src nq large thin small last) holes
/-- Every hole of an interior fused row lies strictly in the smaller annulus.
The subsequent occupied row is sufficient, including at the penultimate row. -/
theorem interiorNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (later:Active xs (j+3))
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∀y∈K.roots,4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have kpositive11:=budget11.positive
  have earlier (a:ℕ) (h:a≤j+3) : Active xs a := by
    obtain ⟨z,mem,dz⟩:=later
    exact ⟨z,mem,by omega⟩
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  have sm:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1:=by linarith
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin later (j+1) (by omega)
  obtain ⟨J,E,prior,ang,act⟩:=XXZ.FusionPhysicalInteriorHoleLocation.prior_dataEleven src nq large thin (earlier (j+2) (by omega))
  have mod' := XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven budget11 src nq large thin sm (j+1)
  have tz:target q (j+1) xs≠0:=norm_pos_iff.mp (by linarith [mod'.1])
  have den:(B q j xs).coeff 0*(B q (j+2) xs).coeff 0=target q (j+1) xs := by
    simp only [target,FusionPhysicalLayerZero.constant,B,FusionPhysicalAnnulus.edge,coeff_zero_eq_eval_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show (j:ℤ)+2+1=(j:ℤ)+1+2 by ring]
  have err (n:ℕ) (hn:1≤n) : StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) n≤1/512 := by
    have stable:=StepElevenEndpoint.loss_small (Real.sqrt_nonneg _) small hn
    exact stable.trans (by nlinarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) (show XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1/744 by linarith) 2])
  intro y root
  obtain ⟨lo,hi⟩:=XXZ.FusionPhysicalInteriorHoleLocation.quarterNineEleven budget11 src nq large thin sm (earlier (j+2) (by omega)) holes y root
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr ny)];linarith
  have near:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) row prior act ny (by linarith) (by linarith)
  have diff:=displacement ny near
  have ends:=XXZ.FusionPhysicalAngularDifference.endsSharp budget11 src nq large thin (by linarith) later lo.le hi.le
  have eqn:=XXZ.FusionPhysicalAngularDifference.hole_fixedEleven src nq large thin prior act ang holes lo.le hi.le (isRoot_of_mem_roots root)
  simp only [difference,frequency,den,sub_eq_zero] at eqn
  apply FusionPhysicalRadialSeparation.of_displacement act (diff.trans (by linarith)) (j+2) mod'.1 mod'.2
    (ends.1.trans (err _ (FusionPhysicalPreviousLayer.occupied_H later)))
    (ends.2.trans (err _ (FusionPhysicalPreviousLayer.occupied_H (earlier (j+1) (by omega)))))
  rw [eqn]
  field_simp [tz]
/-- This includes the last row, whose hole polynomial is exactly X−1. -/
theorem allNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∀y∈K.roots,4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have kpositive11:=budget11.positive
  by_cases later:Active xs (j+3)
  · exact XXZ.FusionPhysicalInteriorHoleLocation.interiorNineEleven budget11 src nq large thin small later holes
  have top:∀a∈xs,a.1≤((j+2:ℕ):ℤ)-1 := by
    intro a ha
    by_contra h
    exact later ⟨a,ha,by omega⟩
  obtain ⟨_,_,roots⟩:=FusionPhysicalTerminalHole.terminal top holes
  rw [roots]
  norm_num
end XXZ.FusionPhysicalInteriorHoleLocation
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalLastMarkedLayer
open FusionPhysicalAnnulus (U selected edge)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalAngularDifference (negative)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalMarkedGrid (target)
open FusionAngularInverse (phase)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalInteriorHoleLocation (displacement)
open FusionPhysicalRowInduction (active_H)
/-- An identity at actual marked Baxter roots. The index j refers to
the positive exponent j+1 of the marks, including repeated occurrences. -/
def AtMarks (L j:ℕ) (q:ℂ) (A P J:ℂ[X]) (xs:Layers) : Prop :=
  ∀y∈selected q (edge j) xs, target q (j+1) xs*(U (j+2)).eval y =
    (phase (logarithm L (j+1) q xs J) y)^(d q (j+1) xs)*negative L j q xs A P y
theorem radius_of_relationNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {E:ℂ→ℂ} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (active:Active xs (j+2))
    (prior:Prior L (j+1) q A xs (1/R) J E) (eqn:AtMarks L j q A P J xs) :
    ∀y∈selected q (edge j) xs,4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have kpositive11:=budget11.positive
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  have sm:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1:=by linarith
  have act:0<d q (j+1) xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,h⟩:=active
    exact ⟨a,ha,by omega⟩
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin active (j+1) (by omega)
  have mod':=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven budget11 src nq large thin sm (j+1)
  intro y hy
  obtain ⟨lo,hi⟩:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell (edge j) y hy
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤R/2:=by
    rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr ny)]
    nlinarith [mul_le_mul_of_nonneg_left lo (show 0≤R/2 by linarith)]
  have near:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) row prior act ny (by linarith) iy
  have err:=XXZ.FusionPhysicalAngularDifference.negativeSharp budget11 src nq large thin (by linarith) active
    (FusionPhysicalAngularDifference.in_closure (show 1/4≤‖y‖ by linarith) (show ‖y‖≤4 by linarith))
  have e0:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  have pow:=StepElevenEndpoint.loss_small e0 small (active_H active)
  have sq:=pow_le_pow_left₀ e0 (show XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1/744 by linarith) 2
  exact FusionPhysicalRadialSeparation.of_displacement act ((displacement ny near).trans (by linarith)) (j+2)
    mod'.1 mod'.2 (by simp) (err.trans (by linarith)) (eqn y hy)
/-- The layer two exponents farther out is empty. This includes the
outermost positive mark and also the end of either parity sequence. -/
theorem physicalNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (empty:B q (j+2) xs=1) :
    ∀y∈selected q (edge j) xs,4/5<‖y‖ ∧ ‖y‖<5/4 := by
  have kpositive11:=budget11.positive
  intro y hy
  obtain ⟨a,ha,hz⟩:=List.mem_map.mp hy
  obtain ⟨ha,eq⟩:=List.mem_filter.mp ha
  have val:a.1=edge j:=by simpa using eq
  have act:Active xs (j+2):=⟨a,ha,by unfold edge at val;omega⟩
  obtain ⟨J,E,pr,ang,_⟩:=XXZ.FusionPhysicalInteriorHoleLocation.prior_dataEleven src nq large thin act
  exact XXZ.FusionPhysicalLastMarkedLayer.radius_of_relationNineEleven budget11 src nq large thin small act pr
    (fun _ h=>XXZ.FusionPhysicalTerminalRelation.terminal_relationEleven src nq large thin ang empty h) y hy
end XXZ.FusionPhysicalLastMarkedLayer
end

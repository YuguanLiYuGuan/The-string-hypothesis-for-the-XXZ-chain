import XXZ.PhaseThreeRadiusBandStep
/-! Estimates on the two closed annuli. From ../lean/XXZ/ (4.19),
    FusionPhysicalEightCircles.Window, FusionPhysicalBandRatio
    through unit_bound and divide, and StepElevenBandsBound lines 350–634. -/
noncomputable section
open Polynomial Metric Set
namespace XXZ.FusionPhysicalEightCircles
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalInteriorDegrees (H)
open FusionInteriorPhysicalWeight (weight)
open FusionWidePhysical (W V)
/-- The two closed annuli stay uniformly separated from the marked roots
and from their reciprocals. -/
abbrev Window (y:ℂ) : Prop := 1/8≤‖y‖ ∧ ‖y‖≤1/4 ∨ 4≤‖y‖ ∧ ‖y‖≤8
/-- The complete physical correction term on both closed annuli
$1/8≤|y|≤1/4$ and $4≤|y|≤8$. Once the roots have been marked the estimate has no remaining
assumptions about earlier rows, auxiliary zeros or transfer values. -/
theorem bound_multiplierNineEleven {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) {y:ℂ} (cy:Window y) (M:ℂ) (bar:‖M‖≤3^(H r xs)) :
    ‖(U r).eval y*M*(W L q A r y/V L q A ((r:ℤ)+2) y)‖≤(6318*‖q‖)^(H r xs) := by
  have rows:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin last
  have R8:8≤R := by linarith
  have rp:0<R := by linarith
  have ps:0<1/R := one_div_pos.mpr rp
  have s:1/R<1/8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have qR:‖q‖*R≤1/4 := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (by linarith : 0≤R-1)]
  have gap:2*‖q‖<1/R := by rw [lt_div_iff₀ rp];linarith
  have bq:‖q‖≤1/1024 := by nlinarith [mul_le_mul_of_nonneg_left R8 (norm_nonneg q)]
  have hy:1/8≤‖y‖ ∧ ‖y‖≤8 := ⟨cy.elim And.left (fun h=>by linarith [h.1]), cy.elim (fun h=>by linarith [h.2]) And.right⟩
  have qr8:‖q‖*R≤1/8 := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (by linarith : 0≤R-8)]
  have qy:‖q*y‖≤1/R := by
    rw [norm_mul,le_div_iff₀ rp]
    nlinarith [mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (norm_nonneg q) rp.le)]
  have ok:‖y‖<1/2 ∨ 2<‖y‖ := by
    rcases cy with h|h
    · left;linarith [h.2]
    · right;linarith [h.1]
  obtain ⟨J,K,m,h,cj,loc,f,rev,at0,_,E,_⟩:=FusionWronskianNormalized.normalized (rows r (by omega))
  obtain ⟨T,_,mt,ht,ct,lt,_,_,t0,_,_,Xi⟩:=FusionWronskianNormalized.normalized (rows (r+1) inside)
  have nT:T.eval (q*y)≠0 := fun e=> (by linarith [(lt _ ((mem_roots mt.ne_zero).mpr e)).1] : False)
  have id:=FusionPhysicalInteriorIdentity.wide_ratio src.monic src.degree src.origin src.reciprocal nq (by linarith)
    src.wronskian src.marks src.shell gap y (by linarith [hy.1]) (by simpa using (hy.2.trans (by linarith : (8:ℝ)≤R)))
    ok (by linarith) f at0 t0 nT
  let e:ℂ:= -K.eval y/(FusionPhysicalAnnulus.D L r q xs).eval y
  let t:ℂ:= FusionPhysicalShallowShift.Xi L q (q*y) (r+1:ℕ) xs T
  have eb:‖e‖≤5/4 := by
    have yreg:y∈closure (FusionAnnularUnits.annulus (1/R)) := by
      apply subset_closure
      simp only [FusionAnnularUnits.annulus,Set.mem_inter_iff,mem_ball,dist_zero_right,Set.mem_compl_iff,mem_closedBall,not_le]
      rw [one_div,inv_inv]
      exact ⟨by linarith [hy.2],by simpa only [←one_div] using (show 1/R<‖y‖ by linarith [hy.1])⟩
    have b:=E y yreg
    change ‖e-1‖≤4*(1/16:ℝ) at b
    have v:=norm_sub_norm_le e (1:ℂ)
    rw [norm_one] at v
    linarith
  have tb:‖t⁻¹‖≤3/2 := by
    have a:=Xi (q*y) (by simp only [mem_closedBall,dist_zero_right];linarith)
    rw [←FusionPhysicalInnerComparison.xi_eq L _ q _ xs T t0] at a
    change ‖t-1‖≤5*(1/16:ℝ) at a
    have l:=norm_sub_norm_le (1:ℂ) t
    rw [norm_sub_rev,norm_one] at l
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num;linarith
  have jb:=XXZ.StepElevenProduct.improved.ratio (y:=y) src nq large thin last active inside (by linarith [hy.2]) (by linarith [hy.1])
    m mt at0 rev cj ct h ht
  have ub:‖(U (r+1)).eval (q*y)‖≤21/20:=by
    have z:1/R≤1/32:=one_div_le_one_div_of_le (by norm_num) (by linarith)
    by_cases ev:Even (r+1)
    · simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one]
      exact (norm_add_le _ _).trans (by rw [norm_one];linarith)
    · simp [U,ev];norm_num
  have us:(U r).eval y≠0 := by
    by_cases ev:Even r
    · simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one]
      intro z
      have neg:=eq_neg_of_add_eq_zero_left z
      have n:=congrArg norm neg
      simp only [norm_neg,norm_one] at n
      rcases ok with v|v <;> linarith
    · simp [U,ev]
  change ‖_‖≤9*(13*‖y‖)^(H r xs) at jb
  have w:=XXZ.StepElevenWeight.prod_w nq bq cy r xs src.shell
  rw [id]
  change ‖_ * _ * (J0 J y*e/(J0 T (q*y)*t)*(_/(U r).eval y)*_)‖≤_
  rw [mul_div_mul_comm]
  generalize (xs.map fun a=>weight q y a.2 (a.1-((r:ℤ)-1)).toNat).prod=B at w ⊢
  rw [show (U r).eval y * M *
      (J0 J y/J0 T (q*y)*(e/t)*((U (r+1)).eval (q*y)/(U r).eval y)*B) =
        J0 J y/J0 T (q*y)*(e*t⁻¹)*(U (r+1)).eval (q*y)*M*B by
    simp only [div_eq_mul_inv]
    generalize (U r).eval y=v at us ⊢
    linear_combination (M*J0 J y*(J0 T (q*y))⁻¹*e*t⁻¹*(U (r+1)).eval (q*y)*B)*(mul_inv_cancel₀ us)]
  simp only [norm_mul]
  have f₁:=mul_le_mul eb tb (norm_nonneg _) (by norm_num)
  have f₂:=mul_le_mul jb f₁ (by positivity) (by positivity)
  have f₃:=mul_le_mul f₂ ub (norm_nonneg _) (by positivity)
  have f₄:=mul_le_mul f₃ bar (norm_nonneg _) (by positivity)
  apply (mul_le_mul f₄ w (norm_nonneg _) (by positivity)).trans
  let n:=H r xs
  have yp:0<‖y‖:=by linarith [hy.1]
  have eq:13*‖y‖*3*(9/‖y‖*‖q‖)=351*‖q‖:=by field_simp;ring
  calc
    _ ≤ 18*((13*‖y‖)^n*3^n*(9/‖y‖*‖q‖)^n) := by
      have w0:=pow_nonneg (show 0≤13*‖y‖*3*(9/‖y‖*‖q‖) by positivity) n
      simp only [mul_pow] at w0 ⊢
      dsimp [n] at *
      linarith only [w0]
    _ = 18*(351*‖q‖)^n := by rw [←mul_pow,←mul_pow,eq]
    _ ≤ 18^n*(351*‖q‖)^n := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤18) active) (by positivity)
    _ = _ := by rw [←mul_pow];congr 1;ring
/-- The ratio of two physical fusion rows throughout both test annuli. -/
theorem ratioNineEleven {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) {y:ℂ} (cy:Window y) :
    ‖W L q A r y/V L q A ((r:ℤ)+2) y‖≤(6318*‖q‖)^(H r xs) := by
  have lower : 1/2≤‖(U r).eval y‖ := by
    by_cases e:Even r
    · simp only [U,ite_eq_left e,eval_add,eval_X,eval_one]
      rcases cy with h|h
      · have a:=norm_sub_norm_le (1:ℂ) (-y)
        simp only [norm_one,norm_neg,sub_neg_eq_add,add_comm (1:ℂ)] at a
        linarith [h.2]
      · have a:=norm_sub_norm_le y (-1:ℂ)
        simp only [norm_neg,norm_one,sub_neg_eq_add] at a
        linarith [h.1]
    · simp [U,e]
      norm_num
  have unit: (U r).eval y≠0 := norm_pos_iff.mp (by linarith)
  have b:‖((U r).eval y)⁻¹‖≤2 := by
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num;linarith
  have n:3≤(3:ℝ)^(H r xs) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) active
  simpa [unit] using XXZ.FusionPhysicalEightCircles.bound_multiplierNineEleven src nq large thin last active inside cy ((U r).eval y)⁻¹ (b.trans (by linarith))
end XXZ.FusionPhysicalEightCircles
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalBandRatio
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalAnnulus (U edge selected idx ordinary_on_annulus)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalAngularInverse (logarithm)
open FusionPhysicalAngularDifference (frequency)
open FusionReciprocalRemainder (reciprocal)
open FusionAngularInverse (phase)
open FusionWidePhysical (V W)
open FusionPhysicalRowInduction (regular active_H)
open FusionPhysicalInteriorHoleLocation (displacement)
open FusionPhysicalQuarterComparison (regroup)
open FusionPhysicalPreviousLayer (reflected)
def Inner (y:ℂ) : Prop := 1/8≤‖y‖ ∧ ‖y‖≤1/4
def Outer (y:ℂ) : Prop := 4≤‖y‖ ∧ ‖y‖≤8

/-- Previously estimated interior term on the two fixed radial bands. -/
def InteriorBound (L j:ℕ) (q:ℂ) (A:ℂ[X]) (e:ℝ) : Prop :=
  ∀y:ℂ,Inner y ∨ Outer y → ‖W L q A j y/V L q A ((j:ℤ)+2) y‖≤e

private theorem reciprocal_inner {y:ℂ} (h:Inner y) : Outer y⁻¹ := by
  have p:0<‖y‖:=by linarith [h.1]
  unfold Outer
  rw [norm_inv]
  constructor
  · rw [le_inv_comm₀ (by norm_num) p];norm_num;exact h.2
  · rw [inv_le_comm₀ p (by norm_num)];norm_num;exact h.1

private theorem reciprocal_outer {y:ℂ} (h:Outer y) : Inner y⁻¹ := by
  have p:0<‖y‖:=by linarith [h.1]
  unfold Inner
  rw [norm_inv]
  constructor
  · rw [le_inv_comm₀ (by norm_num) p];norm_num;exact h.2
  · rw [inv_le_comm₀ p (by norm_num)];norm_num;exact h.1

private theorem neg_nonzero {L k:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (gap:2*‖q‖<1/8) (pk:0<k) (cy:Inner y) :
    V L q A (-(k:ℤ)) y≠0 := by
  have uq:‖q‖≤1:=by linarith
  have no:=ordinary_on_annulus (s:=1/8) nq uq gap src.monic src.marks src.shell k y cy.1
    (by norm_num;linarith [cy.2]) (Or.inl (by linarith [cy.2]))
  have a:=no.2 0 (by simp)
  have b:=no.2 1 (by simp)
  have bare:=no.1 0 (by simp)
  rw [show idx k 0=-(k:ℤ) by simp [idx]] at a bare
  rw [show idx k 1-1= -(k:ℤ)+1 by simp [idx];ring] at b
  have vac:q^(-(k:ℤ))*y-1≠0:=by
    intro bad
    rw [sub_eq_zero,zpow_neg,zpow_natCast,inv_mul_eq_one₀ (pow_ne_zero _ nq)] at bad
    have le:=pow_le_pow_of_le_one (norm_nonneg q) uq pk
    rw [pow_one] at le
    have eq:=congrArg norm bad
    rw [norm_pow] at eq
    linarith [cy.1]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ vac)) (mul_ne_zero (mul_ne_zero bare a) b)

private theorem unit_bound (b:ℂ) {e:ℝ} (le:‖b-1‖≤e) : ‖b‖≤1+e := by
  have diff:=norm_sub_norm_le b (1:ℂ)
  rw [norm_one] at diff
  linarith

/-- Division by the same nonzero W_k used in the lower bound. -/
theorem divide {v w n:ℂ} {E:ℝ} (lower:1/16≤‖w/v‖) (upper:‖w/n‖≤E) :
    ‖v/n‖≤16*E := by
  have pos:0<‖w/v‖:=by linarith
  have nz:=div_ne_zero_iff.mp (norm_pos_iff.mp pos)
  have eq:v/n=(w/n)/(w/v):=(div_div_div_cancel_left₀ _ _ nz.1).symm
  rw [eq,norm_div]
  calc
    _ ≤ E/(1/16) := div_le_div₀ ((norm_nonneg _).trans upper) upper (by norm_num) lower
    _ = 16*E := by ring
theorem innerNineEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (act:Active xs (j+2))
    (previous:InteriorBound L j q A (1/4)) (cy:Inner y) :
    1/8≤‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y‖ ∧
    ‖V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y‖≤2 := by
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have g8:8≤R^2:=by nlinarith [sq_nonneg (R-1)]
  have h:=mul_le_mul_of_nonneg_left g8 (norm_nonneg q)
  have gap:2*‖q‖<1/8:=by linarith
  have ny:y≠0:=norm_pos_iff.mp (by linarith [cy.1])
  have npos:=regular (j:=j+2) src nq (by linarith) gap cy.1 (by norm_num;linarith [cy.2]) (by linarith [cy.2])
  have nneg:=neg_nonzero (k:=j+2) src nq gap (by omega) cy
  push_cast at npos nneg
  obtain ⟨J,E,prior,_,pos⟩:=XXZ.FusionPhysicalInteriorHoleLocation.prior_dataEleven src nq large thin act
  have widey:‖y‖≤R/2:=by linarith [cy.2]
  have iy:‖y⁻¹‖≤R/2:=by linarith [(reciprocal_inner cy).2]
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin act (j+1) (by omega)
  have amp:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) row prior pos ny widey iy
  have dp:=displacement ny amp
  have maxF:‖phase (logarithm L (j+1) q xs J) y‖≤9/32:=by
    linarith [norm_sub_norm_le (phase (logarithm L (j+1) q xs J) y) y,cy.2]
  have smallF:‖frequency L j q xs J y‖≤8/25:=by
    have den:(B q j xs).coeff 0*(B q (j+2) xs).coeff 0=target q (j+1) xs:=by
      simp only [target,FusionPhysicalLayerZero.constant,B,edge,coeff_zero_eq_eval_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [show (j:ℤ)+2+1=(j:ℤ)+1+2 by ring]
    rw [frequency,norm_div,norm_pow,den]
    have m:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin small (j+1)
    have pw:=pow_le_pow_of_le_one (norm_nonneg (phase (logarithm L (j+1) q xs J) y)) (by linarith) pos
    rw [pow_one] at pw
    rw [div_le_iff₀ (by linarith [m.1])]
    linarith [m.1]
  let br (k:ℕ):=(B q k xs).eval y/(reciprocal (B q k xs)).eval y
  have bb (k:ℕ) : ‖br k‖≤1+(9*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^(H k xs):=
    unit_bound _ (XXZ.FusionPhysicalReciprocalRatio.bothNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) k y (Or.inl cy.2)).2
  have b0:‖br j‖≤17/16:=by
    have pw:=pow_le_pow_of_le_one (by positivity : 0≤9*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (by linarith) (active_H act)
    rw [pow_one] at pw
    linarith only [pw,bb j,small]
  have b2:‖br (j+2)‖≤2:=by
    linarith only [bb (j+2),pow_le_one₀ (by positivity : 0≤9*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (by linarith) (n:=H (j+2) xs)]
  have bound:‖V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y‖≤17/25:=by
    rw [XXZ.FusionPhysicalAngularDifference.phi_wideEleven src nq large thin prior pos ny widey iy,norm_mul,norm_mul,norm_neg]
    exact (mul_le_mul (mul_le_mul smallF b0 (norm_nonneg _) (by norm_num)) b2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨?_,bound.trans (by norm_num)⟩
  have prev:=previous y⁻¹ (Or.inr (reciprocal_inner cy))
  rw [←reflected nq ny src.reciprocal] at prev
  have est:=FusionWidePhysical.normalized_sum L j q y A npos
  push_cast at est
  rw [regroup _ _ _ nneg] at est
  have error:‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y-1‖≤17/20:=by
    rw [est,norm_mul]
    have z:=norm_add_le (1:ℂ) (W L q A j y/V L q A (-((j:ℤ)+2)) y)
    rw [norm_one] at z
    exact (mul_le_mul bound (show ‖1+W L q A j y/V L q A (-((j:ℤ)+2)) y‖≤5/4 by linarith)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have comp:=norm_sub_norm_le (1:ℂ) (W L q A (j+2) y/V L q A ((j:ℤ)+2) y)
  rw [norm_one,norm_sub_rev] at comp
  linarith
theorem outerNineEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (act:Active xs (j+2))
    (previous:InteriorBound L j q A (1/4)) (cy:Outer y) :
    1/16≤‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y‖ := by
  have iy:=reciprocal_outer cy
  obtain ⟨lo,up⟩:=XXZ.FusionPhysicalBandRatio.innerNineEleven src nq large thin small act previous iy
  have ny:y≠0:=norm_pos_iff.mp (by linarith [cy.1])
  have h:=mul_le_mul_of_nonneg_left (show 8≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/8:=by linarith
  have nn:=neg_nonzero (k:=j+2) src nq gap (by omega) iy
  push_cast at nn
  have fy:=FusionWidePhysical.flip L nq (inv_ne_zero ny) A src.reciprocal ((j:ℤ)+2)
  rw [inv_inv] at fy
  have wy:=FusionPhysicalAnnulus.reflected_W nq ny A src.reciprocal (j+2)
  have calc_eq:W L q A (j+2) y⁻¹/V L q A ((j:ℤ)+2) y⁻¹ =
      (W L q A (j+2) y/V L q A ((j:ℤ)+2) y)*
      (V L q A (-((j:ℤ)+2)) y⁻¹/V L q A ((j:ℤ)+2) y⁻¹) := by
    rw [wy,show V L q A ((j:ℤ)+2) y= -V L q A (-((j:ℤ)+2)) y⁻¹ by rw [fy,neg_neg]]
    rw [neg_div_neg_eq,div_mul_div_cancel₀ nn]
  rw [calc_eq,norm_mul] at lo
  have product:=mul_le_mul_of_nonneg_left up (norm_nonneg (W L q A (j+2) y/V L q A ((j:ℤ)+2) y))
  linarith
def constantNineEleven (_R:ℝ) (q:ℂ) := 6318*‖q‖
theorem small_constantNineEleven {q:ℂ} {R:ℝ} (_big:R=256) (sm:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) :
    XXZ.FusionPhysicalBandRatio.constantNineEleven R q≤1/4 := by
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have square:=(XXZ.FusionPhysicalLayerConstant.budget_leNineEleven XXZ.StepElevenProduct.improved R q).1
  change 594*13*‖q‖≤_ at square
  have qpos:0≤(40*256)*‖q‖:=by positivity
  have e2:=pow_le_pow_left₀ en (by linarith : XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1/192) 2
  unfold XXZ.FusionPhysicalBandRatio.constantNineEleven
  nlinarith only [qpos,square,e2]
/-- The previous interior bound is provided by the actual physical row. -/
theorem bandsNineEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (act:Active xs (j+2)) :
    (Inner y → 1/8≤‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y‖) ∧
    (Outer y → 1/16≤‖W L q A (j+2) y/V L q A ((j:ℤ)+2) y‖) := by
  have c:0≤XXZ.FusionPhysicalBandRatio.constantNineEleven R q:=by unfold XXZ.FusionPhysicalBandRatio.constantNineEleven;positivity
  have e:=XXZ.FusionPhysicalBandRatio.small_constantNineEleven large small
  have ord:=active_H act
  have pw:=pow_le_pow_of_le_one c (by linarith) ord
  rw [pow_one] at pw
  have prev:InteriorBound L j q A (1/4):=fun z hz=>
    (XXZ.FusionPhysicalEightCircles.ratioNineEleven src nq large thin act ord (by omega) hz).trans (pw.trans e)
  exact ⟨fun cy=>(XXZ.FusionPhysicalBandRatio.innerNineEleven src nq large thin small act prev cy).1,XXZ.FusionPhysicalBandRatio.outerNineEleven src nq large thin small act prev⟩
theorem adjacentNineEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (hy:Inner y ∨ Outer y) :
    ‖V L q A ((j:ℤ)+2) y/V L q A ((j:ℤ)+4) y‖≤16*(XXZ.FusionPhysicalBandRatio.constantNineEleven R q)^(H (j+2) xs) := by
  have act:Active xs (j+2):=by
    obtain ⟨z,mem,dz⟩:=later
    exact ⟨z,mem,by omega⟩
  have lower:=XXZ.FusionPhysicalBandRatio.bandsNineEleven src nq large thin small act (y:=y)
  have upper:=XXZ.FusionPhysicalEightCircles.ratioNineEleven (r:=j+2) src nq large thin later
    (FusionPhysicalPreviousLayer.occupied_H later) (by omega) hy
  rw [show ((j+2:ℕ):ℤ)+2=(j:ℤ)+4 by omega] at upper
  apply divide _ upper
  rcases hy with hi|ho
  · exact le_trans (by norm_num) (lower.1 hi)
  · exact lower.2 ho
end XXZ.FusionPhysicalBandRatio
end

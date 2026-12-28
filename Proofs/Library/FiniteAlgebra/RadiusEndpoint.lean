import XXZ.PhaseThreeRadiusTerminal
/-! Bounds at the two endpoints. Ported from ../lean/XXZ/ (4.19),
    StepElevenEndpoint lines 52–246, StepElevenRowsBound lines 4–301,
    and the elementary modulus estimate from FusionPhysicalMarkedGrid. -/
noncomputable section
open Polynomial
namespace XXZ.StepElevenEndpoint

/-- The remainder is quadratic in e^h.  Away from the selected roots we can
divide it by B before taking a norm.  This keeps the first-order constant
in the even row independent of the degree of B. -/
private theorem rem_est {l h:ℕ} {e:ℝ} (en:0≤e) (es:744*e≤1) (le:2*l≤h)
    {r b:ℂ} (rb:‖r‖≤8^l*(e^h)^2) (bb:(1/4:ℝ)^l≤‖b‖) :
    ‖r/b‖≤(e/100)^h:=by
  rw [norm_div,div_le_iff₀ (by exact lt_of_lt_of_le (by positivity) bb)]
  apply rb.trans (le_trans _ (mul_le_mul_of_nonneg_left bb (by positivity)))
  have v:(32:ℝ)^l≤6^h:=by
    calc
      _≤((6:ℝ)^2)^l:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _≤6^h:=by rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) le
  have w:=mul_le_mul_of_nonneg_right v (sq_nonneg (e^h))
  rw [show (e^h)^2=(e^2)^h by ring,←mul_pow (6:ℝ)] at w
  have x:=w.trans (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right es en] : 6*e^2≤e/100) h)
  have eq:8^l*(e^h)^2=32^l*(e^2)^h*(1/4:ℝ)^l:=by
    rw [mul_right_comm,←mul_pow];norm_num;ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right x (by positivity)

private theorem assemble {u p w:ℂ} {h:ℕ} {e:ℝ}
    (en:0≤e) (es:744*e≤1) (hp:2≤h)
    (ub:‖u‖≤5) (pb:‖u*(p-1)‖≤(102/100)*(((7/4:ℝ)*e)^h+(e/100)^h))
    (wb:‖w‖≤(e^2)^h) :
    ‖u*(p*(1+w)-1)‖≤(2*e)^h := by
  have s:(102/100)*(((7/4:ℝ)*e)^h+(e/100)^h) ≤ ((9/5:ℝ)*e)^h := by
    have aux (x:ℝ) (hx:0≤x) (le:x≤1) : x^h≤x:=by
      simpa using pow_le_pow_of_le_one hx le (show 1≤h by omega)
    have a:=mul_le_mul_of_nonneg_right (aux (35/36) (by norm_num) (by norm_num)) (pow_nonneg (show 0≤(9/5:ℝ)*e by positivity) h)
    have b:=mul_le_mul_of_nonneg_right (aux (1/180) (by norm_num) (by norm_num)) (pow_nonneg (show 0≤(9/5:ℝ)*e by positivity) h)
    rw [←mul_pow,show (35/36:ℝ)*(9/5*e)=7/4*e by ring] at a
    rw [←mul_pow,show (1/180:ℝ)*(9/5*e)=e/100 by ring] at b
    linarith [pow_nonneg (show 0≤(9/5:ℝ)*e by positivity) h]
  have up:‖u*p‖≤6:=by
    have x:=norm_add_le (u*(p-1)) u
    rw [show u*(p-1)+u=u*p by ring] at x
    linarith [pow_le_one₀ (by positivity : 0≤(9/5:ℝ)*e) (by linarith) (n:=h)]
  rw [show u*(p*(1+w)-1)=u*(p-1)+(u*p)*w by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul (u*p) w]
  apply (add_le_add (pb.trans s) (mul_le_mul up wb (norm_nonneg _) (by norm_num))).trans
  have aux (x:ℝ) (hx:0≤x) (le:x≤1) : x^h≤x^2:=pow_le_pow_of_le_one hx le hp
  have a:=mul_le_mul_of_nonneg_right (aux (9/10) (by norm_num) (by norm_num)) (pow_nonneg (show 0≤2*e by positivity) h)
  have b:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤e/2) (by linarith : e/2≤1/100) h |>.trans
    (aux _ (by norm_num) (by norm_num))) (pow_nonneg (show 0≤2*e by positivity) h)
  rw [←mul_pow,show (9/10:ℝ)*(2*e)=9/5*e by ring] at a
  rw [←mul_pow,show e/2*(2*e)=e^2 by ring] at b
  linarith [pow_nonneg (show 0≤2*e by positivity) h]

open FusionPhysicalAdjacentTelescope (marked B marked_layer marked_monic)
open FusionReciprocalRemainder (reciprocal layer RemainderRow)
open FusionPhysicalAnnulus (selected edge U)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalLayerConstant (etaNineEleven)
open FusionPhysicalShallowShift (Layers)
open FusionAnnularRemainder (OnBoundary)
open FusionPhysicalReciprocalRootDisk (twice_length)
open FusionPhysicalAdjacentTelescope (degree_marked eval_marked)
open FusionPhysicalTerminalRelation (reciprocal_one)
open FusionPhysicalReciprocalRootDisk (rem_bound)
open FusionPhysicalReciprocalRatio (lower)
open FusionPhysicalPreviousLayer (bare_bounds)

def loss (e:ℝ) (h:ℕ) : ℝ := if h=1 then 5*e^2 else (2*e)^h

set_option maxHeartbeats 1600000 in
theorem boundary (budget11 : XXZ.StepElevenProduct.Estimate) {L r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*etaNineEleven budget11 R q≤1) (active:1≤H r xs)
    {z:ℂ} (cy:OnBoundary z) {w:ℂ} (wb:‖w‖≤(etaNineEleven budget11 R q^2)^(H r xs)) :
    let b:=B q r xs
    let u:=(U r).eval z
    ‖u*((reciprocal b).eval z/b.eval z*(1+w)-1)‖≤loss (etaNineEleven budget11 R q) (H r xs) ∧
      ‖u*(b.eval z/(reciprocal b).eval z*(1+w)-1)‖≤loss (etaNineEleven budget11 R q) (H r xs) := by
  have kpositive11:=budget11.positive
  let zs:=selected q (edge r) xs
  let b:=marked zs
  let rem:=(U r*reciprocal b) %ₘ b
  let e:=etaNineEleven budget11 R q
  let h:=H r xs
  let u:=(U r).eval z
  change ‖u*((reciprocal b).eval z/b.eval z*(1+w)-1)‖≤loss e h ∧
      ‖u*(b.eval z/(reciprocal b).eval z*(1+w)-1)‖≤loss e h
  have pos:0≤e:=Real.sqrt_nonneg _
  have es:744*e≤1:=small
  have hp:1≤h:=active
  have ub:‖u‖≤5:=(bare_bounds r cy).2
  have hz:‖z‖≤4:=by rcases cy with c|c <;> linarith
  have side:‖z‖≤1/4 ∨ ‖z‖=4:=cy.imp (fun v=>v.le) id
  by_cases nil:zs=[]
  · have b1:b=1:=by simp [b,marked,nil]
    have rev1:reciprocal b=1:=by rw [b1,reciprocal_one]
    have v:5*(e^2)^h≤loss e h:=by
      unfold loss
      split
      · rename_i hh;rw [hh,pow_one]
      · rename_i hh
        have hh':2≤h:=by omega
        have w:5*e^h≤1:=by
          have l:=pow_le_pow_of_le_one pos (by linarith) hp
          rw [pow_one] at l;linarith
        rw [show (e^2)^h=e^h*e^h by ring,mul_pow,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (w.trans (one_le_pow₀ (by norm_num))) (by positivity)
    rw [rev1,b1,eval_one,div_self one_ne_zero,one_mul,add_sub_cancel_left,norm_mul]
    exact and_self_iff.mpr ((mul_le_mul ub wb (norm_nonneg _) (by norm_num)).trans v)
  have count:2*zs.length≤h:=twice_length q r xs
  have len:=List.length_pos_of_ne_nil nil
  have hp2:2≤h:=by omega
  rw [loss,ite_eq_right (by omega:h≠1)]
  obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil _ nil
  obtain ⟨a,ha,_⟩:=List.mem_map.mp hx
  have layeridx:a.1=edge r:=by simpa using (List.mem_filter.mp ha).2
  have last:Active xs (r+2):=⟨a,(List.mem_filter.mp ha).1,by unfold edge at layeridx;push_cast;omega⟩
  have e2:=(XXZ.FusionPhysicalLayerConstant.budget_leNineEleven budget11 R q).1
  have sh (u:ℂ) (hu:u∈zs) := FusionPhysicalFirstUniform.middle_bound src.shell (edge r) u hu
  have nz:∀u∈zs,u≠0:=fun u hu=>norm_pos_iff.mp (by linarith [(sh u hu).1])
  have mb:b.Monic:=marked_monic _
  have neq:b≠1:=by
    intro eq
    have n:b.natDegree=zs.length:=degree_marked _
    rw [eq,natDegree_one] at n;omega
  have rd:rem.natDegree<zs.length := by
    simpa only [rem,b,degree_marked] using natDegree_modByMonic_lt (U r*reciprocal b) mb neq
  have coeff (i:ℕ):‖rem.coeff i‖≤(e^h)^2 := by
    have c:=XXZ.FusionPhysicalAdjacentTelescope.physical_coefficientsNineEleven budget11 src nq large thin last active (by omega:r+1≤r+2) i
    change ‖rem.coeff i‖≤25^zs.length*(18*(27*budget11.k*‖q‖)^h) at c
    apply c.trans
    calc
      _≤22^h*(27*budget11.k*‖q‖)^h := XXZ.StepTenProduct.coeff_boundEleven (FusionPhysicalReciprocalRootDisk.twice_length q r xs) (by omega) (by positivity)
      _≤(e^h)^2 := by
          rw [←mul_pow,←pow_mul,Nat.mul_comm h 2,pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by change _≤(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2;linarith only [e2]) _
  have low:(1/4:ℝ)^zs.length≤‖b.eval z‖:=lower zs sh side
  have nzb:b.eval z≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity) low)
  have raw:=rem_est pos es count (rem_bound rd (sq_nonneg (e^h)) coeff hz) low
  have uplus:‖u*((reciprocal b).eval z/b.eval z-1)‖≤((7/4:ℝ)*e)^h+(e/100)^h:=by
    by_cases parity:Even r
    · obtain ⟨t,row⟩:=FusionPhysicalAdjacentTelescope.even_remainder zs nil nz
      have rrow:RemainderRow b rem t := by simpa [rem,b,U,parity] using row
      have hrow: RemainderRow (layer zs.get) rem t := marked_layer zs ▸ rrow
      have slope:=FusionReciprocalRemainder.slope_bound (x:=zs.get)
        (fun i=>(sh _ (List.get_mem _ i)).1) (fun i=>(sh _ (List.get_mem _ i)).2) hrow (coeff 0) (coeff 1)
      have pw:(8:ℝ)^zs.length≤(3^zs.length)^2:=by rw [←pow_mul,Nat.mul_comm zs.length 2,pow_mul];gcongr;norm_num
      have s:=slope.trans (mul_le_mul_of_nonneg_right pw (sq_nonneg _))
      rw [←mul_pow] at s
      have st:‖t-1‖≤3^zs.length*e^h:=by nlinarith [norm_nonneg (t-1),show 0≤3^zs.length*e^h by positivity]
      have eq:=congrArg (Polynomial.eval z) rrow.1
      simp only [eval_mul,eval_add,eval_C,eval_X,eval_one] at eq
      have alg:u*((reciprocal b).eval z/b.eval z-1)=(t-1)+rem.eval z/b.eval z:=by
        simp only [u,U,ite_eq_left parity,eval_add,eval_X,eval_one]
        field_simp [nzb]
        linear_combination eq
      have p:(3:ℝ)^zs.length≤(7/4:ℝ)^h:=by
        calc
          _≤((7/4:ℝ)^2)^zs.length:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _≤(7/4:ℝ)^h:=by rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) count
      rw [alg,mul_pow]
      exact (norm_add_le ..).trans (add_le_add (st.trans (mul_le_mul_of_nonneg_right p (by positivity))) raw)
    · have re:rem=reciprocal b-b:=by
        simpa [rem,b,U,parity] using FusionPhysicalLayerConstant.odd_remainder zs nz
      have alg:u*((reciprocal b).eval z/b.eval z-1)=rem.eval z/b.eval z:=by
        simp only [u,U,ite_eq_right parity,eval_one,re,eval_sub]
        field_simp [nzb]
      rw [alg]
      exact raw.trans (le_add_of_nonneg_left (by positivity))
  have pv:‖b.eval z/(reciprocal b).eval z-1‖≤(9*e)^h:=
    (FusionPhysicalReciprocalRatio.bothNineEleven budget11 src nq large thin (by linarith) r z side).2
  have px:=pow_le_pow_of_le_one (show 0≤9*e by positivity) (by linarith) hp
  rw [pow_one] at px
  have nzr:(reciprocal b).eval z≠0:=by intro h;rw [h,div_zero,zero_sub,norm_neg,norm_one] at pv;linarith
  constructor
  · apply assemble pos es hp2 ub _ wb
    exact uplus.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · apply assemble pos es hp2 ub _ wb
    have v:=norm_sub_norm_le (b.eval z/(reciprocal b).eval z) (1:ℂ)
    rw [norm_one] at v
    rw [show u*(b.eval z/(reciprocal b).eval z-1)=
      -(b.eval z/(reciprocal b).eval z)*(u*((reciprocal b).eval z/b.eval z-1)) by field_simp [nzb,nzr];ring,
      norm_mul,norm_neg]
    exact mul_le_mul (by linarith) uplus (norm_nonneg _) (by norm_num)

theorem loss_small {e:ℝ} (en:0≤e) (es:744*e≤1) {h:ℕ} (hp:1≤h) : loss e h≤5*e^2:=by
  unfold loss
  split
  · exact le_rfl
  · rename_i h1
    have a:=pow_le_pow_of_le_one (show 0≤2*e by positivity) (by linarith) (show 2≤h by omega)
    nlinarith

end XXZ.StepElevenEndpoint
end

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
open FusionPhysicalRowInduction (active_H)
theorem interior_of_occupiedNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (active:Active xs (j+1)) {y:ℂ} (cy:OnBoundary y) :
    ‖W L q A j y/V L q A (-((j:ℤ)+2)) y‖≤((XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2/1)^(H j xs) := by
  have kpositive11:=budget11.positive
  have ny:y≠0:=norm_pos_iff.mp (by rcases cy with h|h <;> linarith)
  have cy':=inv_circle cy
  have h:=occupied_H active
  have lo:3/4≤‖(U j).eval y⁻¹‖:=(bare_bounds j cy').1
  have nz: (U j).eval y⁻¹≠0:=norm_pos_iff.mp (by linarith)
  have bar:‖((U j).eval y⁻¹)⁻¹‖≤(3:ℝ)^(H j xs):=by
    rw [norm_inv,←one_div]
    apply (show 1/‖(U j).eval y⁻¹‖≤3 by rw [div_le_iff₀ (by linarith)];linarith).trans
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) h
  have bound:=XXZ.FusionPhysicalFixedCircles.bound_multiplierNineEleven budget11 src nq large thin active h
    (le_refl (j+1)) cy' _ bar
  rw [mul_inv_cancel₀ nz,one_mul] at bound
  rw [reflected nq ny src.reciprocal]
  apply bound.trans
  have z:(18:ℝ)≤18^(H j xs):=by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤18) h
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0≤(27*budget11.k*‖q‖)^(H j xs))).trans
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [(XXZ.FusionPhysicalLayerConstant.budget_leNineEleven budget11 R q).1,mul_nonneg kpositive11.le (norm_nonneg q)]) _
theorem interiorNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (active:Active xs (j+2)) {y:ℂ} (cy:OnBoundary y) :
    ‖W L q A j y/V L q A (-((j:ℤ)+2)) y‖≤((XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2/1)^(H j xs) := by
  have kpositive11:=budget11.positive
  apply XXZ.FusionPhysicalPreviousLayer.interior_of_occupiedNineEleven budget11 src nq large thin _ cy
  obtain ⟨a,ha,ord⟩:=active
  exact ⟨a,ha,by omega⟩
theorem fixedNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (active:Active xs (j+2)) {y:ℂ} (cy:OnBoundary y) :
    ‖factor L j q A xs y-1‖≤(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H j xs) := by
  have kpositive11:=budget11.positive
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q
  let h:=H j xs
  let p:=(B q j xs).eval y/(reciprocal (B q j xs)).eval y
  let w:=W L q A j y/V L q A (-((j:ℤ)+2)) y
  have ep:0≤e:=Real.sqrt_nonneg _
  have es:9*e≤1:=small
  have hpos:1≤h:=active_H active
  have pb:‖p-1‖≤(9*e)^h:=(XXZ.FusionPhysicalReciprocalRatio.bothNineEleven budget11 src nq large thin (by linarith)
    j y (cy.imp (fun v=>v.le) id)).2
  have wb:‖w‖≤e^h:=(XXZ.FusionPhysicalPreviousLayer.interiorNineEleven budget11 src nq large thin active cy).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg ep (sub_nonneg.mpr es)]) _)
  have one:‖p‖≤2:=by
    have d:=norm_sub_norm_le p (1:ℂ)
    rw [norm_one] at d
    linarith [pow_le_one₀ (by positivity : 0≤9*e) es (n:=h)]
  change ‖p*(1+w)-1‖≤(11*e)^h
  rw [show p*(1+w)-1=(p-1)+p*w by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have b:=add_le_add pb (mul_le_mul one wb (norm_nonneg _) (by norm_num))
  apply b.trans
  rw [mul_pow,mul_pow,←add_mul]
  exact mul_le_mul_of_nonneg_right (power_sum hpos) (pow_nonneg ep _)
end XXZ.FusionPhysicalPreviousLayer
end
noncomputable section
open Polynomial Set Metric
namespace XXZ.FusionPhysicalPositiveEndpoint
open FusionPhysicalAnnulus (U Ordinary edge idx)
open FusionPhysicalAdjacentTelescope (B)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionAnnularRemainder (OnBoundary annulus)
open FusionWidePhysical (W V)
open FusionPhysicalAdjacentTelescope (top bot plus origin safe boundary_range)
open FusionWronskianNormalized (quotient_regular)
open FusionPhysicalPreviousLayer (inv_circle bare_bounds reflected power_sum scalar_div)
open FusionAnnularRemainder (boundary)
open FusionPhysicalRowInduction (active_H)
open Filter
open FusionPhysicalAnnulus (shiftP normConstant pairs tails selected N D)
open FusionPhysicalAnnulus (ev_ordinary)
theorem fixed_of_occupiedNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (small:9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1)
    (active:Active xs (j+1)) (cy:OnBoundary y) :
    ‖factor L j q xs A y-1‖≤(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H j xs) := by
  have kpositive11:=budget11.positive
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q
  let p:=(reciprocal (B q j xs)).eval y/(B q j xs).eval y
  let w:=W L q A j y/V L q A ((j:ℤ)+2) y
  have en:0≤e:=Real.sqrt_nonneg _
  have ep:9*e≤1:=small
  have act:1≤H j xs:=FusionPhysicalPreviousLayer.occupied_H active
  have pb:‖p-1‖≤(9*e)^(H j xs):=(XXZ.FusionPhysicalReciprocalRatio.bothNineEleven budget11 src nq large thin (by linarith) j y
    (cy.imp (fun v=>v.le) id)).1
  have ny:y≠0:=norm_pos_iff.mp (by rcases cy with h|h <;> linarith)
  have wb:=XXZ.FusionPhysicalPreviousLayer.interior_of_occupiedNineEleven budget11 src nq large thin active (inv_circle cy)
  rw [reflected nq (inv_ne_zero ny) src.reciprocal,inv_inv] at wb
  have wsmall:‖w‖≤e^(H j xs):=wb.trans (pow_le_pow_left₀ (by positivity)
    (by change e^2/1≤e; nlinarith [mul_nonneg en (sub_nonneg.mpr ep)]) _)
  have one:‖p‖≤2:=by
    have t:=norm_sub_norm_le p (1:ℂ)
    rw [norm_one] at t
    linarith [pow_le_one₀ (by positivity : 0≤9*e) ep (n:=H j xs)]
  change ‖p*(1+w)-1‖≤(11*e)^(H j xs)
  rw [show p*(1+w)-1=(p-1)+p*w by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  apply (add_le_add pb (mul_le_mul one wsmall (norm_nonneg _) (by norm_num))).trans
  rw [mul_pow,mul_pow,←add_mul]
  exact mul_le_mul_of_nonneg_right (power_sum act) (pow_nonneg en _)
theorem uniformSharp (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1)
    (active:Active xs (j+1)) {y:ℂ} (hy:y∈closure annulus) :
    ‖G L j q xs A P y-(U j).eval y‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (H j xs) := by
  have kpositive11:=budget11.positive
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    ((XXZ.FusionPhysicalPositiveEndpoint.regularEleven src nq large thin).sub (U j).differentiable.diffContOnCl) _ hy
  intro z hz
  have cy:=boundary hz
  change ‖G L j q xs A P z-(U j).eval z‖≤_
  rw [XXZ.FusionPhysicalPositiveEndpoint.on_boundaryEleven src nq large thin cy,←mul_sub_one,norm_mul]
  have ny:z≠0:=norm_pos_iff.mp (by rcases cy with h|h <;> linarith)
  have wb:=XXZ.FusionPhysicalPreviousLayer.interior_of_occupiedNineEleven budget11 src nq large thin active (inv_circle cy)
  rw [reflected nq (inv_ne_zero ny) src.reciprocal,inv_inv,div_one] at wb
  rw [←norm_mul]
  exact (StepElevenEndpoint.boundary budget11 src nq large thin small (FusionPhysicalPreviousLayer.occupied_H active) cy wb).1
theorem uniform_of_occupiedNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (small:9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1)
    (active:Active xs (j+1)) {y:ℂ} (hy:y∈closure annulus) :
    ‖G L j q xs A P y-(U j).eval y‖≤5*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H j xs) := by
  have kpositive11:=budget11.positive
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    ((XXZ.FusionPhysicalPositiveEndpoint.regularEleven src nq large thin).sub (U j).differentiable.diffContOnCl) _ hy
  intro z hz
  have cy:=boundary hz
  change ‖G L j q xs A P z-(U j).eval z‖≤_
  rw [XXZ.FusionPhysicalPositiveEndpoint.on_boundaryEleven src nq large thin cy,←mul_sub_one,norm_mul]
  exact mul_le_mul (bare_bounds j cy).2 (XXZ.FusionPhysicalPositiveEndpoint.fixed_of_occupiedNineEleven budget11 src nq large thin small active cy) (norm_nonneg _) (by norm_num)
end XXZ.FusionPhysicalPositiveEndpoint
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalMarkedGrid
open FusionPhysicalAnnulus FusionPhysicalShallowShift FusionPhysicalAdjacentTelescope
open FusionPhysicalRowInduction FusionPhysicalLayerZero FusionPhysicalAngularInverse
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (Shell phase)
open FusionPhysicalAdjacentTelescope (eval_marked)
private theorem modulus {z:ℂ} (nz:z≠0) (err:‖z-z⁻¹‖≤1/16) :
    15/16≤‖z‖ ∧ ‖z‖≤17/16 := by
  have a:=norm_sub_norm_le z z⁻¹
  have b:=norm_sub_norm_le z⁻¹ z
  rw [norm_inv] at a b
  rw [norm_sub_rev] at b
  have p:=norm_pos_iff.mpr nz
  by_cases h:‖z‖≤1
  · have m:1≤‖z‖⁻¹ := (one_le_inv₀ p).mpr h
    constructor <;> linarith
  · have m:‖z‖⁻¹≤1 := (inv_le_one₀ p).mpr (by linarith)
    constructor <;> linarith
theorem layerNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (f:ℕ) :
    15/16≤‖constant q f xs‖ ∧ ‖constant q f xs‖≤17/16 := by
  have kpositive11:=budget11.positive
  cases f with
  | zero =>
    have sq:1<R^2:=by nlinarith [sq_nonneg (R-1)]
    have sm:‖q‖<1/4 := by nlinarith [mul_pos (norm_pos_iff.mpr nq) (sub_pos.mpr sq)]
    rw [Nat.cast_zero,at_origin src nq sm,norm_one]
    norm_num
  | succ r =>
    apply modulus (nonzero src _)
    simpa only [Nat.cast_succ,constant,←coeff_zero_eq_eval_zero,B,edge] using
      XXZ.FusionPhysicalLayerConstant.sixteenthNineEleven budget11 src nq large thin small r
theorem target_modulusNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (r:ℕ) :
    225/256 ≤ ‖target q r xs‖ ∧ ‖target q r xs‖ ≤ 289/256 := by
  have kpositive11:=budget11.positive
  have a:=XXZ.FusionPhysicalMarkedGrid.layerNineEleven budget11 src nq large thin small r
  have b:=XXZ.FusionPhysicalMarkedGrid.layerNineEleven budget11 src nq large thin small (r+2)
  push_cast at b
  rw [target,norm_mul]
  constructor
  · calc
      _ = (15/16:ℝ)*(15/16) := by norm_num
      _ ≤ _ := mul_le_mul a.1 b.1 (by norm_num) (norm_nonneg _)
  · calc
      _ ≤ (17/16:ℝ)*(17/16) := mul_le_mul a.2 b.2 (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
end XXZ.FusionPhysicalMarkedGrid
end
noncomputable section
open Polynomial Set Metric Filter
open scoped Topology
namespace XXZ.FusionPhysicalAngularDifference
open FusionPhysicalAnnulus
open FusionPhysicalAdjacentTelescope (marked B)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalShallowShift (Layers)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalAngularInverse (Angular logarithm middleRoots)
open FusionAngularInverse (phase Shell)
open FusionPhysicalSmallerEndpoint (d)
open FusionWidePhysical (V W)
open FusionPhysicalPositiveEndpoint (G)
open FusionWideEndpoint (shellFactor)
open FusionPhysicalAdjacentTelescope (boundary_range rev_linear eval_marked origin plus)
open FusionWronskianNormalized (rev_eval)
open FusionPhysicalRowComparison (lin_eval)
open FusionPhysicalPreviousLayer (inv_circle bare_bounds reflected reciprocal_flip regular_inverse)
open FusionAnnularRemainder (boundary)
open FusionPhysicalAnnulus (ev_ordinary)
open FusionPhysicalRowInduction (active_H)
theorem negativeSharp (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (active:FusionPhysicalRowInduction.Active xs (j+2))
    {y:ℂ} (hy:y∈closure FusionAnnularRemainder.annulus) :
    ‖negative L j q xs A P y-(U (j+2)).eval y‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (FusionPhysicalInteriorDegrees.H j xs) := by
  have kpositive11:=budget11.positive
  have scale:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    ((XXZ.FusionPhysicalAngularDifference.negative_regularEleven src nq large thin).sub (U (j+2)).differentiable.diffContOnCl) _ hy
  intro z hz
  have cy:=boundary hz
  have invcy:=inv_circle cy
  have bounds:=boundary_range cy
  have ib:=boundary_range invcy
  have oi (k:ℕ):=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell k z⁻¹ ib.1
    (by norm_num;simpa only [norm_inv] using ib.2.1) ib.2.2
  change ‖negative L j q xs A P z-(U (j+2)).eval z‖≤_
  rw [XXZ.FusionPhysicalAngularDifference.neg_ordinaryEleven src nq large thin bounds.1 bounds.2.1 (oi _) (oi _),←mul_sub_one,norm_mul]
  have wb:=XXZ.FusionPhysicalPreviousLayer.interiorNineEleven budget11 src nq large thin active cy
  rw [div_one] at wb
  rw [←norm_mul]
  have same:U (j+2)=U j:=by simp [U,Nat.even_add]
  rw [same]
  exact (StepElevenEndpoint.boundary budget11 src nq large thin small (active_H active) cy wb).2
theorem endsSharp (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (last:FusionPhysicalRowInduction.Active xs (j+3))
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    ‖G L (j+2) q xs A P y-(U (j+2)).eval y‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (FusionPhysicalInteriorDegrees.H (j+2) xs) ∧
    ‖negative L j q xs A P y-(U (j+2)).eval y‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) (FusionPhysicalInteriorDegrees.H j xs) := by
  have kpositive11:=budget11.positive
  have active:FusionPhysicalRowInduction.Active xs (j+2):=by
    obtain ⟨a,ha,h⟩:=last
    exact ⟨a,ha,by omega⟩
  exact ⟨XXZ.FusionPhysicalPositiveEndpoint.uniformSharp budget11 src nq large thin small last (in_closure lo hi),
    XXZ.FusionPhysicalAngularDifference.negativeSharp budget11 src nq large thin small active (in_closure lo hi)⟩
theorem negative_uniformNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (active:FusionPhysicalRowInduction.Active xs (j+2))
    {y:ℂ} (hy:y∈closure FusionAnnularRemainder.annulus) :
    ‖negative L j q xs A P y-(U (j+2)).eval y‖≤5*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(FusionPhysicalInteriorDegrees.H j xs) := by
  have kpositive11:=budget11.positive
  have scale:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    ((XXZ.FusionPhysicalAngularDifference.negative_regularEleven src nq large thin).sub (U (j+2)).differentiable.diffContOnCl) _ hy
  intro z hz
  have cy:=boundary hz
  have invcy:=inv_circle cy
  have bounds:=boundary_range cy
  have ib:=boundary_range invcy
  have oi (k:ℕ):=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell k z⁻¹ ib.1
    (by norm_num;simpa only [norm_inv] using ib.2.1) ib.2.2
  change ‖negative L j q xs A P z-(U (j+2)).eval z‖≤_
  rw [XXZ.FusionPhysicalAngularDifference.neg_ordinaryEleven src nq large thin bounds.1 bounds.2.1 (oi _) (oi _),←mul_sub_one,norm_mul]
  exact mul_le_mul (bare_bounds (j+2) cy).2
    (XXZ.FusionPhysicalPreviousLayer.fixedNineEleven budget11 src nq large thin small active cy) (norm_nonneg _) (by norm_num)
theorem ends_closeNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (last:FusionPhysicalRowInduction.Active xs (j+3))
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    ‖G L (j+2) q xs A P y-(U (j+2)).eval y‖≤5*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(FusionPhysicalInteriorDegrees.H (j+2) xs) ∧
    ‖negative L j q xs A P y-(U (j+2)).eval y‖≤5*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(FusionPhysicalInteriorDegrees.H j xs) := by
  have kpositive11:=budget11.positive
  have active:FusionPhysicalRowInduction.Active xs (j+2):=by
    obtain ⟨a,ha,h⟩:=last
    exact ⟨a,ha,by omega⟩
  exact ⟨XXZ.FusionPhysicalPositiveEndpoint.uniform_of_occupiedNineEleven budget11 src nq large thin small last (in_closure lo hi),
    XXZ.FusionPhysicalAngularDifference.negative_uniformNineEleven budget11 src nq large thin small active (in_closure lo hi)⟩
end XXZ.FusionPhysicalAngularDifference
end

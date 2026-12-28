import XXZ.PhaseThreeRadiusAdjacent
/-! From ../lean/XXZ/ (4.19): FusionReciprocalConstant through coefficient,
    FusionPhysicalLayerConstant through empty, and the layer constant
    and disk estimates of StepElevenFactorsBound. The remainder and marked
    polynomial bounds are from FusionPhysicalReciprocalRootDisk. -/
noncomputable section
open Complex Polynomial Set
namespace XXZ.FusionReciprocalConstant
open FusionReciprocalRemainder
private theorem product_norm {p : ℂ} (hp : p≠0) :
    ‖p‖*‖p-p⁻¹‖=‖p-1‖*‖p+1‖ := by
  rw [←norm_mul,←norm_mul]
  congr 1
  field_simp [hp];ring

private theorem shiftPlus (p : ℂ) : ‖p+1‖^2=‖p‖^2+1+2*p.re := by
  simp [Complex.sq_norm,normSq_add]

private theorem shiftMinus (p : ℂ) : ‖p-1‖^2=‖p‖^2+1-2*p.re := by
  simp [Complex.sq_norm,normSq_sub]

theorem positive_branch {p : ℂ} (nz : p≠0) (positive : 0≤p.re) :
    ‖p-1‖≤‖p-p⁻¹‖ := by
  have scale : ‖p‖≤‖p+1‖ := by nlinarith [shiftPlus p,norm_nonneg (p+1),norm_nonneg p]
  have h := mul_le_mul_of_nonneg_left scale (norm_nonneg (p-1))
  rw [←product_norm nz,mul_comm (‖p-1‖)] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr nz)

private theorem cut {p : ℂ} (nz : p≠0) (zero : p.re=0) : 2≤‖p-p⁻¹‖ := by
  have a:=shiftPlus p
  have b:=shiftMinus p
  rw [zero] at a b
  have eq : ‖p+1‖=‖p-1‖ := by nlinarith [norm_nonneg (p+1),norm_nonneg (p-1)]
  have product := product_norm nz
  rw [eq,←sq] at product
  have pos := norm_pos_iff.mpr nz
  by_contra! bad
  nlinarith [mul_lt_mul_of_pos_left bad pos,sq_nonneg (‖p‖-1)]

/-- The sign chosen once on a connected sheet costs no further power
of the reciprocal error, including along complex parameter loops. -/
theorem connected_sign {X : Type*} [TopologicalSpace X] {S : Set X} (conn : IsPreconnected S)
    (p : X→ℂ) (cont : ContinuousOn p S) (nz : ∀ x∈S, p x≠0)
    (gap : ∀ x∈S, ‖p x-(p x)⁻¹‖<2)
    {a : X} (ha : a∈S) (anchor : 0<(p a).re) :
    ∀ x∈S, 0<(p x).re ∧ ‖p x-1‖≤‖p x-(p x)⁻¹‖ := by
  intro x hx
  have pos : 0<(p x).re := by
    by_contra! bad
    have c : ContinuousOn (fun x => (p x).re) S := continuous_re.comp_continuousOn cont
    obtain ⟨y,hy,eq⟩ := conn.intermediate_value hx ha c (show (0:ℝ)∈Icc (p x).re (p a).re from ⟨bad,anchor.le⟩)
    exact (not_le_of_gt (gap y hy)) (cut (nz y hy) eq)
  exact ⟨pos,positive_branch (nz x hx) pos.le⟩

/-- Constant coefficient of the actual reflected TQ Euclidean row. -/
theorem coefficient {B R : ℂ[X]} {t : ℂ} (mon : B.Monic) (row : RemainderRow B R t) :
    ‖B.coeff 0-(B.coeff 0)⁻¹‖ ≤ ‖B.coeff 0‖*‖t-1‖+‖R.coeff 0‖ := by
  have eq := congrArg (fun P : ℂ[X] => P.coeff 0) row.1
  simp only [add_mul,one_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul] at eq
  have rev := rev_coeff (B:=B) (j:=0) (Nat.zero_le _)
  simp only [Nat.sub_zero,mon.coeff_natDegree,mul_one] at rev
  rw [rev] at eq
  have id : B.coeff 0-(B.coeff 0)⁻¹ = -(B.coeff 0*(t-1)+R.coeff 0) := by linear_combination -eq
  rw [id,norm_neg]
  simpa [norm_mul] using norm_add_le (B.coeff 0*(t-1)) (R.coeff 0)
end XXZ.FusionReciprocalConstant
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalLayerConstant
open FusionPhysicalAdjacentTelescope (marked B marked_monic marked_layer)
open FusionReciprocalRemainder (reciprocal RemainderRow)
open FusionPhysicalAnnulus (U edge selected)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAdjacentTelescope (degree_marked eval_marked)
open FusionReciprocalRemainder (rev_coeff)
open FusionPhysicalFixedCircles (length_middle)

def eta (R:ℝ) (q:ℂ) := Real.sqrt (115200*(1+4*R)^4*‖q‖)

theorem norm_prod (zs:List ℂ) (le:∀a∈zs,‖a‖≤2) :
    ‖(zs.map Neg.neg).prod‖≤(2:ℝ)^zs.length := by
  induction zs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,norm_mul,norm_neg,pow_succ']
    exact mul_le_mul (le a (by simp)) (ih (fun a ha=>le a (by simp [ha]))) (norm_nonneg _) (by norm_num)

theorem shell_bounds (zs:List ℂ) (shell:∀a∈zs,1/2≤‖a‖ ∧ ‖a‖≤2) :
    ‖(marked zs).coeff 0‖≤(2:ℝ)^zs.length ∧ ‖((marked zs).coeff 0)⁻¹‖≤(2:ℝ)^zs.length := by
  have val:(marked zs).coeff 0=(zs.map Neg.neg).prod := by rw [coeff_zero_eq_eval_zero,eval_marked];simp
  rw [val]
  refine ⟨norm_prod zs (fun a h=>(shell a h).2),?_⟩
  have h:=norm_prod (zs.map Inv.inv) (by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
    have lo:1/2≤‖a‖:=(shell a ha).1
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num),←one_div];exact lo)
  simp only [List.length_map,List.map_map,Function.comp_def] at h
  have invs (ws:List ℂ):((ws.map Neg.neg).prod)⁻¹=(ws.map (fun x=> -x⁻¹)).prod := by
    induction ws with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.prod_cons,mul_inv_rev,inv_neg,ih];ring
  rw [invs];exact h

/-- In odd rows the Euclidean remainder is the difference of two monic
polynomials of the same degree. This includes the empty marked layer. -/
theorem odd_remainder (zs:List ℂ) (nz:∀a∈zs,a≠0) :
    reciprocal (marked zs) %ₘ marked zs=reciprocal (marked zs)-marked zs := by
  let b:=marked zs
  let p:=reciprocal b
  have rb:p=marked (zs.map Inv.inv) := by
    apply Polynomial.funext
    intro x
    dsimp only [p,b]
    rw [FusionPhysicalAdjacentTelescope.reciprocal_marked _ nz,eval_marked,List.map_map];rfl
  have mb:b.Monic:=marked_monic _
  have mp:p.Monic:=rb ▸ marked_monic _
  have eq:p.natDegree=b.natDegree:=by rw [rb,degree_marked];simp [b,degree_marked]
  have mq:(p /ₘ b).Monic := by
    unfold Monic
    rw [leadingCoeff_divByMonic_of_monic mb,mp.leadingCoeff]
    rw [degree_eq_natDegree mb.ne_zero,degree_eq_natDegree mp.ne_zero,eq]
  have dq:(p /ₘ b).natDegree=0 := by rw [natDegree_divByMonic _ mb,eq,Nat.sub_self]
  have div:=modByMonic_add_div p b
  rw [eq_one_of_monic_natDegree_zero mq dq,mul_one] at div
  change p %ₘ b=p-b
  linear_combination div

theorem even_error (zs:List ℂ) (shell:∀a∈zs,1/2≤‖a‖ ∧ ‖a‖≤2)
    {rem:ℂ[X]} {t:ℂ} (row:RemainderRow (marked zs) rem t) {s:ℝ} (pos:0≤ s)
    (err0:‖rem.coeff 0‖≤ s^2) (err1:‖rem.coeff 1‖≤ s^2) :
    ‖(marked zs).coeff 0-((marked zs).coeff 0)⁻¹‖≤6^zs.length*s+s^2 := by
  have c:=FusionReciprocalConstant.coefficient (marked_monic _) row
  have hrow:=marked_layer zs ▸ row
  have sq:=FusionReciprocalRemainder.slope_bound (x:=zs.get)
    (fun i=>(shell _ (List.get_mem _ i)).1) (fun i=>(shell _ (List.get_mem _ i)).2) hrow err0 err1
  have pw:(8:ℝ)^zs.length≤(3^zs.length)^2 := by rw [←pow_mul,Nat.mul_comm zs.length 2,pow_mul];gcongr;norm_num
  have l:=sq.trans (mul_le_mul_of_nonneg_right pw (sq_nonneg s))
  rw [←mul_pow] at l
  have up:‖t-1‖≤3^zs.length*s := by nlinarith [norm_nonneg (t-1),show 0≤3^zs.length*s by positivity]
  apply c.trans
  have product:=mul_le_mul (shell_bounds zs shell).1 up (norm_nonneg _) (by positivity)
  rw [←mul_assoc,←mul_pow,show (2:ℝ)*3=6 by norm_num] at product
  exact add_le_add product err0

theorem empty {q:ℂ} {r:ℕ} {xs:Layers} (h:selected q (edge r) xs=[]) :
    (B q r xs).coeff 0=1 := by simp [B,h,marked]
def etaNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) (R:ℝ) (q:ℂ) := Real.sqrt (max (594*budget11.k*‖q‖) (32768*‖q‖*R^2-1/2))
theorem budget_leNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) (R:ℝ) (q:ℂ) :
    594*budget11.k*‖q‖≤(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2 ∧ 32768*‖q‖*R^2-1/2≤(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2 := by
  have kpositive11:=budget11.positive
  unfold XXZ.FusionPhysicalLayerConstant.etaNineEleven
  rw [Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))]
  exact ⟨le_max_left _ _,le_max_right _ _⟩
/-- The actual layer constant and its inverse differ by at most 2(6η)^H.
Only the physical wide-circle scale assumptions are needed. -/
theorem physicalNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) :
    let b:=(B q r xs).coeff 0
    ‖b-b⁻¹‖≤2*(6*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := by
  have kpositive11:=budget11.positive
  let zs:=selected q (edge r) xs
  let h:=H r xs
  let b:=(marked zs).coeff 0
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q
  have shell (a:ℂ) (ha:a∈zs) := FusionPhysicalFirstUniform.middle_bound src.shell (edge r) a ha
  have nz:∀a∈zs,a≠0:=fun a ha=>norm_pos_iff.mp (by linarith [(shell a ha).1])
  have count:zs.length≤h:=length_middle q r xs
  have pos:0≤e:=Real.sqrt_nonneg _
  have e2:=(XXZ.FusionPhysicalLayerConstant.budget_leNineEleven budget11 R q).1
  change ‖b-b⁻¹‖≤2*(6*e)^h
  by_cases nil:zs=[]
  · have one:b=1 := by simp [b,nil,marked]
    rw [one,inv_one,sub_self,norm_zero];positivity
  have lp:0<zs.length:=by
    cases h:zs with
    | nil => exact False.elim (nil h)
    | cons => simp
  have tw:2*zs.length≤h:=FusionPhysicalReciprocalRootDisk.twice_length q r xs
  have cb:=shell_bounds zs shell
  by_cases small:e≤1
  · let rem:=(U r*reciprocal (marked zs)) %ₘ marked zs
    have err (k:ℕ):‖rem.coeff k‖≤(e^h)^2 := by
      have est:=XXZ.FusionPhysicalAdjacentTelescope.physical_coefficientsNineEleven budget11 src nq large thin last active inside k
      change ‖rem.coeff k‖≤25^zs.length*(18*(27*budget11.k*‖q‖)^h) at est
      apply est.trans
      calc
        _≤22^h*(27*budget11.k*‖q‖)^h := XXZ.StepTenProduct.coeff_boundEleven (FusionPhysicalReciprocalRootDisk.twice_length q r xs) (by omega) (by positivity)
        _≤(e^h)^2 := by
          rw [←mul_pow,←pow_mul,Nat.mul_comm h 2,pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by change _≤(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^2;linarith only [e2]) _
    have eh:e^h≤1:=pow_le_one₀ pos small
    have ehn:0≤e^h:=pow_nonneg pos _
    have eh2:(e^h)^2≤e^h:=by nlinarith
    have pw:(6:ℝ)^zs.length≤6^h:=pow_le_pow_right₀ (by norm_num) count
    have base:e^h≤6^h*e^h:=by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤6)) ehn
    rw [mul_pow]
    by_cases parity:Even r
    · obtain ⟨t,row⟩:=FusionPhysicalAdjacentTelescope.even_remainder zs nil nz
      have exactrow:RemainderRow (marked zs) rem t := by simpa [rem,U,parity] using row
      have est:=even_error zs shell exactrow ehn (err 0) (err 1)
      change ‖b-b⁻¹‖≤_ at est
      linarith [mul_le_mul_of_nonneg_right pw ehn]
    · have er:=err 0
      have re:=odd_remainder zs nz
      simp only [rem,U,ite_eq_right parity,one_mul,re,coeff_sub] at er
      have rev:=rev_coeff (B:=marked zs) (j:=0) (Nat.zero_le _)
      rw [Nat.sub_zero,(marked_monic zs).coeff_natDegree,mul_one] at rev
      rw [rev,norm_sub_rev] at er
      change ‖b-b⁻¹‖≤_ at er
      linarith
  · have base:(2:ℝ)^zs.length≤(6*e)^h := by
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) count).trans
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    have tr:=norm_sub_le b b⁻¹
    change ‖b‖≤(2:ℝ)^zs.length ∧ ‖b⁻¹‖≤(2:ℝ)^zs.length at cb
    linarith [cb.1,cb.2]
/-- Nonemptiness of the (r+1)-th layer supplies the required terminal
activity at D=r+2. The assertion consequently applies at every depth. -/
theorem allNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536) (r:ℕ) :
    let b:=(B q r xs).coeff 0
    ‖b-b⁻¹‖≤2*(6*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := by
  have kpositive11:=budget11.positive
  dsimp only
  by_cases nil:selected q (edge r) xs=[]
  · rw [empty nil,inv_one,sub_self,norm_zero]
    unfold XXZ.FusionPhysicalLayerConstant.etaNineEleven;positivity
  obtain ⟨z,hz⟩:=List.exists_mem_of_ne_nil _ nil
  obtain ⟨a,ha,_⟩:=List.mem_map.mp hz
  have f:a.1=edge r:=by simpa using (List.mem_filter.mp ha).2
  have last:Active xs (r+2):=⟨a,(List.mem_filter.mp ha).1,by unfold edge at f;push_cast;omega⟩
  have count:=length_middle q r xs
  have active:1≤H r xs := by
    have n:=List.length_pos_of_ne_nil nil
    omega
  exact XXZ.FusionPhysicalLayerConstant.physicalNineEleven budget11 src nq large thin last active (by omega)
theorem sixteenthNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536) (small:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (r:ℕ) :
    let b:=(B q r xs).coeff 0
    ‖b-b⁻¹‖≤1/16 := by
  have kpositive11:=budget11.positive
  dsimp only
  by_cases nil:selected q (edge r) xs=[]
  · rw [empty nil,inv_one,sub_self,norm_zero];norm_num
  have cnt:=length_middle q r xs
  have n:=List.length_pos_of_ne_nil nil
  have h:1≤H r xs:=by omega
  apply (XXZ.FusionPhysicalLayerConstant.allNineEleven budget11 src nq large thin r).trans
  have pos:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q:=Real.sqrt_nonneg _
  have le:6*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1/32:=by linarith
  have pw:=pow_le_pow_left₀ (by positivity : 0≤6*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q) le (H r xs)
  have up:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/32) (by norm_num : (1/32:ℝ)≤1) h
  rw [pow_one] at up
  linarith
end XXZ.FusionPhysicalLayerConstant
end
noncomputable section
open Polynomial Finset Metric
namespace XXZ.FusionPhysicalReciprocalRootDisk
open FusionPhysicalAdjacentTelescope (marked B marked_layer marked_monic)
open FusionReciprocalRemainder (reciprocal layer RemainderRow)
open FusionPhysicalAnnulus (selected edge U)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAdjacentTelescope (degree_marked eval_marked)
theorem rem_bound {E:ℂ[X]} {N:ℕ} (lo:E.natDegree<N) {s:ℝ} (pos:0≤ s)
    (coeff:∀i,‖E.coeff i‖≤ s) {z:ℂ} (hz:‖z‖≤4) :
    ‖E.eval z‖≤8^N*s := by
  rw [eval_eq_sum_range' lo]
  calc
    _≤∑ i∈range N,‖E.coeff i*z^i‖ := norm_sum_le _ _
    _≤∑ _∈range N,s*4^N := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow]
      exact mul_le_mul (coeff i) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le)) (by positivity) pos
    _=N*(s*4^N) := by simp
    _≤(2:ℝ)^N*(s*4^N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
    _=8^N*s := by rw [show (8:ℝ)=2*4 by norm_num,mul_pow];ring

theorem marked_bound (zs:List ℂ) (bound:∀a∈zs,‖a‖≤2) {z:ℂ} (hz:‖z‖≤4) :
    ‖(marked zs).eval z‖≤6^zs.length := by
  rw [eval_marked]
  induction zs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
    apply mul_le_mul _ (ih (fun a ha=>bound a (by simp [ha]))) (norm_nonneg _) (by norm_num)
    exact (norm_sub_le z a).trans (by linarith [bound a (by simp)])
theorem closest (zs:List ℂ) (notnil:zs≠[]) (z:ℂ) {δ:ℝ} (pos:0<δ)
    (bound:‖(zs.map (fun a=>z-a⁻¹)).prod‖≤δ^zs.length) : ∃a∈zs,‖z-a⁻¹‖≤δ := by
  by_contra! far
  have lower (ws:List ℂ) (ok:∀a∈ws,δ≤‖z-a⁻¹‖) :
      δ^ws.length≤‖(ws.map (fun a=>z-a⁻¹)).prod‖ := by
    induction ws with
    | nil => simp
    | cons a xs ih =>
      simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ',norm_mul]
      exact mul_le_mul (ok a (by simp)) (ih (fun a ha=>ok a (by simp [ha]))) (pow_nonneg pos.le _) (norm_nonneg _)
  obtain ⟨a,xs,rfl⟩:=List.exists_cons_of_ne_nil notnil
  simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ',norm_mul] at bound
  have strict:=mul_lt_mul_of_pos_right (far a (by simp)) (pow_pos pos xs.length)
  have rest:=mul_le_mul_of_nonneg_left (lower xs (fun a ha=>(far a (by simp [ha])).le)) (norm_nonneg (z-a⁻¹))
  exact (not_lt_of_ge bound) (strict.trans_le rest)
/-- On |z|=4 the factor z+1 of an even row has norm at least 3.
The maximum modulus principle then includes z=-1 without a singular divisor. -/
theorem sphereNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (z:ℂ) (hz:‖z‖=4) :
    ‖(reciprocal (B q r xs)).eval z-(B q r xs).eval z‖≤
      18^(selected q (edge r) xs).length*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := by
  have kpositive11:=budget11.positive
  let zs:=selected q (edge r) xs
  let b:=marked zs
  let rem:=(U r*reciprocal b) %ₘ b
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q
  let h:=H r xs
  change ‖(reciprocal b).eval z-b.eval z‖≤18^zs.length*e^h
  by_cases nil:zs=[]
  · rw [show b=marked [] by simp only [b,nil],FusionPhysicalAdjacentTelescope.reciprocal_marked [] (by simp),eval_marked]; simp [nil]; exact pow_nonneg (Real.sqrt_nonneg _) _
  obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil _ nil
  obtain ⟨a,ha,_⟩:=List.mem_map.mp hx
  have layeridx:a.1=edge r:=by simpa using (List.mem_filter.mp ha).2
  have last:Active xs (r+2):=⟨a,(List.mem_filter.mp ha).1,by unfold edge at layeridx;push_cast;omega⟩
  have count:2*zs.length≤h:=twice_length q r xs
  have posLen:=List.length_pos_of_ne_nil nil
  have active:1≤h := by omega
  have pos:0≤e:=Real.sqrt_nonneg _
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
  have ne:0≤e^h:=by positivity
  have ue:e^h≤1:=pow_le_one₀ pos small
  have su:(e^h)^2≤e^h := by nlinarith
  have rbound:=rem_bound rd (sq_nonneg (e^h)) coeff hz.le
  have emax:8^zs.length*(e^h)^2≤18^zs.length*e^h :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) su (sq_nonneg _) (by positivity)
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
    have bc:=marked_bound zs (fun a h=>(sh a h).2) hz.le
    have term:=mul_le_mul st bc (norm_nonneg _) (by positivity)
    have p:(3:ℝ)^zs.length*e^h*6^zs.length=18^zs.length*e^h:=by
      rw [show (18:ℝ)=3*6 by norm_num,mul_pow];ring
    rw [p] at term
    have eq:=congrArg (Polynomial.eval z) rrow.1
    simp only [eval_mul,eval_add,eval_C,eval_X,eval_one] at eq
    have dif:(z+1)*((reciprocal b).eval z-b.eval z)=(t-1)*b.eval z+rem.eval z := by linear_combination eq
    have tri:=norm_add_le ((t-1)*b.eval z) (rem.eval z)
    rw [←dif,norm_mul,norm_mul] at tri
    have vac:3≤‖z+1‖:=by
      have v:=norm_sub_norm_le z (-1:ℂ)
      rw [norm_neg,norm_one,sub_neg_eq_add,hz] at v;linarith
    have left:=mul_le_mul_of_nonneg_right vac (norm_nonneg ((reciprocal b).eval z-b.eval z))
    change ‖t-1‖*‖b.eval z‖≤_ at term
    linarith only [left,tri,term,rbound.trans emax,norm_nonneg ((reciprocal b).eval z-b.eval z)]
  · have re:rem=reciprocal b-b:=by
      simpa [rem,b,U,parity] using FusionPhysicalLayerConstant.odd_remainder zs nz
    rw [re,eval_sub] at rbound
    exact rbound.trans emax
/-- Retains the contribution of deeper layers in the exponent H. -/
theorem disk_orderNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (r:ℕ) (z:ℂ) (hz:‖z‖≤4) :
    ‖(reciprocal (B q r xs)).eval z-(B q r xs).eval z‖≤
      18^(selected q (edge r) xs).length*(XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := by
  have kpositive11:=budget11.positive
  let p:=reciprocal (B q r xs)-B q r xs
  rw [←eval_sub]
  change ‖p.eval z‖≤_
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 4) isBounded_ball p.differentiable.diffContOnCl
  · intro w hw
    have rad:‖w‖=4 := by simpa using frontier_ball_subset_sphere hw
    simpa only [p,eval_sub] using XXZ.FusionPhysicalReciprocalRootDisk.sphereNineEleven budget11 (r:=r) src nq large thin small w rad
  · rw [closure_ball (0:ℂ) (by norm_num : (4:ℝ)≠0)]
    simpa using hz
end XXZ.FusionPhysicalReciprocalRootDisk
end

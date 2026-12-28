import XXZ.PhaseThreeRadiusProduct
import Mathlib.Analysis.Complex.AbsMax
/-! Port of the estimates for two circles from ../lean/XXZ/ (4.19):
    FusionReciprocalRemainder through slope_bound, FusionAnnularRemainder
    through coefficients, the length estimates of FusionPhysicalReciprocalRootDisk
    and FusionPhysicalFixedCircles, and the first multipliers of StepElevenFactorsBound. -/
noncomputable section
open Polynomial Finset
namespace XXZ.FusionReciprocalRemainder

def reciprocal (B : ℂ[X]) : ℂ[X] := C ((B.coeff 0)⁻¹)*B.reverse

theorem rev_coeff {B : ℂ[X]} {j : ℕ} (hj : j≤B.natDegree) :
    (reciprocal B).coeff j = (B.coeff 0)⁻¹ * B.coeff (B.natDegree-j) := by
  simp [reciprocal, coeff_reverse, revAt_le hj]

/-- The Euclidean quotient and remainder of the reflected adjacent TQ row. -/
def RemainderRow (B R : ℂ[X]) (t : ℂ) : Prop :=
  (X+1)*reciprocal B = (X+C t)*B+R ∧ R.natDegree < B.natDegree

theorem square_identity {B R : ℂ[X]} {t : ℂ} (mon : B.Monic)
    (nz : B.coeff 0≠0) (row : RemainderRow B R t) :
    B.coeff 0*(t-1)^2=(1+B.coeff (B.natDegree-1))*R.coeff 0-R.coeff 1 := by
  obtain ⟨eq,low⟩ := row
  obtain ⟨j,degree⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.natDegree≠0)
  change B.natDegree=j+1 at degree
  have lead : B.coeff (j+1)=1 := by rw [←degree]; exact mon
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) eq
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) eq
  have cn := congrArg (fun p : ℂ[X] => p.coeff (j+1)) eq
  have rhi : R.coeff (j+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [add_mul,one_mul,coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_X_mul,
    rhi,add_zero] at c0 c1 cn
  have rev0 := rev_coeff (B:=B) (j:=0) (by omega)
  have rev1 := rev_coeff (B:=B) (j:=1) (by omega)
  have revj := rev_coeff (B:=B) (j:=j) (by omega)
  have revn := rev_coeff (B:=B) (j:=j+1) (by omega)
  simp only [degree,Nat.sub_zero,Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.sub_self,lead,
    mul_one,inv_mul_cancel₀ nz] at rev0 rev1 revj revn
  rw [rev0] at c0
  rw [rev0,rev1] at c1
  rw [revj,revn,lead,mul_one] at cn
  rw [degree,Nat.add_sub_cancel]
  simp only [zero_add] at c0
  field_simp [nz] at c0 c1 cn
  apply mul_left_cancel₀ nz
  linear_combination (1+B.coeff j)*c0 - c1 - t*B.coeff 0*cn

def layer {N : ℕ} (x : Fin N → ℂ) : ℂ[X] := ∏ i, (X-C (x i))
theorem monic_layer {N : ℕ} (x : Fin N → ℂ) : (layer x).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))
theorem degree_layer {N : ℕ} (x : Fin N → ℂ) : (layer x).natDegree=N := by
  simp [layer,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (x i))]

theorem constant_bound {N : ℕ} {x : Fin N → ℂ} (low : ∀ i, 1/2≤‖x i‖) :
    (1/2:ℝ)^N≤‖(layer x).coeff 0‖ := by
  simpa [layer,coeff_zero_prod,Complex.norm_prod] using
    prod_le_prod₀ (s:=univ) (fun (_ : Fin N) _ => by norm_num : ∀ i∈(univ:Finset (Fin N)), (0:ℝ)≤1/2)
      (fun i _ => low i)

theorem next_bound {N : ℕ} {x : Fin N → ℂ} (hn : 0<N) (up : ∀ i, ‖x i‖≤2) :
    ‖(layer x).coeff ((layer x).natDegree-1)‖≤2*N := by
  have nxt : (layer x).nextCoeff=(layer x).coeff ((layer x).natDegree-1) := by
    simp [nextCoeff,degree_layer,hn.ne']
  rw [←nxt, layer,Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C (x i))]
  calc
    _ ≤ ∑ i : Fin N, ‖(X-C (x i)).nextCoeff‖ := norm_sum_le _ (fun i => (X-C (x i)).nextCoeff)
    _ ≤ ∑ _ : Fin N, (2:ℝ) := sum_le_sum (fun i _ => by simpa [nextCoeff_X_sub_C] using up i)
    _ = _ := by simp; ring

/-- In the tentative shell the square-root loss costs at most 8 per deep
root in the squared estimate, regardless of the population on the current layer. -/
theorem slope_bound {N : ℕ} {x : Fin N → ℂ} (low : ∀ i, 1/2≤‖x i‖)
    (up : ∀ i, ‖x i‖≤2) {R : ℂ[X]} {t : ℂ} (row : RemainderRow (layer x) R t)
    {ε : ℝ} (small₀ : ‖R.coeff 0‖≤ε) (small₁ : ‖R.coeff 1‖≤ε) :
    ‖t-1‖^2 ≤ 8^N*ε := by
  have hn : 0<N := by have := row.2; rw [degree_layer] at this; omega
  have ea : 0≤ε := (norm_nonneg _).trans small₀
  have pos : (0:ℝ)<(1/2:ℝ)^N := by positivity
  have bound := constant_bound low
  have nz := norm_pos_iff.mp (pos.trans_le bound)
  have ident := square_identity (monic_layer x) nz row
  have tri := norm_sub_le ((1+(layer x).coeff ((layer x).natDegree-1))*R.coeff 0) (R.coeff 1)
  rw [←ident,norm_mul,norm_pow,norm_mul] at tri
  have nbd : ‖1+(layer x).coeff ((layer x).natDegree-1)‖ ≤ 1+2*N := by
    simpa using (norm_add_le (1:ℂ) _).trans (add_le_add_right (next_bound hn up) ‖(1:ℂ)‖)
  have b : (1/2:ℝ)^N*‖t-1‖^2 ≤ (2+2*N)*ε := by
    calc
      _ ≤ ‖(layer x).coeff 0‖*‖t-1‖^2 := by gcongr
      _ ≤ _ := tri
      _ ≤ (1+2*N)*ε+ε := by gcongr
      _ = _ := by ring
  have br : 2+2*(N:ℝ)≤(4:ℝ)^N := by
    clear * - hn
    induction N with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => norm_num
      | succ j =>
        have recStep := ih (by omega)
        push_cast at *
        rw [pow_succ]
        nlinarith
  calc
    ‖t-1‖^2 = 2^N*((1/2:ℝ)^N*‖t-1‖^2) := by rw [←mul_assoc,←mul_pow]; norm_num
    _ ≤ 2^N*((4:ℝ)^N*ε) := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right br ea)) (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num
end XXZ.FusionReciprocalRemainder
end
noncomputable section
open Polynomial Finset Metric Set
namespace XXZ.FusionAnnularRemainder
open FusionReciprocalRemainder
def annulus : Set ℂ := ball 0 4 ∩ (closedBall 0 (1/4))ᶜ
def OnBoundary (z : ℂ) : Prop := ‖z‖=1/4 ∨ ‖z‖=4
theorem boundary {z : ℂ} (hz : z ∈ frontier annulus) : OnBoundary z := by
  rcases frontier_inter_subset _ _ hz with h|h
  · exact Or.inr (by simpa [mem_sphere] using frontier_ball_subset_sphere h.1)
  · have h' := h.2
    rw [frontier_compl] at h'
    exact Or.inl (by simpa [mem_sphere] using frontier_closedBall_subset_sphere h')

private theorem at_root {f : ℂ→ℂ} (reg : DiffContOnCl ℂ f annulus)
    {M : ℝ} (bound : ∀ z, OnBoundary z → ‖f z‖≤M) {a : ℂ} (ha : InShell a) : ‖f a‖≤M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    reg (fun z h => bound z (boundary h)) (subset_closure ?_)
  rcases ha with ⟨lo,hi⟩
  change a∈ball (0:ℂ) 4 ∩ (closedBall 0 (1/4))ᶜ
  simp only [mem_inter_iff,mem_ball,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
  constructor <;> linarith

private theorem apart {z a : ℂ} (hz : OnBoundary z) (ha : InShell a) :
    1/4 ≤ ‖z-a‖ := by
  rcases ha with ⟨lo,hi⟩
  rcases hz with eq|eq
  · have h := norm_sub_norm_le a z
    rw [norm_sub_rev] at h
    linarith
  · linarith [norm_sub_norm_le z a]

/-- The physical input is the regular quotient after subtracting the polynomial
remainder on the annulus; it explicitly preserves multiplicities at coincident roots. -/
def AnalyticRemainder {N : ℕ} (x : Fin N → ℂ) (R : ℂ[X]) (M : ℝ) : Prop :=
  (R=0 ∨ R.natDegree<N) ∧ ∃ g : ℂ→ℂ, DiffContOnCl ℂ g annulus ∧
    ∀ z, OnBoundary z → ‖R.eval z+(layer x).eval z*g z‖≤M

set_option maxHeartbeats 1000000 in
/-- No separation between the roots is necessary. The constants come from
the two fixed boundary circles and the shell containing each root. -/
theorem coefficients {N : ℕ} {x : Fin N → ℂ} (shell : ∀ i, InShell (x i))
    {R : ℂ[X]} {M : ℝ} (pos : 0≤M) (data : AnalyticRemainder x R M) (k : ℕ) :
    ‖R.coeff k‖≤25^N*M := by
  classical
  induction N generalizing k R M with
  | zero =>
    rcases data.1 with rfl|impossible
    · simpa using pos
    · omega
  | succ N ih =>
    obtain ⟨degree,g,hg,bound⟩ := data
    let a := x 0
    let y := fun i : Fin N => x i.succ
    let P := R /ₘ (X-C a)
    let f := fun z : ℂ => R.eval z + (layer x).eval z*g z
    let F := fun z : ℂ => P.eval z + (layer y).eval z*g z
    have hpoly : C (R.eval a)+(X-C a)*P=R := by
      rw [←modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div R (X - C a)
    have factor : layer x=(X-C a)*layer y := Fin.prod_univ_succ _
    have realA : f a=R.eval a := by simp [f,factor]
    have reg : DiffContOnCl ℂ f annulus :=
      R.differentiable.diffContOnCl.add
        ⟨(layer x).differentiable.differentiableOn.mul hg.1,
         (layer x).continuous.continuousOn.mul hg.2⟩
    have val : ‖R.eval a‖≤M := realA ▸ at_root reg bound (shell 0)
    have quotient (z : ℂ) : (z-a)*F z=f z-R.eval a := by
      have eq := congrArg (Polynomial.eval z) hpoly
      simp only [eval_mul,eval_add,eval_X,eval_C,eval_sub] at eq
      simp only [F,f,factor,eval_mul,eval_sub,eval_X,eval_C]
      linear_combination eq
    have next : AnalyticRemainder y P (8*M) := by
      refine ⟨?_,g,hg,?_⟩
      · by_cases z : P=0
        · exact Or.inl z
        right
        have deg := natDegree_divByMonic R (monic_X_sub_C a)
        change P.natDegree=R.natDegree-(X-C a).natDegree at deg
        rw [natDegree_X_sub_C] at deg
        have nz : R≠0 := by intro h; exact z (by simp [P,h])
        have ge := not_lt.mp (mt (divByMonic_eq_zero_iff (monic_X_sub_C a)).mpr z)
        rw [degree_X_sub_C,degree_eq_natDegree nz] at ge
        have atLeast : 1≤R.natDegree := by exact_mod_cast ge
        rcases degree with eq|d
        · contradiction
        · omega
      · intro z hz
        change ‖F z‖≤8*M
        have e := norm_sub_le (f z) (R.eval a)
        rw [←quotient,norm_mul] at e
        have d := mul_le_mul_of_nonneg_right (apart hz (shell 0)) (norm_nonneg (F z))
        linarith [bound z hz]
    have prev := ih (x:=y) (fun i => shell i.succ) (by positivity : 0≤8*M) next
    have get := congrArg (fun p : ℂ[X] => p.coeff k) hpoly
    have ap : ‖a‖≤2 := (shell 0).2
    have ab (j : ℕ) : ‖a*P.coeff j‖≤2*(25^N*(8*M)) := by
      rw [norm_mul]
      exact mul_le_mul ap (prev j) (norm_nonneg _) (by norm_num)
    rw [←get]
    cases k with
    | zero =>
      simp only [coeff_add,sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_C_zero,zero_sub]
      have h := norm_add_le (R.eval a) (-(a*P.coeff 0))
      rw [norm_neg] at h
      have ge : (1:ℝ)≤25^N := one_le_pow₀ (by norm_num)
      have one := mul_le_mul_of_nonneg_right ge pos
      rw [pow_succ]
      nlinarith [ab 0]
    | succ k =>
      simp only [coeff_add,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_C_succ,zero_add]
      have h := norm_sub_le (P.coeff k) (a*P.coeff (k+1))
      rw [pow_succ]
      nlinarith [prev k,ab (k+1),mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤25) N) pos]
end XXZ.FusionAnnularRemainder
end
noncomputable section
open Polynomial Finset Metric
namespace XXZ.FusionPhysicalReciprocalRootDisk
open FusionPhysicalAnnulus (selected edge U)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalShallowShift (Layers)
/-- Every root on the (r+1)-th scale contributes two units to H_r. -/
theorem twice_length (q:ℂ) (r:ℕ) (xs:Layers) :
    2*(selected q (edge r) xs).length≤H r xs := by
  simp only [selected,List.length_map,H,edge]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases eq:a.1=(r:ℤ)+1
    · simp [eq]
      omega
    · simp [eq];omega
end XXZ.FusionPhysicalReciprocalRootDisk
end
noncomputable section
open Polynomial Metric Set
namespace XXZ.FusionPhysicalFixedCircles
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalInteriorDegrees (H)
open FusionInteriorPhysicalWeight (weight)
open FusionWidePhysical (W V)
open FusionPhysicalInnerComparison (equal_slopes)
open FusionWideEndpoint (bounded_prod)
def correction (L r:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) (y:ℂ) :=
  (U r).eval y * reflectedMiddle y (edge r) xs * (W L q A r y/V L q A ((r:ℤ)+2) y)

theorem length_middle (q:ℂ) (r:ℕ) (xs:Layers) :
    (selected q (edge r) xs).length≤H r xs := by
  simp only [selected,List.length_map,H,edge]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases eq:a.1=(r:ℤ)+1
    · simp [eq]
      omega
    · simp [eq]
      omega
theorem linear_bound {y:ℂ} {b:ℝ} (large:1≤b) (us:List ℂ) (each:∀u∈us,‖1-u*y‖≤b) :
    ‖(linear us).eval y‖≤b^us.length := by
  rw [lin_eval]
  exact bounded_prod (by linarith : 0≤b) each
/-- The complete physical correction term in the two reciprocal comparison
circles. Once the roots have been marked the estimate has no remaining
assumptions about earlier rows, auxiliary zeros or transfer values. -/
theorem bound_multiplierNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) {y:ℂ} (cy:‖y‖=1/4 ∨ ‖y‖=4) (M:ℂ) (bar:‖M‖≤3^(H r xs)) :
    ‖(U r).eval y*M*(W L q A r y/V L q A ((r:ℤ)+2) y)‖≤18*(27*budget11.k*‖q‖)^(H r xs) := by
  have kpositive11:=budget11.positive
  have rows:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin last
  have R8:8≤R := by linarith
  have rp:0<R := by linarith
  have ps:0<1/R := one_div_pos.mpr rp
  have s:1/R≤1/8 := one_div_le_one_div_of_le (by norm_num) R8
  have qR:‖q‖*R≤1/4 := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) rp.le) (by linarith : 0≤R-1)]
  have gap:2*‖q‖<1/R := by rw [lt_div_iff₀ rp];linarith
  have bq:‖q‖≤1/1024 := by nlinarith [mul_le_mul_of_nonneg_left R8 (norm_nonneg q)]
  have hy:1/4≤‖y‖ ∧ ‖y‖≤4 := by rcases cy with h|h <;> constructor <;> linarith
  have qy:‖q*y‖≤1/R := by
    rw [norm_mul,le_div_iff₀ rp]
    nlinarith [mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (norm_nonneg q) rp.le)]
  have ok:‖y‖<1/2 ∨ 2<‖y‖ := by rcases cy with h|h <;> first | left;linarith | right;linarith
  obtain ⟨J,K,m,h,cj,loc,f,rev,at0,_,E,_⟩:=FusionWronskianNormalized.normalized (rows r (by omega))
  obtain ⟨T,_,mt,ht,ct,lt,_,_,t0,_,_,Xi⟩:=FusionWronskianNormalized.normalized (rows (r+1) inside)
  have nT:T.eval (q*y)≠0 := fun e=> (by linarith [(lt _ ((mem_roots mt.ne_zero).mpr e)).1] : False)
  have id:=FusionPhysicalInteriorIdentity.wide_ratio src.monic src.degree src.origin src.reciprocal nq (by linarith)
    src.wronskian src.marks src.shell gap y (by linarith [hy.1]) (by simpa using (hy.2.trans (by linarith : (4:ℝ)≤R)))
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
  have jb:=budget11.ratio (y:=y) src nq large thin last active inside (by linarith [hy.2]) (by linarith [hy.1])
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
  have w:=XXZ.StepElevenWeight.prod_w nq bq (by rcases cy with h|h;exact Or.inl ⟨by linarith,h.le⟩;exact Or.inr ⟨h.ge,by linarith⟩ : (1/8≤‖y‖ ∧ ‖y‖≤1/4) ∨ (4≤‖y‖ ∧ ‖y‖≤8)) r xs src.shell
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
  have eq:budget11.k*‖y‖*3*(9/‖y‖*‖q‖)=27*budget11.k*‖q‖:=by field_simp; norm_num
  calc
    _ ≤ 18*((budget11.k*‖y‖)^n*3^n*(9/‖y‖*‖q‖)^n) := by
      have w0:=pow_nonneg (show 0≤budget11.k*‖y‖*3*(9/‖y‖*‖q‖) by positivity) n
      simp only [mul_pow] at w0 ⊢
      dsimp [n] at *
      linarith only [w0]
    _ = 18*(27*budget11.k*‖q‖)^n := by rw [←mul_pow,←mul_pow,eq]
/-- The monic polynomial with inverse selected roots is the monic
reciprocal of the adjacent layer polynomial. -/
theorem monic_multiplierNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L D r:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) (active:1≤H r xs) (inside:r+1≤D) {y:ℂ} (cy:‖y‖=1/4 ∨ ‖y‖=4) :
    ‖(U r).eval y*((selected q (edge r) xs).map (fun a=>y-a⁻¹)).prod*
      (W L q A r y/V L q A ((r:ℤ)+2) y)‖≤18*(27*budget11.k*‖q‖)^(H r xs) := by
  have kpositive11:=budget11.positive
  apply XXZ.FusionPhysicalFixedCircles.bound_multiplierNineEleven budget11 src nq large thin last active inside cy
  have cnt:=FusionPhysicalReciprocalRootDisk.twice_length q r xs
  have le:(9:ℝ)^(selected q (edge r) xs).length≤3^(H r xs):=by
    rw [show (9:ℝ)=3^2 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) cnt
  apply (bounded_prod (by norm_num : 0≤(9:ℝ)) _).trans le
  intro a ha
  have b:=FusionPhysicalFirstUniform.middle_bound src.shell (edge r) a ha
  have za:=b.1
  have ba:‖a⁻¹‖≤2 := by rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)];norm_num;linarith
  have hy:‖y‖≤4 := by rcases cy with h|h <;> linarith
  linarith [norm_sub_le y a⁻¹]
end XXZ.FusionPhysicalFixedCircles
end

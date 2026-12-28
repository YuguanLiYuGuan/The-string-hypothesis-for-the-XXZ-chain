import XXZ.PhaseThreeRadiusCoincidence
/-! Ported from ../lean/XXZ/ (4.19). ReciprocalRatio.lower, divide and exponent,
    bothNineEleven from StepElevenEndpoint, the elementary lemmas of
    FusionPhysicalPreviousLayer and FusionPhysicalPositiveEndpoint, and
    StepElevenRow lines 27–73. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalReciprocalRatio
open FusionPhysicalAnnulus (edge selected)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAdjacentTelescope (marked B reciprocal_marked)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalAdjacentTelescope (eval_marked)

theorem lower (zs:List ℂ) (sh:∀a∈zs,1/2≤‖a‖ ∧ ‖a‖≤2) {z:ℂ}
    (side:‖z‖≤1/4 ∨ ‖z‖=4) : (1/4:ℝ)^zs.length≤‖(marked zs).eval z‖ := by
  induction zs with
  | nil=>simp [marked]
  | cons a zs ih=>
    have s:=sh a (by simp)
    have h:1/4≤‖z-a‖:=by
      rcases side with lo|hi
      · have n:=norm_sub_norm_le a z
        rw [norm_sub_rev] at n
        linarith [s.1]
      · linarith [norm_sub_norm_le z a,s.2]
    change (1/4:ℝ)^(zs.length+1)≤‖((X-C a)*marked zs).eval z‖
    rw [pow_succ',eval_mul,norm_mul,eval_sub,eval_X,eval_C]
    exact mul_le_mul h (ih fun a ha=>sh a (List.mem_cons_of_mem _ ha)) (by positivity) (norm_nonneg _)

theorem divide {a b:ℂ} {e:ℝ} (pos:0≤e) {h n:ℕ} (cnt:2*n≤h)
    (low:(1/4:ℝ)^n≤‖b‖) (abs:‖a-b‖≤18^n*e^h) : ‖a/b-1‖≤(9*e)^h := by
  have nz:=norm_pos_iff.mp ((pow_pos (by norm_num : (0:ℝ)<1/4) n).trans_le low)
  rw [show a/b-1=(a-b)/b by field_simp,norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),mul_pow]
  have power:(72:ℝ)^n≤9^h := by
    calc
      _ ≤ ((9:ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) cnt
  have id:(18:ℝ)^n*e^h= (72^n*e^h)*(1/4)^n := by
    rw [mul_right_comm,←mul_pow]; norm_num
  exact abs.trans (id ▸ mul_le_mul (mul_le_mul_of_nonneg_right power (pow_nonneg pos _)) low
    (by positivity) (by positivity))
/-- The exponent retained in the relative error is exactly the degree
of the physical phase on the same row j=r+1. -/
theorem exponent (q:ℂ) (r:ℕ) (xs:Layers) : H r xs=FusionPhysicalSmallerEndpoint.d q r xs := by
  induction xs with
  | nil => simp [H,FusionPhysicalSmallerEndpoint.d,FusionWidePhysical.count,
      FusionPhysicalFirstUniform.markAt,selected]
  | cons a xs ih =>
    simp only [H,List.map_cons,List.sum_cons,FusionPhysicalSmallerEndpoint.d,FusionWidePhysical.count,
      FusionPhysicalFirstUniform.markAt,selected,List.length_map,List.filter_cons] at ih ⊢
    by_cases s : a.1=(r:ℤ) <;> by_cases t : (r:ℤ)<a.1 <;>
      by_cases u : a.1=(r:ℤ)+2 <;> by_cases v : (r:ℤ)+2<a.1 <;>
      simp [s,t,u,v] <;> omega

end XXZ.FusionPhysicalReciprocalRatio
namespace XXZ.FusionPhysicalReciprocalRatio
open FusionPhysicalAnnulus (edge selected)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAdjacentTelescope (marked B reciprocal_marked)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalAdjacentTelescope (eval_marked)

/-- Relative errors of the two reciprocal layer polynomials on the test
circles retain the contribution of every deeper root to H. -/
theorem bothNineEleven (budget11 : XXZ.StepElevenProduct.Estimate) {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q≤1) (r:ℕ) (z:ℂ) (side:‖z‖≤1/4 ∨ ‖z‖=4) :
    let b:=B q r xs
    ‖(reciprocal b).eval z/b.eval z-1‖≤(9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) ∧
      ‖b.eval z/(reciprocal b).eval z-1‖≤(9*XXZ.FusionPhysicalLayerConstant.etaNineEleven budget11 R q)^(H r xs) := by
  have kpositive11:=budget11.positive
  let zs:=selected q (edge r) xs
  have sh:∀a∈zs,1/2≤‖a‖ ∧ ‖a‖≤2:=FusionPhysicalFirstUniform.middle_bound src.shell _
  have nz:∀a∈zs,a≠0:=fun a ha=>norm_pos_iff.mp (by linarith [(sh a ha).1])
  have si:∀b∈zs.map Inv.inv,1/2≤‖b‖ ∧ ‖b‖≤2:=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
    have s:=sh a ha
    have p:=norm_pos_iff.mpr (nz a ha)
    rw [norm_inv,←one_div]
    constructor
    · rw [le_div_iff₀ p];linarith [s.2]
    · rw [div_le_iff₀ p];linarith [s.1]
  have sup:=XXZ.FusionPhysicalReciprocalRootDisk.disk_orderNineEleven budget11 src nq large thin small r z
    (by rcases side with lo|hi <;> linarith : ‖z‖≤4)
  have cnt:=FusionPhysicalReciprocalRootDisk.twice_length q r xs
  refine ⟨divide (Real.sqrt_nonneg _) cnt (lower zs sh side) sup,?_⟩
  rw [norm_sub_rev] at sup
  apply divide (Real.sqrt_nonneg _) cnt _ sup
  change (1/4:ℝ)^zs.length≤‖(reciprocal (marked zs)).eval z‖
  rw [reciprocal_marked zs nz]
  simpa [eval_marked,List.map_map,Function.comp_def] using lower _ si side
end XXZ.FusionPhysicalReciprocalRatio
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

/-- For paper row r=j+2 this is C_r/u_r on the two ordinary test circles. -/
def factor (L j:ℕ) (q:ℂ) (A:ℂ[X]) (xs:Layers) (y:ℂ) :=
  (B q j xs).eval y/(reciprocal (B q j xs)).eval y*
    (1+W L q A j y/V L q A (-((j:ℤ)+2)) y)

theorem inv_circle {y:ℂ} (cy:OnBoundary y) : OnBoundary y⁻¹ := by
  rcases cy with h|h <;> simp only [OnBoundary,norm_inv,h] <;> norm_num

theorem bare_bounds (j:ℕ) {y:ℂ} (cy:OnBoundary y) :
    3/4≤‖(U j).eval y‖ ∧ ‖(U j).eval y‖≤5 := by
  by_cases ev:Even j
  · simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one]
    have l:=norm_sub_norm_le (1:ℂ) (-y)
    have r:=norm_sub_norm_le y (-1:ℂ)
    simp only [sub_neg_eq_add,add_comm (1:ℂ) y,norm_one,norm_neg] at l r
    have t:=norm_add_le y (1:ℂ)
    rw [norm_one] at t
    rcases cy with h|h <;> constructor <;> linarith
  · norm_num [U,ev]

theorem reflected {L j:ℕ} {q y:ℂ} {A:ℂ[X]} (nq:q≠0) (ny:y≠0)
    (rec:∀z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) :
    W L q A j y/V L q A (-((j:ℤ)+2)) y=W L q A j y⁻¹/V L q A ((j:ℤ)+2) y⁻¹ := by
  rw [FusionPhysicalAnnulus.reflected_W nq ny A rec j,FusionWidePhysical.flip L nq ny A rec,neg_div_neg_eq]

/-- The reflected interior term is estimated from the same physical rows.
No separate bound on W at the reflected endpoint is an input. -/
theorem occupied_H {j:ℕ} {xs:Layers} (active:Active xs (j+1)) : 1≤H j xs := by
  rw [FusionPhysicalReciprocalRatio.exponent (1:ℂ)]
  apply FusionPhysicalSmallerEndpoint.d_positive
  obtain ⟨a,ha,ord⟩:=active
  exact ⟨a,ha,by omega⟩
theorem power_sum {h:ℕ} (pos:1≤h) : (9:ℝ)^h+2≤11^h := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  clear pos
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (9:ℝ) (n+1),pow_succ (11:ℝ) (n+1)]
    calc
      _ ≤ (9^(n+1)+2)*9 := by linarith
      _ ≤ (11^(n+1))*9 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

/-- The previous layer controls the degree of the next physical phase;
the estimate includes layers with arbitrary multiplicities. -/
theorem controls_degree (q:ℂ) (j:ℕ) (xs:Layers) :
    FusionPhysicalSmallerEndpoint.d q (j+1) xs≤H j xs := by
  rw [←FusionPhysicalReciprocalRatio.exponent]
  induction xs with
  | nil => simp [H]
  | cons a xs ih =>
    simp only [H,List.map_cons,List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    omega
theorem reciprocal_flip (b:ℂ[X]) {y:ℂ} (ny:y≠0) (nb:b.coeff 0≠0) :
    (b.coeff 0)^2*((reciprocal b).eval y⁻¹/b.eval y⁻¹)=b.eval y/(reciprocal b).eval y := by
  simp only [reciprocal,eval_mul,eval_C,rev_eval b ny,rev_eval b (inv_ne_zero ny),inv_inv,inv_pow]
  generalize b.coeff 0=c at nb ⊢
  generalize b.eval y⁻¹=z
  generalize b.eval y=a
  generalize y^b.natDegree=t
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  linear_combination (c*a*t⁻¹*z⁻¹)*(mul_inv_cancel₀ nb)

theorem regular_inverse : DiffContOnCl ℂ (fun z:ℂ=>z⁻¹) annulus ∧
    MapsTo (fun z:ℂ=>z⁻¹) annulus annulus := by
  have emb:closure annulus⊆{z:ℂ|1/4≤‖z‖}:=by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    exact le_of_lt (by simpa [annulus,mem_ball,mem_closedBall] using hz.2 : 1/4<‖z‖)
  refine ⟨differentiable_id.diffContOnCl.inv (fun z hz=>norm_pos_iff.mp (by change 0<‖z‖;have l:1/4≤‖z‖:=emb hz;linarith)),?_⟩
  intro z hz
  simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le,norm_inv] at hz ⊢
  rw [←one_div,div_lt_iff₀ (by linarith :0<‖z‖),lt_div_iff₀ (by linarith :0<‖z‖)]
  constructor <;> linarith [hz.1,hz.2]

theorem scalar_div (u b x v g:ℂ) (ne:b≠0) (row:u*x*v=b*g) : g=u*(x/b)*v := by
  field_simp [ne]
  linear_combination -row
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
def numerator (L j:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) : ℂ[X] := top L j q xs A P
def denominator (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] := bot L j q xs

/-- A single explicit rational function, independent of the comparison radius. -/
def G (L j:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) (y:ℂ) :=
  (top L j q xs A P).eval y/(bot L j q xs).eval y

def factor (L j:ℕ) (q:ℂ) (xs:Layers) (A:ℂ[X]) (y:ℂ) :=
  (reciprocal (B q j xs)).eval y/(B q j xs).eval y*
    (1+W L q A j y/V L q A ((j:ℤ)+2) y)
theorem closed_band {y:ℂ} (hy:y∈closure annulus) : 1/4≤‖y‖ ∧ ‖y‖≤4 := by
  apply closure_minimal (s:=annulus) (t:={z:ℂ | 1/4≤‖z‖ ∧ ‖z‖≤4}) ?_
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) hy
  intro z hz
  simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le] at hz
  exact ⟨hz.2.le,hz.1.le⟩
theorem ordinary {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (ny:y≠0) (o:Ordinary q A j y) (o':Ordinary q A (j+2) y)
    (den:(denominator L j q xs).eval y≠0) :
    G L j q xs A P y=(U j).eval y*factor L j q xs A y := by
  have eq:=FusionPhysicalAdjacentTelescope.ordinary_identity nq src.monic src.degree src.origin src.reciprocal src.wronskian src.marks ny o o' den
  have ma:=o.2 (j+1) (by simp)
  rw [show idx j (j+1)-1=edge j by unfold idx edge;push_cast;ring,
    plus nq src.monic src.degree src.marks (edge j) y] at ma
  have nb:(B q j xs).eval y≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul ma)
  simpa only [G,factor,mul_assoc] using scalar_div _ _ _ _ _ nb eq
open Filter
open FusionPhysicalAnnulus (shiftP normConstant pairs tails selected N D)
def endpointNumerator (L:ℕ) (q:ℂ) (e:ℤ) : ℂ[X] := 2*(C (q^e)*X-1)^(2*L+1)
def endpointDenominator (q:ℂ) (e:ℤ) (A:ℂ[X]) : ℂ[X] :=
  (C (q^e)*X+1)*shiftP q (e-1) A*shiftP q (e+1) A
def rowMultiplier (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  C (normConstant q j xs)*pairs (tails q j xs)*pairs (selected q (edge j) xs)*D L j q xs
theorem scaleEleven {q:ℂ} {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536) :
    ‖q‖≤1 ∧ 2*‖q‖<1/4 := by
  have h:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  constructor <;> linarith
theorem regularEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) : DiffContOnCl ℂ (G L j q xs A P) annulus := by
  obtain ⟨uq,gap⟩:=XXZ.FusionPhysicalPositiveEndpoint.scaleEleven large thin
  apply quotient_regular
  intro y hy
  obtain ⟨lo,hi⟩:=closed_band hy
  exact (safe nq uq gap src.shell j L lo hi (origin src.monic src.origin nq src.marks j)).1
theorem on_ordinaryEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (lo:1/4≤‖y‖) (hi:‖y‖≤4)
    (o:Ordinary q A j y) (o':Ordinary q A (j+2) y) :
    G L j q xs A P y=(U j).eval y*factor L j q xs A y := by
  obtain ⟨uq,gap⟩:=XXZ.FusionPhysicalPositiveEndpoint.scaleEleven large thin
  exact ordinary src nq (norm_pos_iff.mp (by linarith)) o o'
    (safe nq uq gap src.shell j L lo hi (origin src.monic src.origin nq src.marks j)).1
theorem on_boundaryEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) (cy:OnBoundary y) :
    G L j q xs A P y=(U j).eval y*factor L j q xs A y := by
  obtain ⟨uq,gap⟩:=XXZ.FusionPhysicalPositiveEndpoint.scaleEleven large thin
  obtain ⟨lo,hi,out⟩:=boundary_range cy
  have h:‖y‖≤(1/4:ℝ)⁻¹ := by norm_num;exact hi
  exact XXZ.FusionPhysicalPositiveEndpoint.on_ordinaryEleven src nq large thin lo hi
    (FusionPhysicalAnnulus.ordinary_on_annulus nq uq gap src.monic src.marks src.shell j y lo h out)
    (FusionPhysicalAnnulus.ordinary_on_annulus nq uq gap src.monic src.marks src.shell (j+2) y lo h out)
end XXZ.FusionPhysicalPositiveEndpoint
end

import XXZ.PhaseThreeRadiusStrict
import XXZ.PhaseThreeRadiusLabels


/-! Port of FusionPhysicalEvenEndpoint, FusionPhysicalEndpointSign:16–37,
    FusionPhysicalEndpointUnit:33–80, StepElevenSignsBound:15–55.
    The sign argument here needs only exclusion of the imaginary axis. -/

noncomputable section
open Polynomial Finset
namespace XXZ.FusionPhysicalEvenEndpoint
open FusionPhysicalAnnulus FusionPhysicalShallowShift FusionPhysicalRowInduction

/-- The strictly inner factors of the two shifted Baxter polynomials together
with the middle factors of the second one. Multiplicities are retained. -/
def factors (j:ℕ) (q:ℂ) (xs:Layers) : List ℂ :=
  tails q j xs ++ selected q (edge j) xs

def value (zs:List ℂ) : ℂ := (zs.map (fun a=>1+a)).prod

private theorem pairs_endpoint (zs:List ℂ) :
    (pairs zs).eval (-1)*zs.prod=(zs.map Neg.neg).prod*(value zs)^2 := by
  induction zs with
  | nil => simp [pairs,value]
  | cons a zs ih =>
    simp only [pairs,List.map_cons,List.prod_cons,eval_mul] at ih ⊢
    simp only [pair,eval_mul,eval_sub,eval_X,eval_C,eval_one,value,List.map_cons,List.prod_cons] at ih ⊢
    linear_combination -(1+a)^2*a*ih

private theorem bare_endpoint (h:ℕ) (q:ℂ) :
    (bareSum (2*h) q).eval (-1)= -4*(bareProd (2*h) q).eval (-1) := by
  let j:=2*h
  have hi:h∈range (j+1):=mem_range.mpr (by dsimp [j];omega)
  have hz:idx j h=0:=by dsimp [idx,j];ring
  have u:(U j).eval (-1)=0:=by simp [U,show Even j from ⟨h,by dsimp [j];omega⟩]
  have b:(bareD j h q)=1:=by simp [bareD,hz]
  change (bareSum j q).eval (-1)= -4*(bareProd j q).eval (-1)
  rw [bareSum,eval_finsetSum,sum_eq_single_of_mem h hi]
  · rw [bareProd,←mul_prod_erase _ _ hi,b,one_mul]
    simp [bareN,hz]
    ring
  · intro i mi ne
    have ni:idx j i≠0:=by dsimp [idx,j];omega
    simp [bareN,ni,u]

/-- The numerator is evaluated before division, so the identity also
applies when the two shifted Baxter evaluations vanish at the endpoint. -/
theorem cleared {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (h:ℕ) :
    (N (2*h) q A P xs).eval (-1)=
      -4*normConstant q (2*h) xs*(pairs (tails q (2*h) xs)).eval (-1)*
        (pairs (selected q (edge (2*h)) xs)).eval (-1)*(D L (2*h) q xs).eval (-1) := by
  let j:=2*h
  have u:(U j).eval (-1)=0:=by simp [U,show Even j from ⟨h,by dsimp [j];omega⟩]
  have ep:=endpoints src.monic src.degree src.reciprocal nq src.marks (edge j) (-1) (by norm_num)
  change (N j q A P xs).eval (-1)=
    -4*normConstant q j xs*(pairs (tails q j xs)).eval (-1)*
      (pairs (selected q (edge j) xs)).eval (-1)*(D L j q xs).eval (-1)
  simp only [N,D,shiftP,eval_mul,eval_add,eval_comp,eval_X,eval_C,u,zero_mul,zero_add]
  rw [show (bareSum j q).eval (-1)= -4*(bareProd j q).eval (-1) from bare_endpoint h q,ep]
  ring

private theorem nonzero {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (j:ℕ) :
    ∀z∈factors j q xs,z≠0 := by
  have each (e:ℤ) (r:ℤ × ℂ) (hr:r∈xs) : rootAt q e r≠0 := by
    apply mul_ne_zero (zpow_ne_zero _ nq)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (src.shell r hr).1)
  intro z mem
  simp only [factors,tails,selected,List.mem_append,List.mem_map,List.mem_filter] at mem
  rcases mem with ((⟨r,⟨hr,_⟩,rfl⟩|⟨r,⟨hr,_⟩,rfl⟩)|⟨r,⟨hr,_⟩,rfl⟩) <;> exact each _ r hr

theorem square {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (h:ℕ) (den:(D L (2*h) q xs).eval (-1)≠0) :
    (N (2*h) q A P xs).eval (-1)/(D L (2*h) q xs).eval (-1)*(factors (2*h) q xs).prod=
      2*(value (factors (2*h) q xs))^2 := by
  let j:=2*h
  let a:=tails q j xs
  let b:=selected q (edge j) xs
  have nz:=nonzero src nq j
  have an:(a.map Neg.neg).prod≠0:=by
    apply List.prod_ne_zero
    intro bad
    obtain ⟨w,hw,neg⟩:=List.mem_map.mp bad
    exact nz w (List.mem_append_left _ hw) (neg_eq_zero.mp neg)
  have bn:(b.map Neg.neg).prod≠0:=by
    apply List.prod_ne_zero
    intro bad
    obtain ⟨w,hw,neg⟩:=List.mem_map.mp bad
    exact nz w (List.mem_append_right _ hw) (neg_eq_zero.mp neg)
  rw [cleared src nq h,mul_div_cancel_right₀ _ den]
  change -4*((-2)*(a.map Neg.neg).prod*(b.map Neg.neg).prod)⁻¹*
    (pairs a).eval (-1)*(pairs b).eval (-1)*(a++b).prod=2*(value (a++b))^2
  simp only [value,List.map_append,List.prod_append]
  have x:=pairs_endpoint a
  have y:=pairs_endpoint b
  dsimp only [value] at x y
  have combine (u v c d i k z w : ℂ) (hi:i≠0) (hk:k≠0) (hx:u*c=i*z^2) (hy:v*d=k*w^2) :
      -4*((-2)*i*k)⁻¹*u*v*(c*d)=2*(z*w)^2 := by
    field_simp [hi,hk]
    linear_combination 4*v*d*hx+4*i*z^2*hy
  exact combine _ _ _ _ _ _ _ _ an bn x y

/-- Each layer above j occurs at both shifts. Its two q powers add to
twice the same integer. On layer j only the factor q times the root remains. -/
def deeper (q:ℂ) (j:ℕ) (xs:Layers) : ℂ :=
  (((xs.filter (fun r=>(j:ℤ)<r.1)).map (rootAt q (j:ℤ)))).prod

def middle (j:ℕ) (xs:Layers) : List ℂ :=
  (xs.filter (fun r=>r.1=(j:ℤ))).map Prod.snd

private theorem product_cons (j:ℕ) (q:ℂ) (r:ℤ × ℂ) (xs:Layers) :
    (factors j q (r::xs)).prod=
    (if (j:ℤ)-1<r.1 then rootAt q ((j:ℤ)-1) r else 1)*
    (if edge j<r.1 then rootAt q (edge j) r else 1)*
    (if r.1=edge j then rootAt q (edge j) r else 1)*(factors j q xs).prod := by
  simp only [factors,tails,selected,List.filter_cons,List.prod_append]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp_all <;> ring

theorem product (j:ℕ) {q:ℂ} (nq:q≠0) (xs:Layers) :
    (factors j q xs).prod=q^(middle j xs).length*(middle j xs).prod*(deeper q j xs)^2 := by
  induction xs with
  | nil => simp [factors,tails,selected,middle,deeper]
  | cons r xs ih =>
    rw [product_cons,ih]
    have id : (r.1-((j:ℤ)-1))+(r.1-edge j)=(r.1-(j:ℤ))+(r.1-(j:ℤ)) := by dsimp [edge];omega
    have t : rootAt q ((j:ℤ)-1) r*rootAt q (edge j) r=(rootAt q (j:ℤ) r)^2 := by
      unfold rootAt
      calc
        _ = q^((r.1-((j:ℤ)-1))+(r.1-edge j))*r.2^2 := by rw [zpow_add₀ nq];ring
        _ = _ := by rw [id,zpow_add₀ nq];ring
    by_cases lo:r.1<(j:ℤ)
    · have l : ¬(j:ℤ)-1<r.1 := by omega
      have v : ¬edge j<r.1 := by dsimp [edge];omega
      have m : r.1≠(j:ℤ):=by omega
      have e : r.1≠edge j:=by dsimp [edge];omega
      simp [not_lt.mpr lo.le,l,v,m,e,middle,deeper]
    by_cases mid:r.1=(j:ℤ)
    · simp [mid,middle,deeper,rootAt,edge,pow_succ]
      ring
    have high:(j:ℤ)<r.1:=by omega
    have l:(j:ℤ)-1<r.1:=by omega
    have cases : edge j<r.1 ∨ r.1=edge j:=by dsimp [edge];omega
    rcases cases with gt|eq
    · simp only [ite_eq_left l,ite_eq_left gt,ite_eq_right (ne_of_gt gt),mul_one,t,middle,deeper,List.filter_cons,
        decide_eq_true_eq,mid,high,ite_false,ite_true,List.map_cons,List.prod_cons]
      ring
    · have ng : ¬edge j<r.1:=by rw [eq];exact lt_irrefl _
      simp only [ite_eq_left l,ite_eq_right ng,ite_eq_left eq,mul_one,t,middle,deeper,List.filter_cons,
        decide_eq_true_eq,mid,high,ite_false,ite_true,List.map_cons,List.prod_cons]
      ring

open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalHoleCoincidence (PhysicalHoles)

def holes (J:ℂ[X]) := J /ₘ (X-1)
def unit (L j:ℕ) (q:ℂ) (A P J:ℂ[X]) (xs:Layers) : ℂ :=
  -((N j q A P xs /ₘ J).eval (-1))/(D L j q xs).eval (-1)

/-- The complete zero polynomial and its exact quotient are from the same
physical numerator, including when the endpoint itself is a multiple zero. -/
theorem physical {L h:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {s ε:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (row:PhysicalRow L (2*h) q A P xs s ε)
    (hole:PhysicalHoles (2*h) q A P xs s J) :
    (value (factors (2*h) q xs))^2=
      (q^(middle (2*h) xs).length * (middle (2*h) xs).prod)*
      (deeper q (2*h) xs)^2*(holes J).eval (-1)*unit L (2*h) q A P J xs := by
  obtain ⟨J',K,mon,_,rs,_,fac,_⟩:=FusionWronskianNormalized.normalized row
  have same:J'=J:=by
    rw [(IsAlgClosed.splits J').eq_prod_roots_of_monic mon,
      (IsAlgClosed.splits J).eq_prod_roots_of_monic hole.monic,rs,hole.complete]
  rw [same] at fac
  have d:(X-1)∣J:=by simpa using (dvd_iff_isRoot.mpr hole.positive_endpoint)
  obtain ⟨H,sc⟩:=d
  have ev:J.eval (-1)= -2*H.eval (-1):=by rw [sc];simp;ring
  have div:holes J=H:=by
    unfold holes
    rw [sc,mul_divByMonic_cancel_left _ (by simpa using (monic_X_sub_C (1:ℂ)))]
  have den: (D L (2*h) q xs).eval (-1)≠0:=by
    apply row.poles
    have pos:=row.positive
    have sm:=row.small
    simp only [FusionWronskianNormalized.Band,norm_neg,norm_one]
    exact ⟨by linarith,(one_le_inv₀ pos).mpr (by linarith)⟩
  have e:=square src nq h den
  rw [fac,eval_mul,ev,product (2*h) nq] at e
  rw [div,unit,fac,mul_divByMonic_cancel_left _ hole.monic]
  linear_combination -e/2

end XXZ.FusionPhysicalEvenEndpoint

namespace XXZ.FusionPhysicalEndpointSign
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalEvenEndpoint (factors value deeper middle holes)
open FusionPhysicalAdjacentTelescope (eval_marked)
theorem constant {q:ℂ} (j:ℕ) (xs:Layers) :
    FusionPhysicalLayerZero.constant q j xs= (-1:ℂ)^(middle j xs).length*(middle j xs).prod := by
  rw [FusionPhysicalLayerZero.constant,eval_marked]
  have eq:FusionPhysicalAnnulus.selected q j xs=middle j xs:=by
    simp only [FusionPhysicalAnnulus.selected,FusionPhysicalEvenEndpoint.middle]
    apply List.map_congr_left
    intro r hr
    have h:= (List.mem_filter.mp hr).2
    simp only [decide_eq_true_eq] at h
    simp [FusionPhysicalAnnulus.rootAt,h]
  rw [eq]
  induction middle j xs with
  | nil => simp
  | cons a zs ih => simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,zero_sub] at ih ⊢;rw [ih];ring

theorem nonzero_deeper {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (j:ℕ) : deeper q j xs≠0 := by
  apply List.prod_ne_zero
  intro z
  obtain ⟨r,hr,e⟩:=List.mem_map.mp z
  have non:r.2≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (src.shell r (List.mem_filter.mp hr).1).1)
  exact mul_ne_zero (zpow_ne_zero _ nq) non e

end XXZ.FusionPhysicalEndpointSign

open Complex Set Metric
namespace XXZ.FusionPhysicalEndpointUnit
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalAnnulus (N D)
open FusionPhysicalLayerZero (constant)
private theorem geometry {p u:ℂ} (pn:p≠0) (pb:‖p‖≤17/16) (gap:‖p-p⁻¹‖≤1/16)
    (unit:‖u-1‖≤1/4) :
    (‖p*u-1‖≤85/256 ∨ ‖p*u+1‖≤85/256) ∧ (p*u).re≠0 := by
  have t:‖p-1‖*‖p+1‖≤17/256:=calc
    _ = ‖p*(p-p⁻¹)‖:=by rw [←norm_mul]; congr 1; field_simp [pn]; ring
    _ ≤ (17/16:ℝ)*(1/16):=by rw [norm_mul]; exact mul_le_mul pb gap (norm_nonneg _) (by norm_num)
    _ = _:=by norm_num
  have d:2≤‖p-1‖+‖p+1‖:=by
    have a:=norm_sub_le (p+1) (p-1)
    rw [show p+1-(p-1)=2 by ring] at a
    norm_num at a
    linarith
  have close:‖p-1‖≤17/256 ∨ ‖p+1‖≤17/256:=by
    by_cases h:1≤‖p+1‖
    · left; exact (le_mul_of_one_le_right (norm_nonneg _) h).trans t
    · right; exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans t
  have shift:‖p*u-p‖≤(17/16:ℝ)*(1/4):=by
    rw [show p*u-p=p*(u-1) by ring,norm_mul]
    exact mul_le_mul pb unit (norm_nonneg _) (by norm_num)
  have result:‖p*u-1‖≤85/256 ∨ ‖p*u+1‖≤85/256:=by
    rcases close with h|h
    · left
      have a:=norm_add_le (p*u-p) (p-1)
      rw [show p*u-p+(p-1)=p*u-1 by ring] at a
      linarith
    · right
      have a:=norm_add_le (p*u-p) (p+1)
      rw [show p*u-p+(p+1)=p*u+1 by ring] at a
      linarith
  refine ⟨result,?_⟩
  intro bad
  rcases result with h|h
  · have a:=Complex.abs_re_le_norm (p*u-1)
    rw [sub_re,bad,one_re] at a
    norm_num at a
    linarith
  · have a:=Complex.abs_re_le_norm (p*u+1)
    rw [add_re,bad,one_re] at a
    norm_num at a
    linarith

/-- The physical unit is defined by exact polynomial division even when a hole
is precisely at -1. -/
def unitValue (L j:ℕ) (q:ℂ) (A P J:ℂ[X]) (xs:Layers):ℂ :=
  -((N j q A P xs /ₘ J).eval (-1))/(D L j q xs).eval (-1)

def argument (L j:ℕ) (q:ℂ) (A P J:ℂ[X]) (xs:Layers):ℂ :=
  constant q j xs*unitValue L j q A P J xs
theorem params_wideNineEleven {q:ℂ} (sz:‖q‖≤1/4294967296) :
    (256:ℝ)=256 ∧ ‖q‖*(256:ℝ)^2≤1/65536 ∧ 192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved (256:ℝ) q≤1:=by
  obtain ⟨thin,sm⟩:=XXZ.FusionPhysicalWiderBudget.tightNineEleven sz
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved (256:ℝ) q:=Real.sqrt_nonneg _
  exact ⟨rfl,thin,by linarith⟩
theorem unit_bound_wideNineEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (sz:‖q‖≤1/4294967296) (active:Active xs j) (holes:PhysicalHoles j q A P xs (1/(256:ℝ)) J) :
    ‖unitValue L j q A P J xs-1‖≤1/4 := by
  obtain ⟨large,thin,_⟩:=XXZ.FusionPhysicalEndpointUnit.params_wideNineEleven sz
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin active j le_rfl
  obtain ⟨J',K,mon,_,roots,_,fac,_,_,_,bound,_⟩:=FusionWronskianNormalized.normalized row
  have same:J'=J:=by
    rw [(IsAlgClosed.splits J').eq_prod_roots_of_monic mon,
      (IsAlgClosed.splits J).eq_prod_roots_of_monic holes.monic,roots,holes.complete]
  rw [same] at fac
  have hmem:(-1:ℂ)∈closure (FusionAnnularUnits.annulus (1/(256:ℝ))):=by
    apply subset_closure
    norm_num [FusionAnnularUnits.annulus,Metric.mem_ball,Metric.mem_closedBall]
  have est:=bound (-1) hmem
  unfold unitValue
  rw [fac,mul_divByMonic_cancel_left _ holes.monic]
  exact est.trans_eq (by norm_num)
theorem physical_wideNineEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (sz:‖q‖≤1/4294967296) (active:Active xs j) (holes:PhysicalHoles j q A P xs (1/(256:ℝ)) J) :
    (argument L j q A P J xs).re≠0 := by
  obtain ⟨large,thin,small⟩:=XXZ.FusionPhysicalEndpointUnit.params_wideNineEleven sz
  have unit:=XXZ.FusionPhysicalEndpointUnit.unit_bound_wideNineEleven src nq sz active holes
  have gap:‖constant q j xs-(constant q j xs)⁻¹‖≤1/16:=by
    cases j with
    | zero =>
      rw [Nat.cast_zero,FusionPhysicalLayerZero.at_origin src nq (sz.trans_lt (by norm_num))]
      norm_num
    | succ i =>
      simpa only [Nat.cast_succ,constant,←coeff_zero_eq_eval_zero,FusionPhysicalAdjacentTelescope.B,
        FusionPhysicalAnnulus.edge] using XXZ.FusionPhysicalLayerConstant.sixteenthNineEleven XXZ.StepElevenProduct.improved src nq large thin small i
  obtain ⟨_,nr⟩:=geometry (FusionPhysicalMarkedGrid.nonzero src _) (XXZ.FusionPhysicalMarkedGrid.layerNineEleven XXZ.StepElevenProduct.improved src nq large thin small j).2 gap unit
  exact nr
end XXZ.FusionPhysicalEndpointUnit

namespace XXZ.FusionPhysicalEvenEndpoint
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalShallowShift (Layers)

def quotient (q:ℂ) (j:ℕ) (xs:Layers) := value (factors j q xs) / deeper q j xs

theorem nonimaginary {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (sz:‖q‖≤1/4294967296) (active:Active xs j)
    (hole:PhysicalHoles j q A P xs (1/256) J) (ev:Even j)
    (nz:(holes J).eval (-1)≠0) :
    ((quotient q j xs)^2 / ((-q)^(middle j xs).length * (holes J).eval (-1))).re ≠ 0 := by
  have hz := FusionPhysicalEndpointUnit.physical_wideNineEleven src nq sz active hole
  have den := FusionPhysicalEndpointSign.nonzero_deeper src nq j
  obtain ⟨h,e⟩ := ev
  rw [←two_mul] at e
  subst j
  obtain ⟨large,thin,_⟩ := FusionPhysicalEndpointUnit.params_wideNineEleven sz
  have row := FusionPhysicalAllRows.allEleven src nq large thin active (2*h) le_rfl
  have id : (quotient q (2*h) xs)^2 /
        ((-q)^(middle (2*h) xs).length * (holes J).eval (-1)) =
      FusionPhysicalEndpointUnit.argument L (2*h) q A P J xs := by
    rw [quotient,div_pow,physical src nq row hole,
      FusionPhysicalEndpointUnit.argument,FusionPhysicalEndpointSign.constant]
    change _ = _ * unit L (2*h) q A P J xs
    rw [neg_pow]
    have hs : ((-1:ℂ)^(middle (2*h) xs).length)^2 = 1 := by
      rw [←pow_mul,mul_comm,pow_mul]
      norm_num
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ nq)) nz)).mpr
    apply (div_eq_iff (pow_ne_zero _ den)).mpr
    linear_combination -(q^(middle (2*h) xs).length * (middle (2*h) xs).prod *
      (deeper q (2*h) xs)^2 * (holes J).eval (-1) * unit L (2*h) q A P J xs)*hs
  rw [id]
  exact hz

end XXZ.FusionPhysicalEvenEndpoint
end


/-! Adapted from FusionPhysicalReadingUniqueness:20–57,
    FusionPhysicalRealBaxterRowSign:23–144, FusionPhysicalRealSignedPair:53–100
    and FusionPhysicalSelectedProduct.continuous. Use pointwise evaluation of
    the endpoint quotient itself. Both real factors are strictly positive
    by deformation along the interval [0,1]. -/

noncomputable section
open Complex Polynomial Set
namespace XXZ.FusionPhysicalReadingUniqueness
open FusionPhysicalShallowShift (actual Layers)
open FusionPhysicalRowInduction (Source Active)
private def ShellPair (r:ℤ × ℂ):Prop := 1/2≤‖r.2‖ ∧ ‖r.2‖≤2

private theorem incompatible {q:ℂ} (nq:q≠0) (sm:‖q‖≤1/8) {x y:ℤ × ℂ}
    (hx:ShellPair x) (hy:ShellPair y) (lt:x.1<y.1):actual q x≠actual q y := by
  intro eq
  have norm:‖q‖^x.1*‖x.2‖=‖q‖^y.1*‖y.2‖:=by simpa [actual] using congrArg norm eq
  have np:=norm_pos_iff.mpr nq
  have step:‖q‖^(y.1-x.1)≤‖q‖:=by
    simpa using zpow_le_zpow_right_of_le_one₀ np (show ‖q‖≤1 by linarith) (show (1:ℤ)≤y.1-x.1 by omega)
  have expid:‖q‖^y.1=‖q‖^x.1*‖q‖^(y.1-x.1):=by rw [←zpow_add₀ np.ne'];congr 1;omega
  rw [expid,mul_assoc] at norm
  have same:=mul_left_cancel₀ (zpow_ne_zero _ np.ne') norm
  have le:=mul_le_mul step hy.2 (norm_nonneg _) np.le
  linarith [hx.1]

theorem marking {L:ℕ} {q:ℂ} (nq:q≠0) (sm:‖q‖≤1/8) {A P R:ℂ[X]} {s t:Layers}
    (hs:Source L q A P s) (ht:Source L q A R t): s.Perm t := by
  classical
  have inj {x y:ℤ × ℂ} (hx:ShellPair x) (hy:ShellPair y) (h:actual q x=actual q y):x=y:=by
    rcases lt_trichotomy x.1 y.1 with l|e|l
    · exact False.elim (incompatible nq sm hx hy l h)
    · apply Prod.ext e
      unfold actual at h
      rw [e] at h
      exact mul_left_cancel₀ (zpow_ne_zero _ nq) h
    · exact False.elim (incompatible nq sm hy hx l h.symm)
  let pick (v:ℂ):ℤ × ℂ:=if h:∃r:ℤ × ℂ,ShellPair r ∧ actual q r=v then h.choose else (0,0)
  have back {r:ℤ × ℂ} (hr:ShellPair r):pick (actual q r)=r:=by
    have ex:∃x:ℤ × ℂ,ShellPair x ∧ actual q x=actual q r:=⟨r,hr,rfl⟩
    simp only [pick,dite_eq_left ex]
    exact inj ex.choose_spec.1 hr ex.choose_spec.2
  have fix {v:Layers} (ad:∀r∈v,ShellPair r):(v.map (actual q)).map pick=v:=by
    rw [List.map_map]
    calc
      _ = v.map id := List.map_congr_left (fun r hr=>back (ad r hr))
      _ = v := List.map_id _
  have p:(s.map (actual q)).Perm (t.map (actual q)):=Multiset.coe_eq_coe.mp (hs.marks.trans ht.marks.symm)
  simpa only [fix hs.shell,fix ht.shell] using p.map pick

end XXZ.FusionPhysicalReadingUniqueness

open scoped ComplexConjugate
open Complex Polynomial
namespace XXZ.FusionPhysicalRealBaxterRowSign

open FusionPhysicalShallowShift (Layers actual)
open FusionPhysicalAnnulus (edge rootAt tails selected)
open FusionPhysicalEvenEndpoint (factors value deeper middle)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalEndpointSign (nonzero_deeper)

private theorem mark_eval {A : ℂ[X]} (mon : A.Monic) {q : ℂ} {xs : Layers}
    (mark : FusionPhysicalShallowShift.Marks q xs A)
    (X : ℂ) : A.eval X=(xs.map (fun r => X-actual q r)).prod := by
  rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←mark]
  simp [Function.comp_def]
private def low (q:ℂ) (j:ℕ) (r:ℤ × ℂ) : ℂ :=
  if r.1≤(j:ℤ) then q^(edge j-r.1)/r.2 else 0
private def high (q:ℂ) (j:ℕ) (r:ℤ × ℂ) : ℂ :=
  if (j:ℤ)≤r.1 then q^(r.1-((j:ℤ)-1))*r.2 else 0
private def plus (v:ℤ × ℂ→ℂ) (xs:Layers) : ℂ := (xs.map (fun r=>1+v r)).prod
private def count (j:ℕ) (xs:Layers) := (xs.filter (fun r=>(j:ℤ)<r.1)).length

private theorem eval_all {q:ℂ} (nq:q≠0) {A P:ℂ[X]} {xs:Layers} {L:ℕ}
    (src:Source L q A P xs) (e:ℤ) :
    A.eval (-q^e)=plus (fun r=>q^(e-r.1)/r.2) xs:=by
  have divide:(xs.map (fun r=> -q^e-actual q r)).prod=
    (xs.map (fun r=>0-actual q r)).prod*plus (fun r=>q^(e-r.1)/r.2) xs:=by
    unfold plus
    rw [←List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro r hr
    have nz:r.2≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (src.shell r hr).1)
    simp only [actual,zpow_sub₀ nq]
    field_simp [nz,zpow_ne_zero r.1 nq]
    ring
  rw [←mark_eval src.monic src.marks,←mark_eval src.monic src.marks,src.origin,one_mul] at divide
  exact divide

private theorem value_cons (q:ℂ) (j:ℕ) (r:ℤ × ℂ) (xs:Layers) :
    value (factors j q (r::xs))=(1+high q j r)*
      (if (j:ℤ)<r.1 then 1+rootAt q (edge j) r else 1)*value (factors j q xs):=by
  simp only [value,factors,tails,selected,List.map_append,List.prod_append,List.filter_cons,
    decide_eq_true_eq,high,rootAt]
  split_ifs <;> first
    | (exfalso; unfold edge at *;omega)
    | simp only [List.map_cons,List.prod_cons,rootAt,add_zero,mul_one,one_mul]
  all_goals ring

private theorem identity (q:ℂ) (nq:q≠0) (j:ℕ) (xs:Layers) (nz:∀ r∈xs,r.2≠0):
    value (factors j q xs)*plus (low q j) xs*q^(count j xs)=
      deeper q j xs*plus (fun r=>q^(edge j-r.1)/r.2) xs*plus (high q j) xs:=by
  induction xs with
  | nil=>simp [factors,value,tails,selected,plus,deeper,count]
  | cons r xs ih=>
    have n:=nz r (by simp)
    have prev:=ih (fun a ha=>nz a (by simp [ha]))
    have single : (if (j:ℤ)<r.1 then 1+rootAt q (edge j) r else 1)*
        (1+low q j r)*(if (j:ℤ)<r.1 then q else 1)=
        (if (j:ℤ)<r.1 then rootAt q (j:ℤ) r else 1)*(1+q^(edge j-r.1)/r.2):=by
      by_cases h:(j:ℤ)<r.1
      · simp only [h,ite_true,low,not_le.mpr h,ite_false,add_zero,mul_one,rootAt,edge]
        rw [show r.1-((j:ℤ)+1)=(r.1-j)-1 by ring,
          show (j:ℤ)+1-r.1=1-(r.1-j) by ring,zpow_sub₀ nq _ 1,zpow_sub₀ nq 1 (r.1-j),zpow_one]
        field_simp [n,nq,zpow_ne_zero (r.1-j) nq]
        ring
      · simp [low,h,le_of_not_gt h]
    have dp:deeper q j (r::xs)=(if (j:ℤ)<r.1 then rootAt q j r else 1)*deeper q j xs:=by
      simp [deeper,List.filter_cons];split_ifs <;> simp
    have cp:q^(count j (r::xs))=(if (j:ℤ)<r.1 then q else 1)*q^(count j xs):=by
      simp [count,List.filter_cons];split_ifs <;> simp [pow_succ,mul_comm]
    rw [value_cons,dp,cp]
    change _*((1+low q j r)*plus (low q j) xs)*_= _*((1+q^(edge j-r.1)/r.2)*plus _ xs)*
      ((1+high q j r)*plus (high q j) xs)
    linear_combination (1+high q j r)*((if (j:ℤ)<r.1 then 1+rootAt q (edge j) r else 1)*
      (1+low q j r)*(if (j:ℤ)<r.1 then q else 1))*prev +
      (1+high q j r)*deeper q j xs*plus (fun r=>q^(edge j-r.1)/r.2) xs*plus (high q j) xs*single

private def conjugate (r:ℤ × ℂ):ℤ × ℂ:=(r.1,conj r.2)

private theorem closed {q:ℂ} (nq:q≠0) (qr:conj q=q) (sm:‖q‖≤1/8) {A P:ℂ[X]} {xs:Layers} {L:ℕ}
    (src:Source L q A P xs) (ar:A.map (starRingEnd ℂ)=A): (xs.map conjugate).Perm xs:=by
  have h:(xs.map conjugate).map (actual q)=(xs.map (actual q)).map conj:=by
    simp [List.map_map,Function.comp_def,actual,conjugate,qr]
  have sr:Source L q A P (xs.map conjugate):={src with
    marks:=by
      change ((List.map (actual q) (xs.map conjugate)):Multiset ℂ)=A.roots
      rw [h]
      change Multiset.map conj ((xs.map (actual q)):Multiset ℂ)=_
      rw [src.marks]
      exact ((IsAlgClosed.splits A).roots_map (starRingEnd ℂ)).symm.trans (congrArg Polynomial.roots ar)
    shell:=by
      intro r hr
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
      simpa [conjugate] using src.shell s hs }
  exact FusionPhysicalReadingUniqueness.marking nq sm sr src

private theorem plus_pos {xs:Layers} (cl:(xs.map conjugate).Perm xs) {v:ℤ × ℂ→ℂ}
    (sv:∀r,v (conjugate r)=conj (v r)) (small:∀r∈xs,‖v r‖<1):
    ∃a:ℝ,0<a ∧ plus v xs=(a:ℂ):=by
  classical
  let g (t:ℝ):ℂ:=(xs.map (fun r=>1+(t:ℂ)*v r)).prod
  have real (t:ℝ):conj (g t)=g t:=by
    simp only [g,map_list_prod,List.map_map]
    calc
      _ = ((xs.map conjugate).map (fun r=>1+(t:ℂ)*v r)).prod:=by
        simp [List.map_map,Function.comp_def,sv]
      _ = _ := (cl.map _).prod_eq
  have zero:g 0=1:=by simp [g]
  have one:g 1=plus v xs:=by simp [g,plus]
  have nz {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1):g t≠0:=by
    apply List.prod_ne_zero
    intro bad
    obtain ⟨r,hr,e⟩:=List.mem_map.mp bad
    have sc:‖(t:ℂ)*v r‖<1:=by
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (small r hr)
    have eq:(t:ℂ)*v r= -1:=by linear_combination e
    rw [eq] at sc
    norm_num at sc
  have cont:Continuous (fun t=>(g t).re):=by
    apply Complex.continuous_re.comp
    dsimp only [g]
    clear cl small g real zero one nz
    induction xs with
    | nil=>simp [continuous_const]
    | cons r xs ih=>
      simp only [List.map_cons,List.prod_cons]
      exact (continuous_const.add (continuous_ofReal.mul continuous_const)).mul ih
  have c0:(g 0).re=1:=by rw [zero];rfl
  have gt:0<(g 1).re:=by
    apply lt_of_not_ge
    intro hn
    obtain ⟨t,ht,h⟩:=intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) cont.continuousOn
      (show 0∈Set.Icc (g 1).re (g 0).re from ⟨hn,by rw [c0];norm_num⟩)
    apply nz ht
    have eq:=Complex.conj_eq_iff_re.mp (real t)
    change (g t).re=0 at h
    rw [←eq,h];norm_num
  exact ⟨(g 1).re,gt,one.symm.trans (Complex.conj_eq_iff_re.mp (real 1)).symm⟩

open FusionPhysicalEvenEndpoint (quotient)

theorem coefficient {q:ℝ} (qp:0<q) {L j:ℕ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L (q:ℂ) A P xs) (sm:‖(q:ℂ)‖≤1/2^200)
    (ar:A.map (starRingEnd ℂ)=A) :
    ∃c:ℝ,0<c ∧ quotient q j xs = ↑(c*(A.eval (-(q:ℂ)^(edge j))).re:ℝ) := by
  let a:=A.eval (-(q:ℂ)^(edge j))
  have nq:(q:ℂ)≠0:=by exact_mod_cast qp.ne'
  have qr:conj (q:ℂ)=(q:ℂ):=conj_ofReal _
  have small:q≤1/8:=by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos qp] at sm
    exact sm.trans (by norm_num)
  have cl:=closed nq qr (show ‖(q:ℂ)‖≤1/8 by simpa [Real.norm_eq_abs,abs_of_pos qp] using small) src ar
  have cap {i:ℤ} (hi:0 < i):‖(q:ℂ)^i‖≤q:=by
    rw [norm_zpow,norm_real,Real.norm_eq_abs,abs_of_pos qp]
    exact (zpow_le_zpow_right_of_le_one₀ qp (by linarith) (show (1:ℤ)≤ i by omega)).trans_eq (zpow_one _)
  obtain ⟨u,up,ue⟩:=plus_pos cl (v:=high q j)
    (by intro r;by_cases hh:(j:ℤ)≤r.1 <;> simp [high,conjugate,qr,hh]) (by
      intro r hr
      unfold high
      split_ifs with h
      · rw [norm_mul]
        have le:=mul_le_mul (cap (show 0<r.1-((j:ℤ)-1) by omega)) (src.shell r hr).2 (norm_nonneg _) qp.le
        linarith
      · simp)
  obtain ⟨d,dp,de⟩:=plus_pos cl (v:=low q j)
    (by intro r;by_cases hh:r.1≤(j:ℤ) <;> simp [low,conjugate,qr,hh]) (by
      intro r hr
      unfold low
      split_ifs with h
      · rw [norm_div,div_lt_one (lt_of_lt_of_le (by norm_num) (src.shell r hr).1)]
        exact (cap (show 0<edge j-r.1 by dsimp [edge];omega)).trans_lt (by linarith [(src.shell r hr).1])
      · simp)
  have ar':(a.re:ℂ)=a:=by
    apply Complex.conj_eq_iff_re.mp
    have e:=Polynomial.eval₂_at_apply (f:=starRingEnd ℂ) (p:=A) (r:=-(q:ℂ)^(edge j))
    simpa [a,←eval_map,ar,qr] using e.symm
  have eid:=identity (q:ℂ) nq j xs (fun r hr=>norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (src.shell r hr).1))
  rw [←eval_all nq src,de,ue] at eid
  have nd:=nonzero_deeper src nq j
  have dd:(d:ℂ)≠0:=by exact_mod_cast dp.ne'
  have split:value (factors j q xs)=deeper q j xs*a*(u:ℂ)/((d:ℂ)*(q:ℂ)^(count j xs)):=by
    apply (eq_div_iff (mul_ne_zero dd (pow_ne_zero _ nq))).mpr
    simpa only [mul_assoc,a] using eid
  refine ⟨u/(d*q^(count j xs)),div_pos up (mul_pos dp (pow_pos qp _)),?_⟩
  rw [quotient,split]
  push_cast
  change _=(_* (a.re:ℂ))
  rw [ar']
  field_simp

open Filter Topology

/-- A single marked Baxter root, expressed in units of q^j. The two strict
    cuts are separated from all permitted root radii. -/
private def factor (p : ℂ × ℂ) : ℂ :=
  (if ‖p.2‖ < 3 then 1+p.1*p.2 else 1) *
    (if ‖p.2‖ < 1/3 then (1+p.2/p.1)/p.2 else 1)

private theorem factor_at {q : ℂ} (nq : q≠0) (thin : ‖q‖≤1/8) (j : ℕ) (r : ℤ × ℂ)
    (shell : 1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    let z := actual q r/q^(j:ℤ)
    factor (q,z) =
      (1+high q j r) * (if (j:ℤ)<r.1 then (1+rootAt q (edge j) r)/rootAt q j r else 1) ∧
    ContinuousAt factor (q,z) := by
  dsimp only
  have id : actual q r/q^(j:ℤ)=rootAt q j r := by
    rw [actual,rootAt,zpow_sub₀ nq];ring
  rw [id]
  let z := rootAt q (j:ℤ) r
  have p := norm_pos_iff.mpr nq
  have powle (i : ℤ) (h : 1 ≤ i) : ‖q‖^i≤‖q‖ :=
    by simpa using zpow_le_zpow_right_of_le_one₀ p (show ‖q‖≤1 by linarith) h
  have rel : q*z = q^(r.1-((j:ℤ)-1))*r.2 := by
    rw [show r.1-((j:ℤ)-1)=1+(r.1-(j:ℤ)) by ring,zpow_add₀ nq,zpow_one,mul_assoc]
    rfl
  have con : ContinuousAt (fun p : ℂ × ℂ => 1+p.1*p.2) (q,z) :=
    continuousAt_const.add (continuousAt_fst.mul continuousAt_snd)
  have cn : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖) (q,z) := continuousAt_snd.norm
  rcases lt_trichotomy r.1 (j:ℤ) with lt|eq|gt
  · have large : 3 < ‖z‖ := by
      rw [show z=q^(r.1-j)*r.2 by rfl,norm_mul,norm_zpow]
      have one := powle ((j:ℤ)-r.1) (by omega)
      rw [show r.1-(j:ℤ)= -((j:ℤ)-r.1) by omega,zpow_neg,inv_mul_eq_div,lt_div_iff₀ (zpow_pos p _)]
      linarith [shell.1]
    constructor
    · change factor (q,z)=_
      simp [factor,-one_div,high,not_le.mpr lt,not_lt.mpr lt.le,not_lt.mpr large.le,
        show ¬‖z‖<1/3 by linarith]
    · apply (continuousAt_const (y:=(1:ℂ))).congr_of_eventuallyEq
      filter_upwards [cn.eventually (Ioi_mem_nhds large)] with v hv
      change 3 < ‖v.2‖ at hv
      simp [factor,-one_div,not_lt.mpr hv.le, show ¬‖v.2‖<1/3 by linarith]
  · have h : 1/3 < ‖z‖ ∧ ‖z‖ < 3 := by
      have e : z = r.2 := by simp [z,rootAt,eq]
      rw [e]; constructor <;> linarith [shell.1,shell.2]
    constructor
    · change factor (q,z)=_
      simp [factor,-one_div,high,h.2,not_lt.mpr h.1.le,eq.ge,not_lt.mpr eq.le,rel]
    · apply con.congr_of_eventuallyEq
      filter_upwards [cn.eventually (Ioo_mem_nhds h.1 h.2)] with v hv
      simp [factor,-one_div,hv.2,not_lt.mpr hv.1.le]
  · have small : ‖z‖ < 1/3 := by
      rw [show z=q^(r.1-j)*r.2 by rfl,norm_mul,norm_zpow]
      have b:=mul_le_mul (powle (r.1-j) (by omega)) shell.2 (norm_nonneg _) p.le
      linarith
    have nz : z≠0 := mul_ne_zero (zpow_ne_zero _ nq)
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) shell.1))
    constructor
    · have e : z/q=rootAt q (edge j) r := by
        unfold z rootAt edge
        rw [show r.1-((j:ℤ)+1)=(r.1-j)-1 by ring,zpow_sub₀ nq _ 1,zpow_one]
        ring
      change factor (q,z)=_
      simp only [factor,ite_eq_left small,ite_eq_left (show ‖z‖<3 by linarith),
        high,ite_eq_left gt.le,ite_eq_left gt,e,rel]
      rfl
    · have den : ContinuousAt (fun p : ℂ × ℂ => (1+p.2/p.1)/p.2) (q,z) :=
        (continuousAt_const.add (continuousAt_snd.div continuousAt_fst nq)).div continuousAt_snd nz
      apply (con.mul den).congr_of_eventuallyEq
      filter_upwards [cn.eventually (Iio_mem_nhds small)] with v hv
      change ‖v.2‖ < 1/3 at hv
      simp [factor,-one_div,hv,show ‖v.2‖<3 by linarith]

private theorem prod_eq {q : ℂ} (nq : q≠0) (thin : ‖q‖≤1/8) (j : ℕ) (xs : Layers)
    (sh : ∀ r ∈ xs, 1/2≤‖r.2‖ ∧ ‖r.2‖≤2) :
    quotient q j xs = (xs.map (fun r => factor (q,actual q r/q^(j:ℤ)))).prod := by
  induction xs with
  | nil => simp [quotient,deeper,value,factors,tails,selected]
  | cons r xs ih =>
    rw [List.map_cons,List.prod_cons,(factor_at nq thin j r (sh r (by simp))).1,
      ←ih (fun a ha => sh a (List.mem_cons_of_mem _ ha)),quotient,quotient,value_cons]
    by_cases h : (j:ℤ)<r.1 <;> simp [deeper,h,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem continuous {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {L:ℕ} (q:Y→ℂ) (A P:Y→ℂ[X]) (xs:Y→Layers) (src:∀y,Source L (q y) (A y) (P y) (xs y))
    (cq:Continuous q) (nq:∀y,q y≠0) (thin:∀y,‖q y‖≤1/8)
    (coeff:∀i,Continuous (fun y=>(A y).coeff i)) (j:ℕ) :
    Continuous (fun y=>quotient (q y) j (xs y)) := by
  classical
  refine Arithmetic.Exterior.descend A (fun y=>(src y).monic) (fun y=>(src y).degree) coeff _ ?_
  let f (p:Y × (Fin L→ℂ)) := ∏ i, factor (q p.1,p.2 i/(q p.1)^(j:ℤ))
  have id (p:Y × (Fin L→ℂ)) (hp:A p.1=∏ i, (X-C (p.2 i))) :
      quotient (q p.1) j (xs p.1)=f p := by
    rw [prod_eq (nq _) (thin _) _ _ (src _).shell]
    have roots := (src p.1).marks.trans (by rw [hp,Arithmetic.Exterior.roots_tuple])
    have pr := congrArg (fun m:Multiset ℂ => (m.map
      (fun v=>factor (q p.1,v/(q p.1)^(j:ℤ)))).prod) roots
    simpa [f,Finset.prod,Multiset.map_map,List.map_map,Function.comp_def] using pr
  intro p hp
  have cont:ContinuousAt f p:=by
    unfold f ContinuousAt
    apply tendsto_finsetProd
    intro i _
    have root:p.2 i∈(A p.1).roots := by rw [hp,Arithmetic.Exterior.roots_tuple];simp
    rw [←(src p.1).marks] at root
    obtain ⟨r,hr,eq⟩:=List.mem_map.mp (show p.2 i∈(xs p.1).map (actual (q p.1)) from root)
    have localc := (factor_at (nq p.1) (thin p.1) j r ((src p.1).shell r hr)).2
    rw [eq] at localc
    have pair : ContinuousAt (fun w : Y × (Fin L→ℂ) => w.2 i/(q w.1)^(j:ℤ)) p := by
      have den : ContinuousAt (fun w : Y × (Fin L→ℂ) => (q w.1)^(j:ℤ)) p :=
        ((cq.comp continuous_fst).continuousAt.zpow₀ _ (Or.inl (nq p.1)))
      exact ((continuous_apply i).comp continuous_snd).continuousAt.div den (zpow_ne_zero _ (nq p.1))
    exact localc.tendsto.comp ((cq.comp continuous_fst).continuousAt.prodMk pair).tendsto
  apply cont.continuousWithinAt.congr
  · exact fun v hv=>id v hv
  · exact id p hp

end XXZ.FusionPhysicalRealBaxterRowSign
end


/-! Assemble the two remaining scalar estimates on a path. The
    normalized endpoint used here is value/deeper. Its square is given
    by the even-row product identity, including multiple roots. -/

noncomputable section
open Polynomial Complex
open scoped ComplexConjugate

namespace XXZ.Arithmetic.Exterior.Window

open FusionPhysicalFrozenGrid (rowSize)
open FusionPhysicalFrozenShift (height)
open FusionPhysicalEvenEndpoint (quotient middle nonimaginary)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalShallowShift (Layers)

variable {n r : ℕ} {f : Fin (2*n) → ℤ}

theorem middle_size (j : ℕ) (v : Fin (2*n) → ℂ) :
    (middle j (layers f v)).length = rowSize f j := by
  simp only [middle,List.length_map,FusionPhysicalSmallerEndpoint.count_filter,layers,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,decide_eq_true_eq,rowSize]

variable {Y : Type} [TopologicalSpace Y] {s : Path n f Y} {a : ℝ} {t : Y}

private theorem real_anchor (ht : s.At a t) : (s.A t).map (starRingEnd ℂ) = s.A t := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨z,rfl⟩
  have v : ((s.A t).map (starRingEnd ℂ)).eval (conj (z:ℂ)) =
      conj ((s.A t).eval (z:ℂ)) := by rw [eval_map,eval₂_at_apply]
  rw [conj_ofReal,conj_eq_iff_re.mpr (ht.2 z)] at v
  exact v

theorem multiple {xs : Layers} (ht : s.At a t) (sm : ‖exp (-(a:ℂ))‖ ≤ 1/2^200)
    (src : Source (2*n) (exp (-s.η t)) (s.A t) (s.B t) xs) :
    ∃ c : ℝ, 0 < c ∧ quotient (exp (-s.η t)) (r+1) xs = ((c*s.E r t:ℝ):ℂ) := by
  have qr : (Real.exp (-a):ℂ) = exp (-(a:ℂ)) := by rw [ofReal_exp,ofReal_neg]
  have eq : exp (-s.η t) = (Real.exp (-a):ℂ) := by rw [ht.1,qr]
  rw [eq] at src
  rw [Path.E,sample,eq]
  obtain ⟨c,hc,h⟩ := FusionPhysicalRealBaxterRowSign.coefficient (j:=r+1)
    (Real.exp_pos (-a)) src (by rw [qr];exact sm) (real_anchor ht)
  refine ⟨c,hc,?_⟩
  rw [show FusionPhysicalAnnulus.edge (r+1) = ((r+1+1:ℕ):ℤ) by simp [FusionPhysicalAnnulus.edge],zpow_natCast] at h
  exact h

set_option maxHeartbeats 900000 in
theorem endpoint (n : ℕ) : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), Even (r+1) → 0 < height f (r+1) →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (s : Path n f Y) (a : ℝ) (x y : Y), s.At a x → s.At a y → 0 < a →
      ‖exp (-(a:ℂ))‖ ≤ 1/2^200 → ‖exp (-(a:ℂ))‖ < δ →
      Clear (cells f r) (s.row r x) → s.E r y ≠ 0 →
    ∃ F : Y → ℂ, Continuous F ∧ (∀ t, ∀ z ∈ (s.H r t).roots, z.im ≠ 0) ∧
      (∀ t, ((F t)^2 / ((-exp (-s.η t))^(rowSize f ((r:ℤ)+1)) *
        (s.H r t).eval (-1))).re ≠ 0) ∧
      (∃ c : ℝ, 0 < c ∧ F x = ((c*s.E r x:ℝ):ℂ)) ∧
      (∃ d : ℝ, 0 < d ∧ F y = ((d*s.E r y:ℝ):ℂ)) := by
  intro f r ev hr
  obtain ⟨δ,hδ,noreal⟩ := Angle.ordinary ev hr
  refine ⟨δ,hδ,?_⟩
  intro V _ _ _ _ s a x y hx hy _ tiny size clear _
  obtain ⟨mon,nr⟩ := noreal s a x hx size clear
  let q (t : V) := exp (-s.η t)
  choose v roots bounds using s.shell
  let xs (t : V) := layers f (v t)
  have nq (t : V) : q t ≠ 0 := exp_ne_zero _
  have sm (t : V) : ‖q t‖ ≤ 1/4294967296 := s.small t
  have src (t : V) : Source (2*n) (q t) (s.A t) (s.B t) (xs t) :=
    source (s.eq t) (roots t) (bounds t)
  have cq : Continuous q := continuous_exp.comp s.ce.neg
  refine ⟨fun t => quotient (q t) (r+1) (xs t),?_,nr,?_,
    multiple hx tiny (src x),multiple hy tiny (src y)⟩
  · exact FusionPhysicalRealBaxterRowSign.continuous q s.A s.B xs src cq nq
      (fun t => (sm t).trans (by norm_num)) s.ca (r+1)
  · intro t
    have h : FusionPhysicalEvenEndpoint.holes (s.K r t) = s.H r t := by
      simp only [FusionPhysicalEvenEndpoint.holes,Path.H,map_one]
    have nz : (FusionPhysicalEvenEndpoint.holes (s.K r t)).eval (-1) ≠ 0 := by
      rw [h]
      intro zero
      exact nr t (-1) ((mem_roots (mon t).ne_zero).mpr zero) (by simp)
    have hs : FusionPhysicalHoleCoincidence.PhysicalHoles
        (r+1) (q t) (s.A t) (s.B t) (xs t) (1/256) (s.K r t) :=
      Angle.holes (src t) (nq t) (sm t) hr
    have sq := nonimaginary (src t) (nq t) (sm t) (active (v t) hr) hs ev nz
    rw [show (middle (r+1) (xs t)).length = rowSize f ((r:ℤ)+1) by
      simpa only [Nat.cast_succ] using middle_size (f:=f) (r+1) (v t),h] at sq
    exact sq

theorem estimates (n : ℕ) : Estimates n := ⟨Angle.angular n,endpoint n⟩

end XXZ.Arithmetic.Exterior.Window

namespace XXZ.Arithmetic

/-- Uniform spectral radius bound at the constant in Step 11. -/
theorem radiusBound : RadiusBound :=
  Exterior.Window.radiusBound_of_estimates fun n _ => Exterior.Window.estimates n

end XXZ.Arithmetic
end

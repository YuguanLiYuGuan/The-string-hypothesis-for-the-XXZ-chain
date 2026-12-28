import XXZ.PhaseThreeRadiusImproved
/-! The auxiliary transfer function and the central Baxter equation.
    Ported from ../lean/XXZ/ (4.19), FusionPhysicalBasicTransfer through
    scalar_identity (omitting same_order), StepElevenTransfer lines 237–271,
    FusionPhysicalCentralBaxterRoots through feedback, FusionPhysicalColumnMarks
    through all_bounds, FusionPhysicalCentralRadial.zero_mark and
    StepElevenRadialBound lines 102–217. -/
noncomputable section
open Polynomial Set
namespace XXZ.FusionPhysicalBasicTransfer
open FusionPhysicalAnnulus
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalAdjacentTelescope (marked B)
open FusionPhysicalAngularDifference (negative frequency difference)
open FusionPhysicalAngularInverse (Angular)
open FusionAngularInverse (Shell)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalPositiveEndpoint (endpointNumerator endpointDenominator)
open FusionPhysicalTerminalRelation (reducedDenominator coefficient)
open FusionWidePhysical (V)
open FusionPhysicalAdjacentTelescope (pairs_split plus origin eval_marked)
open FusionPhysicalHoleCoincidence (prefactor)
open FusionPhysicalTerminalRelation (split_endpoint)
def band : Set ℂ := {y | 1/8≤‖y‖ ∧ ‖y‖≤8}

def rem (L i:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  C ((q^(edge i))^L)*marked (remaining q (edge i) xs)

def E (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  (C (q^((j:ℤ)+2))*X+1)*rem L j q xs*rem L (j+2) q xs

def den (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  E L j q xs*endpointNumerator L q (((j+2:ℕ):ℤ)+2)

/-- The rational continuation has precisely the numerator of the
adjacent-square multiplier. -/
def T (L j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) (y:ℂ) :=
  (FusionPhysicalAdjacentSquare.numerator L (j+2) q A P xs).eval y/(den L j q xs).eval y

private theorem denominator_factor (L j:ℕ) (q:ℂ) :
    FusionPhysicalAdjacentSquare.denominator L (j+2) q=
      endpointNumerator L q ((j:ℤ)+2)*endpointNumerator L q (((j+2:ℕ):ℤ)+2) := by
  rw [←show ((j+2:ℕ):ℤ)=(j:ℤ)+2 by omega]
  rfl

private theorem reduced_factor {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (y:ℂ) : (reducedDenominator L j q xs A).eval y=(B q j xs).eval y*(E L j q xs).eval y := by
  simp only [reducedDenominator,E,rem,shiftP,eval_comp,eval_mul,eval_add,eval_C,eval_one,eval_X]
  rw [show (j:ℤ)+2-1=edge j by unfold edge;ring,plus nq src.monic src.degree src.marks]
  dsimp only [B]
  ring

private theorem disks {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) (hz:z∈band) :
    (E L j q xs).eval z≠0 ∧
    (endpointNumerator L q ((j:ℤ)+2)).eval z≠0 ∧
    (endpointNumerator L q (((j+2:ℕ):ℤ)+2)).eval z≠0 ∧
    (FusionPhysicalAdjacentSquare.scale (j+2) q xs).eval z≠0 := by
  obtain ⟨lo,hi⟩:=hz
  have uq:‖q‖≤1:=by linarith
  have d (i:ℕ):=(FusionPhysicalAnnulus.denominator_nonzero (L:=L) (j:=i) nq uq gap src.shell z lo (by norm_num;exact hi))
  have unit (i:ℕ):(rem L i q xs).eval z≠0:=by
    have h:=d i
    rw [D,pairs_split,eval_mul,eval_mul,eval_C,eval_mul] at h
    have a:=left_ne_zero_of_mul h
    simpa only [rem,eval_mul,eval_C] using mul_ne_zero (left_ne_zero_of_mul a) (left_ne_zero_of_mul (right_ne_zero_of_mul a))
  have inner (e:ℤ) (p:1≤e) : ‖q^e*z‖<1 := by
    have v:=zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) uq p
    rw [zpow_one] at v
    rw [norm_mul,norm_zpow]
    have u:=mul_le_mul v hi (norm_nonneg z) (norm_nonneg q)
    linarith
  have test (e:ℤ) (p:1≤e) : (endpointNumerator L q e).eval z≠0:=by
    have a:=inner e p
    have neq:q^e*z≠1:=by intro b;rw [b,norm_one] at a;linarith
    simp only [endpointNumerator,eval_mul,eval_pow,eval_sub,eval_one,eval_C,eval_X,eval_ofNat]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr neq))
  have add:q^((j:ℤ)+2)*z+1≠0:=by
    intro zero
    have e:q^((j:ℤ)+2)*z= -1:=eq_neg_of_add_eq_zero_left zero
    have h:=inner ((j:ℤ)+2) (by omega)
    simp [e] at h
  have c:=left_ne_zero_of_mul (left_ne_zero_of_mul (prefactor (j:=j+2) (y:=1) src nq (by linarith) (by norm_num) (by norm_num)))
  have tailsnz:(pairs (tails q (j+2) xs)).eval z≠0:=by
    rw [pairs,eval_list_prod]
    apply List.prod_ne_zero
    rintro hz
    obtain ⟨f,hf,hf0⟩:=List.mem_map.mp hz
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hf
    have sm:‖a‖≤2*‖q‖:=(List.mem_append.mp ha).elim
      (fun b=>FusionPhysicalFirstUniform.deep_bound nq uq src.shell _ a b)
      (fun b=>FusionPhysicalFirstUniform.deep_bound nq uq src.shell _ a b)
    have neq:z≠a:=by intro e;rw [e] at lo;linarith
    have ne:1-a*z≠0:=by
      intro zero
      have p:=congrArg norm (sub_eq_zero.mp zero)
      rw [norm_one,norm_mul] at p
      nlinarith [mul_le_mul sm hi (norm_nonneg z) (by positivity : 0≤2*‖q‖)]
    exact mul_ne_zero (sub_ne_zero.mpr neq) ne (by simpa [FusionPhysicalAnnulus.pair] using hf0)
  refine ⟨?_,test _ (by omega),test _ (by omega),?_⟩
  · simpa only [E,eval_mul,eval_add,eval_C,eval_X,eval_one] using mul_ne_zero (mul_ne_zero add (unit j)) (unit (j+2))
  · simp only [FusionPhysicalAdjacentSquare.scale,eval_mul,eval_C]
    exact mul_ne_zero (mul_ne_zero (origin src.monic src.origin nq src.marks _) c) tailsnz

theorem den_off {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) (hz:z∈band) : (den L j q xs).eval z≠0 := by
  obtain ⟨e,_,w,_⟩:=disks (j:=j) src nq gap hz
  simpa only [den,eval_mul] using mul_ne_zero e w

theorem T_regular {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) {z:ℂ} (hz:z∈band) : AnalyticAt ℂ (T L j q A P xs) z := by
  obtain ⟨ne,_,nv,_⟩:=disks (j:=j) src nq gap hz
  exact ((FusionPhysicalAdjacentSquare.numerator L (j+2) q A P xs).differentiable.analyticAt z).div
    ((den L j q xs).differentiable.analyticAt z) (by simpa only [den,eval_mul] using mul_ne_zero ne nv)

theorem multiplier_regular {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) {z:ℂ} (hz:z∈band) :
    AnalyticAt ℂ (FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs) z := by
  obtain ⟨_,v,w,s⟩:=disks (j:=j) src nq gap hz
  exact ((FusionPhysicalAdjacentSquare.numerator L (j+2) q A P xs).differentiable.analyticAt z).div
    ((FusionPhysicalAdjacentSquare.denominator L (j+2) q*FusionPhysicalAdjacentSquare.scale (j+2) q xs).differentiable.analyticAt z)
      (by simpa only [denominator_factor,eval_mul] using mul_ne_zero (mul_ne_zero v w) s)

/-- The two continuations differ by a nowhere-vanishing rational function
throughout the closed wide annulus. Both sides may vanish. -/
theorem unit_factor {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) (hz:z∈band) :
    let unit:=((endpointNumerator L q ((j:ℤ)+2))*FusionPhysicalAdjacentSquare.scale (j+2) q xs).eval z/(E L j q xs).eval z
    unit≠0 ∧ T L j q A P xs z=unit*FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs z := by
  obtain ⟨e,v,w,s⟩:=disks (j:=j) src nq gap hz
  dsimp only
  simp only [eval_mul,T,den,FusionPhysicalAdjacentSquare.multiplier,denominator_factor,eval_mul]
  refine ⟨div_ne_zero (mul_ne_zero v s) e,?_⟩
  have alg (a b c d f:ℂ) (nb:b≠0) (nc:c≠0) (nd:d≠0) (nf:f≠0) :
      a/(f*c)=(b*d/f)*(a/(b*c*d)) := by field_simp [nb,nc,nd,nf]
  exact alg _ _ _ _ _ v w s e
private theorem scalar_transfer (p b e v w a g : ℂ) (np:p≠0) (nb:b≠0) (ne:e≠0)
    (nv:v≠0) (nw:w≠0) (square:(v/(b*(p*e)))⁻¹+g=b^2*(a/(v*w))) :
    a/(e*w)=p/b*(1+(v/(b*(p*e)))*g) := by
  calc
    _=((v/(b*(p*e)))⁻¹+g)*v/(b^2*e) := by rw [square];field_simp [nb,nv,ne,nw]
    _=_ := by rw [inv_div];field_simp [np,nb,ne,nv]

/-- On ordinary points this rational function has the physical transfer
ratio as its value. The extension removes both selected Baxter factors. -/
theorem on_ordinary {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) (hz:z∈band)
    (p:(B q j xs).eval z≠0) (b:(B q (j+2) xs).eval z≠0) :
    T L j q A P xs z=(B q j xs).eval z/(B q (j+2) xs).eval z*
      (1+V L q A ((j:ℤ)+2) z/V L q A (((j+2:ℕ):ℤ)+2) z) := by
  obtain ⟨e,v,w,_⟩:=disks (j:=j) src nq gap hz
  have raw:V L q A ((j:ℤ)+2) z=(endpointNumerator L q ((j:ℤ)+2)).eval z/
      ((B q (j+2) xs).eval z*((B q j xs).eval z*(E L j q xs).eval z)) := by
    rw [←reduced_factor src nq,←split_endpoint src nq]
    simp [V,endpointNumerator,endpointDenominator,shiftP]
  have ok (m:ℕ) (good:(endpointNumerator L q (m:ℤ)).eval z≠0) : q^(m:ℤ)*z≠1:=by
    intro eq
    apply good
    simp only [endpointNumerator,eval_mul,eval_pow,eval_sub,eval_C,eval_X,eval_one,eval_ofNat,eq,sub_self]
    simp
  have f:=FusionPhysicalAdjacentSquare.square (j:=j+2) src nq
    (ok _ (by simpa only [Nat.cast_add,Nat.cast_ofNat] using v))
    (by simpa only [show ((j+2+2:ℕ):ℤ)=((j+2:ℕ):ℤ)+2 by omega] using
      ok (j+2+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using w))
  simp only [Nat.cast_add,Nat.cast_ofNat,denominator_factor,eval_mul,raw] at f
  rw [T,den,eval_mul,raw,div_eq_mul_inv _ (V L q A _ z)]
  apply scalar_transfer _ _ _ _ _ _ _ p b e v w
  simpa only [Nat.cast_add,Nat.cast_ofNat] using f

theorem on_circles {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (gap:2*‖q‖<1/8) (hz:z∈band) (outside:‖z‖<1/2 ∨ 2<‖z‖) :
    T L j q A P xs z=(B q j xs).eval z/(B q (j+2) xs).eval z*
      (1+V L q A ((j:ℤ)+2) z/V L q A (((j+2:ℕ):ℤ)+2) z) := by
  have nb (i:ℕ) : (B q i xs).eval z≠0:=by
    rw [B,eval_marked]
    apply List.prod_ne_zero
    intro h
    obtain ⟨v,hv,eq⟩:=List.mem_map.mp h
    have shell:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell _ v hv
    rw [←sub_eq_zero.mp eq] at shell
    exact outside.elim (not_lt_of_ge shell.1) (not_lt_of_ge shell.2)
  exact on_ordinary src nq gap hz (nb _) (nb _)

private theorem scalar_identity (p t u b n g f v w s d e m:ℂ)
    (nt:t≠0) (nv:v≠0) (nw:w≠0) (ns:s≠0) (nd:d≠0) (ne:e≠0)
    (h:(t*u-f*b*n)*(s*d)*v=t*g*(p*e)) :
    p*(g/d*(m/(v*w*s)))=m/(e*w)*(u-f/t*b*n) := by
  have eq:u-f/t*b*n=g*(p*e)/(s*d*v) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero ns nd) nv)).mpr
    field_simp [nt]
    linear_combination h
  rw [eq];field_simp [nd,nv,nw,ns,ne]
theorem identityEleven {L j:ℕ} {q z:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) (sz:Shell z) :
    (B q j xs).eval z*difference L j q xs A P J z=
      T L j q A P xs z*((U (j+2)).eval z*(reciprocal (B q (j+2) xs)).eval z-
        frequency L j q xs J z*(B q (j+2) xs).eval z*negative L j q xs A P z) := by
  have gap:2*‖q‖<1/8:=by
    have h:8≤R^2:=by nlinarith [sq_nonneg (R-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg q),thin]
  have bandz:z∈band:=⟨by linarith [sz.1],by linarith [sz.2]⟩
  obtain ⟨e,v,w,s⟩:=disks (j:=j) src nq gap bandz
  have denZ:(D L (j+2) q xs).eval z≠0:=FusionPhysicalAnnulus.denominator_nonzero nq (by linarith [norm_nonneg q])
    gap src.shell z bandz.1 (by norm_num;exact bandz.2)
  have eq:=XXZ.FusionPhysicalTerminalRelation.clearedEleven src nq large thin ang sz
  have pt:=mul_ne_zero (origin src.monic src.origin nq src.marks j) (origin src.monic src.origin nq src.marks (j+2))
  have eq':=XXZ.FusionPhysicalAngularDifference.identityEleven src nq large thin ang sz
  rw [FusionPhysicalTerminalRelation.target_eq,reduced_factor src nq,coefficient,eval_mul] at eq
  rw [eq',FusionPhysicalAdjacentSquare.multiplier,denominator_factor,eval_mul,eval_mul,T,den,eval_mul,frequency]
  apply scalar_identity _ _ _ _ _ _ _ _ _ _ _ _ _ pt v w s denZ e
  simpa only [mul_assoc] using eq
theorem difference_zeroEleven {L j:ℕ} {q z:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ} {f:ℂ→ℂ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:FusionPhysicalPriorRow.Prior L (j+1) q A xs (1/R) J f)
    (active:0<FusionPhysicalSmallerEndpoint.d q (j+1) xs) (ang:Angular L (j+1) q A xs J)
    (lo:1/4≤‖z‖) (hi:‖z‖≤4) (zero:T L j q A P xs z=0) : difference L j q xs A P J z=0 := by
  have gap:2*‖q‖<1/8:=by
    have h:8≤R^2:=by nlinarith [sq_nonneg (R-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg q),thin]
  have hz:z∈band:=⟨by linarith,by linarith⟩
  obtain ⟨unit,prod⟩:=unit_factor (j:=j) src nq gap hz
  rw [prod] at zero
  rw [XXZ.FusionPhysicalAngularDifference.fixed_annulusEleven src nq large thin prior active ang lo hi,
    (mul_eq_zero.mp zero).resolve_left unit,mul_zero]
end XXZ.FusionPhysicalBasicTransfer
end
noncomputable section
open Polynomial Set Filter
namespace XXZ.FusionPhysicalCentralBaxterRoots
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAngularInverse (Angular logarithm middleRoots)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (phase Shell)
open FusionPhysicalAnnulus (selected edge Ordinary idx)
open FusionPhysicalAdjacentTelescope (B marked)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalFirstAngularIdentity (power)
open FusionWidePhysical (V)
open FusionWideEndpoint (shellFactor)
open FusionPhysicalFirstHoleLocation (central)
open FusionPhysicalAngularDifference (extend_shell phase_cont layer_product genericV)
open FusionPhysicalAnnulus (ev_ordinary)
open FusionPhysicalAdjacentTelescope (plus origin)

private def num (L:ℕ) (q:ℂ) (e:ℤ) (y:ℂ) := 2*(q^e*y-1)^(2*L+1)
private def coeff (L:ℕ) (q:ℂ) (e:ℤ) (A:ℂ[X]) (y:ℂ) :=
  num L q e y*(q^(-e)*y+1)*A.eval (q^(-2*e)*y)

private theorem algebra (n m h k a b c t f u v:ℂ)
    (hn:n≠0) (hk:k≠0) (ha:a≠0) (_hb:b≠0) (h₀:c≠0) (_hh:h≠0) (ht:t≠0) (hv:v≠0)
    (row:(m/(k*a*c))/(n/(h*c*b))= -f*(u/(t*v))) :
    f*u*(n*k*a)= -(t*v)*(m*h*b) := by
  field_simp [hn,hk,ha,h₀,ht,hv] at row
  linear_combination row

/-- The cancelled angular ratio remains valid at roots of the central
Baxter factor. Its two coefficients are polynomials in the probe y. -/
theorem cleared {L:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (sm:‖q‖<1/4) (ang:Angular L 0 q A xs J)
    {y:ℂ} (sy:Shell y) :
    power L q xs J y*(B q 1 xs).eval y*coeff L q 1 A y =
      -((B q 1 xs).coeff 0*(reciprocal (B q 1 xs)).eval y)*coeff L q (-1) A y := by
  have cont (e:ℤ) : Continuous (coeff L q e A):=by
    unfold coeff num
    fun_prop
  apply extend_shell ((((phase_cont ang.1).pow _).mul (B q 1 xs).continuous.continuousOn).mul (cont _).continuousOn)
    (((continuousOn_const.mul (reciprocal (B q 1 xs)).continuous.continuousOn).neg).mul (cont _).continuousOn) _ sy
  have rb:reciprocal (B q 1 xs)≠0:=mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (origin src.monic src.origin nq src.marks _)))
    (mt reverse_eq_zero.mp (FusionPhysicalAdjacentTelescope.marked_monic _).ne_zero)
  have inj: Function.Injective (fun z:ℂ=>q^(1:ℤ)*z):=fun _ _ h=>mul_left_cancel₀ (zpow_ne_zero _ nq) h
  filter_upwards [ev_ordinary nq A src.monic.ne_zero 1,(finite_setOfPred_isRoot rb).compl_mem_cofinite,
    inj.tendsto_cofinite (eventually_cofinite_ne (1:ℂ))] with z o nr free
  intro sz
  have nz:z≠0:=norm_pos_iff.mp (by linarith [sz.1])
  have hm:=o.1 0 (by decide)
  have hp:=o.1 1 (by decide)
  have a:=o.2 0 (by decide)
  have c:=o.2 1 (by decide)
  have b:=o.2 2 (by decide)
  rw [show idx 1 0=(-1:ℤ) by decide] at hm
  rw [show idx 1 1=(1:ℤ) by decide] at hp
  rw [show idx 1 0-1=(-2:ℤ) by decide] at a
  rw [show idx 1 1-1=(0:ℤ) by decide] at c
  rw [show idx 1 2-1=(2:ℤ) by decide] at b
  have cf:=c
  rw [plus nq src.monic src.degree src.marks] at cf
  have cz: (marked (selected q 0 xs)).eval z≠0:=right_ne_zero_of_mul (left_ne_zero_of_mul cf)
  have value:=ang.2.1 z sz
  change V L q A (-1) z/V L q A 1 z= -power L q xs J z*
    ((selected q 0 xs++selected q (edge 1) xs).map (shellFactor z)).prod at value
  rw [List.map_append,List.prod_append,central src nq sm nz cz,one_mul,layer_product (j:=1) src nq nz] at value
  have pn:num L q 1 z≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr free))
  apply algebra _ _ _ _ _ _ _ _ _ _ _ pn hm a b c hp (origin src.monic src.origin nq src.marks _) nr
  exact value

/-- At a true central root the two remaining coefficients cancel each
other by the physical Wronskian, and both are nonzero. -/
theorem feedback {L:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (sm:‖q‖<1/4) (ang:Angular L 0 q A xs J)
    {y:ℂ} (sy:Shell y) (az:A.eval y=0) :
    power L q xs J y*(B q 1 xs).eval y=(B q 1 xs).coeff 0*(reciprocal (B q 1 xs)).eval y := by
  have ap:=src.wronskian (q*y)
  have am:=src.wronskian (q⁻¹*y)
  rw [inv_mul_cancel_left₀ nq,←mul_assoc,←pow_two,az] at ap
  rw [mul_inv_cancel_left₀ nq,←mul_assoc,←pow_two,az] at am
  simp only [sub_zero,mul_zero,zero_mul,add_zero,zero_sub] at ap am
  have pos:‖q*y‖<1 := by rw [norm_mul];nlinarith [mul_le_mul_of_nonneg_left sy.2 (norm_nonneg q)]
  have big:1<‖q⁻¹*y‖:=by
    rw [norm_mul,norm_inv,inv_mul_eq_div,lt_div_iff₀ (norm_pos_iff.mpr nq)]
    linarith [sy.1]
  have pp:q*y≠1:=by intro e;rw [e,norm_one] at pos;linarith
  have mm:q⁻¹*y≠1:=by intro e;rw [e,norm_one] at big;linarith
  have hn: num L q 1 y≠0:=by
    simpa only [num,zpow_one] using (mul_ne_zero (by norm_num:(2:ℂ)≠0) (pow_ne_zero (2*L+1) (sub_ne_zero.mpr pp)))
  have hm:2*(q⁻¹*y-1)^(2*L+1)≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr mm))
  have ha:A.eval (q⁻¹^2*y)≠0:=by intro h;rw [h] at am;apply hm;simpa using am
  have h₀:q⁻¹*y+1≠0:=by
    intro eq
    have n:=congrArg norm (eq_neg_of_add_eq_zero_left eq)
    simp only [norm_neg,norm_one] at n
    linarith
  have left:coeff L q 1 A y≠0:=by
    unfold coeff
    apply mul_ne_zero (mul_ne_zero hn _) _
    · simpa using h₀
    · norm_num [zpow_neg] at *
      simpa only [inv_pow] using ha
  have opp:coeff L q (-1) A y= -coeff L q 1 A y:=by
    have mp:q^(-2*(1:ℤ))=q⁻¹^2:=by norm_num [inv_pow]
    have pp':q^(-2*(-1:ℤ))=q^2:=by norm_num
    unfold coeff num
    rw [mp,pp']
    norm_num only [neg_neg,zpow_neg_one,zpow_one]
    rw [am,ap]
    ring
  have val:=cleared src nq sm ang sy
  rw [opp,neg_mul_neg] at val
  exact mul_right_cancel₀ left val
end XXZ.FusionPhysicalCentralBaxterRoots
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalColumnMarks
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (selected edge rootAt)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalBaseRow (flip)

/-- Reflection of a physical marking sends the whole layer, including
all copies of each root, to the pointwise reciprocals at the opposite level. -/
theorem signed_layers {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (small:‖q‖<1/4) (e:ℤ) :
    (selected q (-e) xs).Perm ((selected q e xs).map Inv.inv) := by
  have inv:=FusionPhysicalBaseRow.reciprocal_roots src.monic src.degree src.origin src.reciprocal
  have mir:=FusionPhysicalBaseRow.reciprocal_marks nq small src.marks inv src.shell
  have drop (ys:Layers) : selected q (-e) (ys.map flip)=(selected q e ys).map Inv.inv := by
    induction ys with
    | nil => simp [selected]
    | cons a ys ih =>
      by_cases eq:a.1=e
      · simpa [selected,FusionPhysicalBaseRow.flip,List.filter_cons,eq,rootAt] using ih
      · have h:-a.1≠ -e := by omega
        simpa [selected,FusionPhysicalBaseRow.flip,List.filter_cons,eq,h,rootAt] using ih
  rw [←drop]
  exact ((mir.filter _).map _).symm

/-- A symmetric open annulus at a positive level gives the identical strict
annulus at its negative level. Level zero requires its own input. -/
theorem reflected_bound {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (small:‖q‖<1/4) (e:ℤ) {c:ℝ} (pc:0<c)
    (atE:∀ z∈selected q e xs, c<‖z‖ ∧ ‖z‖<c⁻¹) :
    ∀z∈selected q (-e) xs,c<‖z‖ ∧ ‖z‖<c⁻¹ := by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ((signed_layers src nq small e).mem_iff.mp hz)
  obtain ⟨lo,hi⟩:=atE w hw
  rw [norm_inv,lt_inv_comm₀ pc (pc.trans lo),inv_lt_inv₀ (pc.trans lo) pc]
  exact ⟨hi,lo⟩

theorem all_bounds {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (small:‖q‖<1/4) {c:ℝ} (pc:0<c)
    (nonnegative:∀ e:ℕ,∀z∈selected q e xs,c<‖z‖ ∧ ‖z‖<c⁻¹) :
    ∀a∈xs,c<‖a.2‖ ∧ ‖a.2‖<c⁻¹ := by
  intro a ha
  have m:a.2∈selected q a.1 xs:=List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simp⟩,by simp [rootAt]⟩
  by_cases pos:0≤a.1
  · exact nonnegative a.1.toNat _ (by simpa only [Int.toNat_of_nonneg pos] using m)
  · have eq:(-a.1).toNat=a.1.natAbs:=by omega
    have rev:-(a.1.natAbs:ℤ)=a.1:=by omega
    exact reflected_bound src nq small (a.1.natAbs:ℤ) pc (nonnegative a.1.natAbs) _ (by rw [rev];exact m)
end XXZ.FusionPhysicalColumnMarks
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalCentralRadial
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (selected edge rootAt)
open FusionPhysicalAdjacentTelescope (B marked)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAngularInverse (logarithm)
open FusionAngularInverse (phase Shell)
open FusionPhysicalSmallerEndpoint (d)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalInteriorHoleLocation (displacement)
open FusionPhysicalAdjacentTelescope (plus eval_marked)
private theorem zero_mark {L:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (hy:y∈selected q 0 xs) : A.eval y=0 := by
  have v:(marked (selected q 0 xs)).eval y=0:=by
    rw [eval_marked]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨y,hy,sub_self y⟩)
  have h:=plus nq src.monic src.degree src.marks 0 y
  simpa only [zpow_zero,one_mul,v,mul_zero,zero_mul] using h
private theorem power_boundsEleven {b p r:ℂ} (eq:p=b*r) (lo:15/16≤‖b‖)
    (hi:‖b‖≤17/16) (near:‖r-1‖≤1/768) : 9/10<‖p‖ ∧ ‖p‖<11/10 := by
  have low:=norm_sub_norm_le (1:ℂ) r
  have high:=norm_sub_norm_le r (1:ℂ)
  rw [norm_one,norm_sub_rev] at low
  rw [norm_one] at high
  rw [eq,norm_mul]
  constructor
  · have m:=mul_le_mul lo (show 767/768≤‖r‖ by linarith) (by norm_num) (norm_nonneg b)
    linarith
  · have m:=mul_le_mul hi (show ‖r‖≤769/768 by linarith) (norm_nonneg r) (by norm_num)
    linarith

/-- Central roots can only fail the smaller shell close to an exponent-two
root. If all such roots are inside the given interval, the physical middle
Wronskian identity rules out failure, even when the input lists have repeats. -/
theorem centralNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (second:∀z∈selected q (edge 1) xs,5/7<‖z‖ ∧ ‖z‖<7/5) :
    ∀y∈selected q 0 xs,2/3<‖y‖ ∧ ‖y‖<3/2 := by
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have sm:192*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1:=by linarith
  have qs:‖q‖<1/4:=by
    have t:=mul_le_mul_of_nonneg_left (show 8≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
    linarith
  have scale:16384*(XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^2<1/32:=by
    nlinarith only [mul_le_mul_of_nonneg_right small ep,small]
  have cb:=XXZ.FusionPhysicalMarkedGrid.layerNineEleven XXZ.StepElevenProduct.improved src nq large thin sm 2
  change 15/16≤‖(marked (selected q (edge 1) xs)).eval 0‖ ∧
    ‖(marked (selected q (edge 1) xs)).eval 0‖≤17/16 at cb
  rw [←coeff_zero_eq_eval_zero] at cb
  intro y hy
  have sy:Shell y:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell _ y hy
  obtain ⟨a,ha,_⟩:=List.mem_map.mp hy
  obtain ⟨ax,eq⟩:=List.mem_filter.mp ha
  have at0:a.1=0:=of_decide_eq_true eq
  have active:Active xs 1:=⟨a,ax,by change (1:ℤ)-1≤a.1;omega⟩
  obtain ⟨J,E,prior,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin active 0 (by decide)
  have act:=FusionPhysicalSmallerEndpoint.d_positive q 0 xs ⟨a,ax,by omega⟩
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin active 0 (by decide)
  have ny:y≠0:=norm_pos_iff.mp (by linarith [sy.1])
  have iy:‖y⁻¹‖≤R/2:=by
    rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr ny)]
    nlinarith [mul_le_mul_of_nonneg_left sy.1 (show 0≤R/2 by linarith)]
  let F:=phase (logarithm L 0 q xs J) y
  have near:‖F-y‖≤‖y‖/256:=displacement ny
    (XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) row prior act ny (by linarith [sy.2]) iy)
  have feedback:=FusionPhysicalCentralBaxterRoots.feedback src nq qs ang sy (zero_mark src nq hy)
  by_contra bad
  have boundary:‖y‖≤2/3 ∨ 3/2≤‖y‖:=by
    by_cases u:2/3<‖y‖
    · exact Or.inr (le_of_not_gt (fun l=>bad ⟨u,l⟩))
    · exact Or.inl (le_of_not_gt u)
  have sep (z:ℂ) (hz:z∈selected q (edge 1) xs):16384*(XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^2<‖y-z‖:=by
    obtain ⟨lo,hi⟩:=second z hz
    rcases boundary with l|h
    · have d:=norm_sub_norm_le z y
      rw [norm_sub_rev] at d
      linarith
    · linarith [norm_sub_norm_le y z]
  obtain ⟨no,ratio⟩:=XXZ.FusionPhysicalAdjacentMarkedRoot.ratioNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith)
    (show ‖y‖≤4 by linarith [sy.2]) (FusionPhysicalReciprocalRootDisk.twice_length q 1 xs) sep
  change F^(d q 0 xs)*(B q 1 xs).eval y=_ at feedback
  have f:F^(d q 0 xs)=(B q 1 xs).coeff 0*((reciprocal (B q 1 xs)).eval y/(B q 1 xs).eval y):=by
    rw [←mul_div_assoc]
    exact (eq_div_iff no).mpr feedback
  have bp:=power_boundsEleven f cb.1 cb.2 ratio
  rw [norm_pow] at bp
  rcases boundary with low|high
  · have ff:‖F‖≤3/4:=by linarith [norm_sub_norm_le F y]
    have p:=pow_le_pow_of_le_one (norm_nonneg F) (show ‖F‖≤1 by linarith) act
    rw [pow_one] at p
    linarith [bp.1]
  · have ff:4/3≤‖F‖:=by
      have d:=norm_sub_norm_le y F
      rw [norm_sub_rev] at d
      linarith [sy.2]
    have p:=pow_le_pow_right₀ (show 1≤‖F‖ by linarith) act
    rw [pow_one] at p
    linarith [bp.2]
/-- Improving every positive layer implies a strict interior bound on
the complete marking of the physical source. -/
theorem allNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (positive:∀j:ℕ,∀y∈selected q (edge j) xs,5/7<‖y‖ ∧ ‖y‖<7/5) :
    ∀a∈xs,2/3<‖a.2‖ ∧ ‖a.2‖<3/2 := by
  have qs:‖q‖<1/4:=by
    have t:=mul_le_mul_of_nonneg_left (show 8≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
    linarith
  have non (e:ℕ) (y:ℂ) (mem:y∈selected q e xs) : 2/3<‖y‖ ∧ ‖y‖<3/2:=by
    cases e with
    | zero => exact XXZ.FusionPhysicalCentralRadial.centralNineEleven src nq large thin small (positive 1) y mem
    | succ j =>
      have p:=positive j y (by simpa only [edge,Nat.cast_succ] using mem)
      constructor <;> linarith [p.1,p.2]
  have a:=FusionPhysicalColumnMarks.all_bounds (c:=2/3) src nq qs (by norm_num)
    (fun e z hz=>by simpa only [show (2/3:ℝ)⁻¹=3/2 by norm_num] using non e z hz)
  simpa only [show (2/3:ℝ)⁻¹=3/2 by norm_num] using a
end XXZ.FusionPhysicalCentralRadial
end

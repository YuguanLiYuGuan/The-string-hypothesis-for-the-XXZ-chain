import XXZ.PhaseThreeRadiusDifference
/-! The terminal row, ported from ../lean/XXZ/ (4.19).
    FusionPhysicalLayerZero, FusionPhysicalMarkedGrid through nonzero,
    FusionPhysicalTerminalRelation, StepElevenRow lines 457–561 and
    FusionPhysicalTerminalHole through terminal. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalLayerZero
open FusionPhysicalAnnulus FusionPhysicalShallowShift FusionPhysicalAdjacentTelescope
open FusionPhysicalBaseRow FusionPhysicalRowInduction

/-- Constant coefficient of the monic polynomial of the selected layer. -/
def constant (q : ℂ) (e : ℤ) (xs : Layers) : ℂ :=
  (marked (selected q e xs)).eval 0

private def plus (q : ℂ) (xs : Layers) : ℂ :=
  (xs.map fun r => if 0 < r.1 then -actual q r else 1).prod
private def minus (q : ℂ) (xs : Layers) : ℂ :=
  (xs.map fun r => if r.1 < 0 then -actual q r else 1).prod

theorem split (q : ℂ) (xs : Layers) :
    (xs.map fun r => -actual q r).prod =
      constant q 0 xs * plus q xs * minus q xs := by
  induction xs with
  | nil => simp [constant,marked,selected,plus,minus]
  | cons r xs ih =>
    rcases lt_trichotomy r.1 0 with hn|hz|hp
    · simp [constant,marked,selected,plus,minus,hn,hn.ne,not_lt.mpr hn.le] at ih ⊢
      rw [ih]; ring
    · simp [constant,marked,selected,plus,minus,hz,actual,rootAt] at ih ⊢
      rw [ih]; ring
    · simp [constant,marked,selected,plus,minus,hp,hp.ne',not_lt.mpr hp.le] at ih ⊢
      rw [ih]; ring

theorem flip_product (q : ℂ) (xs : Layers) :
    minus q (xs.map FusionPhysicalBaseRow.flip) = (plus q xs)⁻¹ := by
  induction xs with
  | nil => simp [plus,minus]
  | cons r xs ih =>
    by_cases h : 0 < r.1 <;>
      simp [plus,minus,FusionPhysicalBaseRow.flip,actual,h,zpow_neg,mul_comm,mul_assoc] at ih ⊢ <;>
      rw [ih]; simp

theorem at_origin {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (small:‖q‖<1/4) : constant q 0 xs=1 := by
  have perm := reciprocal_marks nq small src.marks
    (reciprocal_roots src.monic src.degree src.origin src.reciprocal) src.shell
  have totals : (xs.map fun r => -actual q r).prod=1 := by
    have ev := (IsAlgClosed.splits A).eval_eq_prod_roots_of_monic src.monic (0:ℂ)
    rw [←src.marks] at ev
    simpa [Function.comp_def,src.origin] using ev.symm
  have mirror : minus q xs=(plus q xs)⁻¹ := by
    exact (perm.map (fun r => if r.1<0 then -actual q r else 1)).prod_eq.symm.trans (flip_product q xs)
  have pos : plus q xs≠0 := by
    apply List.prod_ne_zero
    intro bad
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp bad
    split_ifs at eq with h
    · exact (neg_ne_zero.mpr (mul_ne_zero (zpow_ne_zero _ nq)
        (marked_nonzero src.monic src.origin src.marks r mem))) eq
    · exact one_ne_zero eq
  rwa [split,mirror,mul_assoc,mul_inv_cancel₀ pos,mul_one] at totals

end XXZ.FusionPhysicalLayerZero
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

/-- The target of the degree-d power equation on the row j=r+1. -/
def target (q:ℂ) (r:ℕ) (xs:Layers) : ℂ :=
  constant q r xs * constant q ((r:ℤ)+2) xs

theorem nonzero {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs) (e:ℤ) :
    constant q e xs≠0 := by
  rw [constant,eval_marked]
  apply List.prod_ne_zero
  intro mem
  obtain ⟨z,hz,zero⟩:=List.mem_map.mp mem
  have h:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell e z hz
  simp only [zero_sub,neg_eq_zero] at zero
  rw [zero] at h
  norm_num [FusionAnnularRemainder.InShell] at h
end XXZ.FusionPhysicalMarkedGrid
end
noncomputable section
open Polynomial Filter Set
namespace XXZ.FusionPhysicalTerminalRelation
open FusionPhysicalAnnulus
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAdjacentTelescope (B marked)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalAngularDifference (negative frequency)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionWidePhysical (V W)
open FusionAngularInverse (Shell phase)
open FusionPhysicalPositiveEndpoint (endpointNumerator endpointDenominator rowMultiplier)
open FusionPhysicalAngularDifference (genericV phi extend_shell shell_in phase_cont)
open FusionPhysicalAnnulus (ev_ordinary)
open FusionPhysicalAdjacentTelescope (degree_marked plus origin eval_marked)
open FusionPhysicalHoleCoincidence (prefactor)
open FusionPhysicalAdjacentSquare (safe)

theorem target_eq (q:ℂ) (j:ℕ) (xs:Layers) :
    target q (j+1) xs=(B q j xs).coeff 0*(B q (j+2) xs).coeff 0 := by
  simp only [target,FusionPhysicalLayerZero.constant,B,coeff_zero_eq_eval_zero,edge,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show (j:ℤ)+1+2=j+2+1 by ring]

theorem reciprocal_one : FusionReciprocalRemainder.reciprocal (1:ℂ[X])=1 := by
  have e : (1:ℂ[X]).reverse=1 := by simpa only [map_one] using (reverse_C (1:ℂ))
  simp [FusionReciprocalRemainder.reciprocal,e]

open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalAdjacentTelescope (rev_linear pairs_split)

/-- The denominator of the positive endpoint with the next marked
polynomial removed. The preceding marked polynomial remains in full. -/
def reducedDenominator (L j:ℕ) (q:ℂ) (xs:Layers) (A:ℂ[X]) : ℂ[X] :=
  (C (q^((j:ℤ)+2))*X+1)*shiftP q ((j:ℤ)+2-1) A*
    C ((q^(edge (j+2)))^L)*marked (remaining q (edge (j+2)) xs)

def coefficient (L j:ℕ) (q:ℂ) (xs:Layers) : ℂ[X] :=
  FusionPhysicalAdjacentSquare.scale (j+2) q xs*D L (j+2) q xs

theorem baxter_dvd {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) :
    B q j xs ∣ reducedDenominator L j q xs A := by
  have h : shiftP q (((j:ℤ)+2)-1) A=
      C ((q^(edge j))^L)*B q j xs*marked (remaining q (edge j) xs) := by
    apply Polynomial.funext
    intro y
    simp only [shiftP,eval_comp,eval_mul,eval_C,eval_X]
    rw [show (j:ℤ)+2-1=edge j by unfold edge;ring,plus nq src.monic src.degree src.marks]
    rfl
  unfold reducedDenominator
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _

theorem split_endpoint {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) :
    (endpointDenominator q ((j:ℤ)+2) A).eval y=
      (B q (j+2) xs).eval y*(reducedDenominator L j q xs A).eval y := by
  simp only [reducedDenominator,endpointDenominator,shiftP,eval_comp,eval_mul,eval_add,eval_C,eval_one,eval_X]
  rw [show (j:ℤ)+2+1=edge (j+2) by unfold edge;push_cast;ring,
    plus nq src.monic src.degree src.marks (edge (j+2)) y]
  dsimp only [B]
  ring

theorem split_row {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (ny:y≠0) :
    (rowMultiplier L (j+2) q xs).eval y=(coefficient L j q xs).eval y*
      (B q (j+2) xs).eval y*(reciprocal (B q (j+2) xs)).eval y := by
  have f:=origin src.monic src.origin nq src.marks (j+2)
  have h:(pairs (selected q (edge (j+2)) xs)).eval y =
      (B q (j+2) xs).eval y*((B q (j+2) xs).coeff 0*(reciprocal (B q (j+2) xs)).eval y) := by
    rw [pairs_split,eval_mul,reciprocal,eval_mul,eval_C]
    dsimp only [B] at f ⊢
    rw [rev_linear _ ny,mul_inv_cancel_left₀ f]
  simp only [rowMultiplier,coefficient,FusionPhysicalAdjacentSquare.scale,eval_mul,eval_C,h]
  ring

theorem assemble (p u w vm vp wj x f neg A c k N b r:ℂ)
    (nvp:vp≠0) (nvm:vm≠0) (na:A≠0) (nr:r≠0)
    (ang:vm/vp= -f*x*(b/r)) (minus:neg=u*(x*(1+wj/vm)))
    (sum:w=vm+wj+vp) (endp:vp=A/(b*c)) (mult:k*b*r*(u*w)=N) :
    (p*u*r-(p*f)*b*neg)*k*A=p*N*c := by
  have h:p*u*r-(p*f)*b*neg=p*u*r*(w/vp) := by
    have v:f*x*b= -(vm/vp)*r := by rw [ang];field_simp [nr]
    rw [minus,sum,show (p*f)*b*(u*(x*(1+wj/vm)))=(p*u)*(f*x*b)*(1+wj/vm) by ring,v]
    field_simp [nvp,nvm]
    ring
  rw [h,endp,div_div_eq_mul_div,←mult]
  field_simp [na]
/-- The cleared multiplier is nonzero on the physical shell, with no restriction
on the tails at deeper scales. -/
theorem off {L j:ℕ} {q z:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs) (nq:q≠0)
    (gap:2*‖q‖<1/4) (sz:Shell z) :
    (coefficient L j q xs).eval z≠0 ∧ (endpointNumerator L q ((j:ℤ)+2)).eval z≠0 := by
  have lo:1/4≤‖z‖:=by linarith [sz.1]
  have hi:‖z‖≤4:=by linarith [sz.2]
  have c:=left_ne_zero_of_mul (prefactor (j:=j+2) src nq gap lo hi)
  have den: (D L (j+2) q xs).eval z≠0:=FusionPhysicalAnnulus.denominator_nonzero nq (by linarith [norm_nonneg q])
    gap src.shell z lo (by norm_num;exact hi)
  have vac: q^((j:ℤ)+2)*z≠1 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (safe (j:=j+2) nq gap (by omega) hi).1
  simp only [coefficient,FusionPhysicalAdjacentSquare.scale,eval_mul,eval_C,
    endpointNumerator,eval_pow,eval_sub,eval_one,eval_ofNat,eval_X]
  rw [mul_assoc ((B q (j+2) xs).coeff 0)]
  exact ⟨mul_ne_zero (mul_ne_zero (origin src.monic src.origin nq src.marks _) c) den,mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr vac))⟩
/-- The right-hand side has the full marked factor as a polynomial divisor.
This identity holds on the entire closed shell, including exceptional Baxter
parameters; no division by a marked polynomial is used there. -/
theorem clearedEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) {z:ℂ} (sz:Shell z) :
    (target q (j+1) xs*(U (j+2)).eval z*(reciprocal (B q (j+2) xs)).eval z-
      (phase (logarithm L (j+1) q xs J) z)^(d q (j+1) xs)*(B q (j+2) xs).eval z*negative L j q xs A P z)*
      (coefficient L j q xs).eval z*(endpointNumerator L q ((j:ℤ)+2)).eval z =
    target q (j+1) xs*(N (j+2) q A P xs).eval z*(reducedDenominator L j q xs A).eval z := by
  have phaseReg:=phase_cont ang.1
  have nreg:ContinuousOn (negative L j q xs A P) {z:ℂ|Shell z}:=
    (XXZ.FusionPhysicalAngularDifference.negative_regularEleven src nq large thin).2.mono (Subset.trans shell_in subset_closure)
  apply extend_shell (f:=fun y=>(target q (j+1) xs*(U (j+2)).eval y*(reciprocal (B q (j+2) xs)).eval y-
      (phase (logarithm L (j+1) q xs J) y)^(d q (j+1) xs)*(B q (j+2) xs).eval y*negative L j q xs A P y)*
      (coefficient L j q xs).eval y*(endpointNumerator L q ((j:ℤ)+2)).eval y)
      (g:=fun y=>target q (j+1) xs*(N (j+2) q A P xs).eval y*(reducedDenominator L j q xs A).eval y)
      (((((continuousOn_const.mul (U (j+2)).continuous.continuousOn).mul (reciprocal (B q (j+2) xs)).continuous.continuousOn).sub (((phaseReg.pow _).mul (B q (j+2) xs).continuous.continuousOn).mul nreg)).mul
        (coefficient L j q xs).continuous.continuousOn).mul (endpointNumerator L q ((j:ℤ)+2)).continuous.continuousOn)
      ((continuousOn_const.mul (N (j+2) q A P xs).continuous.continuousOn).mul
        (reducedDenominator L j q xs A).continuous.continuousOn) _ sz
  have ord (n:ℕ):=ev_ordinary nq A src.monic.ne_zero n
  have vp:=genericV (L:=L) nq src.monic.ne_zero ((j:ℤ)+2)
  have vm:=genericV (L:=L) nq src.monic.ne_zero (-((j:ℤ)+2))
  have bmon:=FusionPhysicalAdjacentTelescope.marked_monic (selected q (edge (j+2)) xs)
  have nr:reciprocal (B q (j+2) xs)≠0:=mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (origin src.monic src.origin nq src.marks _))) (mt reverse_eq_zero.mp bmon.ne_zero)
  filter_upwards [(finite_setOfPred_isRoot nr).compl_mem_cofinite,ord (j+2),(@inv_injective ℂ _).tendsto_cofinite (ord j),
    (@inv_injective ℂ _).tendsto_cofinite (ord (j+2)),vp,vm] with y nonrev o oi oi' hp hm
  intro sy
  have lo:1/4≤‖y‖:=by linarith [sy.1]
  have hi:‖y‖≤4:=by linarith [sy.2]
  have ny:y≠0:=norm_pos_iff.mp (by linarith [sy.1])
  have a:=phi src nq ang sy
  have m:=XXZ.FusionPhysicalAngularDifference.neg_ordinaryEleven src nq large thin lo hi oi oi'
  rw [FusionPhysicalPreviousLayer.factor] at m
  have s:=FusionWidePhysical.split L j q y A
  rw [show ((j+2:ℕ):ℤ)=(j:ℤ)+2 by omega] at s
  have v:V L q A ((j:ℤ)+2) y=(endpointNumerator L q ((j:ℤ)+2)).eval y/
      ((B q (j+2) xs).eval y*(reducedDenominator L j q xs A).eval y) := by
    rw [←split_endpoint src nq]
    simp [V,endpointNumerator,endpointDenominator,shiftP]
  have w:=numerator_on_ordinary src.monic src.degree src.reciprocal nq src.wronskian src.marks y ny o
  have scalar:(coefficient L j q xs).eval y*(B q (j+2) xs).eval y*(reciprocal (B q (j+2) xs)).eval y*((U (j+2)).eval y*W L q A (j+2) y)=
      (N (j+2) q A P xs).eval y := by
    rw [←split_row src nq ny]
    simp only [rowMultiplier,eval_mul,eval_C]
    unfold Z at w
    linear_combination w
  have p0:=mul_ne_zero (origin src.monic src.origin nq src.marks j) (origin src.monic src.origin nq src.marks (j+2))
  have clean:target q (j+1) xs*frequency L j q xs J y=(phase (logarithm L (j+1) q xs J) y)^(d q (j+1) xs):= by
    rw [target_eq,frequency]
    exact mul_div_cancel₀ _ p0
  rw [←clean]
  exact assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm (left_ne_zero_of_mul (by
    rw [v,div_eq_mul_inv] at hp;exact hp)) nonrev a m s v scalar
theorem relationEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) {z:ℂ} (hz:z∈selected q (edge j) xs) :
    target q (j+1) xs*(U (j+2)).eval z*(reciprocal (B q (j+2) xs)).eval z=
      (phase (logarithm L (j+1) q xs J) z)^(d q (j+1) xs)*(B q (j+2) xs).eval z*negative L j q xs A P z := by
  have sz:Shell z:=FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell _ z hz
  have eq:=XXZ.FusionPhysicalTerminalRelation.clearedEleven src nq large thin ang sz
  have gap:2*‖q‖<1/4:=by
    have h:8≤R^2:=by nlinarith [sq_nonneg (R-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg q),thin]
  obtain ⟨h1,h2⟩:=off src nq gap sz
  obtain ⟨v,fac⟩:=baxter_dvd (j:=j) src nq
  have zero:(B q j xs).eval z=0:=by
    rw [B,eval_marked]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨z,hz,sub_self z⟩)
  rw [fac,eval_mul,zero,zero_mul,mul_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right h2)).resolve_right h1)
theorem terminal_relationEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) (empty:B q (j+2) xs=1) {z:ℂ} (hz:z∈selected q (edge j) xs) :
    target q (j+1) xs*(U (j+2)).eval z=
      (phase (logarithm L (j+1) q xs J) z)^(d q (j+1) xs)*negative L j q xs A P z := by
  simpa only [empty,reciprocal_one,eval_one,mul_one] using XXZ.FusionPhysicalTerminalRelation.relationEleven src nq large thin ang hz
end XXZ.FusionPhysicalTerminalRelation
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
/-- No marked root contributes above the terminal row. -/
theorem terminal_order {j:ℕ} {xs:Layers}
    (top:∀a∈xs,a.1≤(j:ℤ)-1) (q:ℂ) :
    order q j xs=if Even j then 1 else 0 := by
  induction xs with
  | nil => simp [order,FusionPhysicalAnnulus.tails,FusionPhysicalAnnulus.selected]
  | cons a xs ih =>
    have low:=top a (by simp)

    rw [← ih (fun b hb => top b (by simp [hb]))]
    simp [order, FusionPhysicalAnnulus.tails, FusionPhysicalAnnulus.selected,
      FusionPhysicalAnnulus.edge,
      show ¬ (j:ℤ)≤a.1 by omega, show ¬ (j:ℤ)+1<a.1 by omega,
      show a.1≠(j:ℤ)+1 by omega]
/-- A degree-zero monic polynomial cannot vanish at 1. Thus the terminal
case of odd depth is excluded, and the root at the even terminal depth is simple. -/
theorem terminal {j:ℕ} {xs:Layers} {s:ℝ} {q:ℂ} {A P J:ℂ[X]}
    (top:∀a∈xs,a.1≤(j:ℤ)-1) (holes:PhysicalHoles j q A P xs s J) :
    Even j ∧ J=X-1 ∧ J.roots={1} := by
  have deg:=holes.degree.trans (terminal_order top q)
  have dv:(X-C (1:ℂ))∣J:=dvd_iff_isRoot.mpr holes.positive_endpoint
  have low:=natDegree_le_of_dvd dv holes.monic.ne_zero
  rw [natDegree_X_sub_C] at low
  have even:Even j:=by
    by_contra odd
    rw [ite_eq_right odd] at deg
    omega
  rw [ite_eq_left even] at deg
  have eq:=eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C (1:ℂ)) holes.monic dv
    (by rw [natDegree_X_sub_C,deg])
  have roots:=roots_X_sub_C (1:ℂ)
  exact ⟨even,by simpa using eq,eq ▸ roots⟩
end XXZ.FusionPhysicalTerminalHole

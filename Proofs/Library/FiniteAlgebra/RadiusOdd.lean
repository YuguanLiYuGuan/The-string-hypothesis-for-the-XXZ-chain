import XXZ.PhaseThreeRadiusStrict
import Mathlib.Analysis.Real.Pi.Bounds
/-! The first and odd rows. Port of ../lean/XXZ/ (4.19) StepElevenCap,
    StepElevenOddBound lines 6–151, FusionPhysicalOddAngularZeros
    (power_grid, unique_target), FusionPhysicalFirstGrid through positive
    and StepElevenRadiusBound lines 4–88. The new interface only needs
    the actual error, so we omit the enlargement at the real anchor. -/
noncomputable section
namespace XXZ.StepElevenEndpoint

/-- At height one we use the empty selection. At any positive height the
cap keeps distinct angular cells disjoint. The old window is recovered
exactly on the real comparison fibre. -/
def cap (e:ℝ) (h:ℕ) := min ((11*e)^h) (if h=0 then (1:ℝ) else 11/32768)

theorem cap_le (e:ℝ) {h:ℕ} (hp:1≤h) : cap e h≤11/32768 := by
  rw [cap,ite_eq_right (by omega:h≠0)]
  exact min_le_right _ _
theorem loss_cap {e:ℝ} (en:0≤e) (es:744*e≤1) {h k:ℕ} (hp:1≤h) (le:h≤k) :
    loss e k≤5*cap e h:=by
  have low:=loss_small en es (hp.trans le)
  rw [cap,ite_eq_right (by omega:h≠0),mul_min_of_nonneg _ _ (by norm_num:0≤(5:ℝ))]
  apply le_min
  · by_cases one:k=1
    · rw [show h=1 by omega,pow_one]
      nlinarith
    rw [loss,ite_eq_right one]
    have a:=pow_le_pow_of_le_one (show 0≤2*e by positivity) (by linarith) le
    have b:=pow_le_pow_left₀ (show 0≤2*e by positivity) (show 2*e≤11*e by linarith) h
    linarith [pow_nonneg (show 0≤11*e by positivity) h]
  · nlinarith only [low,pow_le_pow_left₀ en (show e≤1/744 by linarith) 2]

end XXZ.StepElevenEndpoint
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalOddAngularZeros
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAnnulus (U edge)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalAngularDifference (frequency negative difference)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (Shell phase)
open FusionPhysicalBasicTransfer (T)
open FusionPhysicalAdjacentSquare (numerator)
open FusionWronskianRootShell (shell)
/-- Correction by the logarithm of the relative error gives a genuine root
of the power equation, with distance divided by the full angular degree. -/
theorem power_grid {F τ:ℂ} {d:ℕ} {ε:ℝ} (pos:0<d) (nz:τ≠0) (bound:‖F‖≤3)
    (small:ε≤1/2) (near:‖F^d/τ-1‖≤ε) :
    ∃ζ:ℂ,ζ^d=τ ∧ ‖F-ζ‖≤9*ε/(d:ℝ) := by
  let z:=F^d/τ
  have err:‖z-1‖≤ε:=near
  have zn:z≠0:=by intro h;rw [h,zero_sub,norm_neg,norm_one] at err;linarith
  have ep:0≤ε:=(norm_nonneg _).trans err
  have hl:=Complex.norm_log_one_add_half_le_self (err.trans small)
  rw [show 1+(z-1)=z by ring] at hl
  have pd:0<(d:ℝ):=by exact_mod_cast pos
  have ld:1≤(d:ℝ):=by exact_mod_cast pos
  let w:= -Complex.log z/(d:ℂ)
  have wn:‖w‖=‖Complex.log z‖/(d:ℝ):=by simp [w]
  have ww:‖w‖≤1:=by rw [wn,div_le_iff₀ pd];linarith
  have ed:=Complex.norm_exp_sub_one_le ww
  refine ⟨F*Complex.exp w,?_,?_⟩
  · have dc:(d:ℂ)≠0:=by exact_mod_cast pos.ne'
    have ex:(d:ℂ)*w= -Complex.log z:=by dsimp [w];field_simp
    rw [mul_pow,←Complex.exp_nat_mul,ex,Complex.exp_neg,Complex.exp_log zn]
    dsimp [z] at zn ⊢
    have fne: F^d≠0 := (div_ne_zero_iff.mp zn).1
    field_simp [fne,nz]
  · rw [show F-F*Complex.exp w= -(F*(Complex.exp w-1)) by ring,norm_neg,norm_mul]
    apply (mul_le_mul bound ed (norm_nonneg _) (by norm_num)).trans
    rw [wn,le_div_iff₀ pd]
    field_simp
    linarith
/-- A disk of radius 1/(16d) contains at most one target when the target
radii are at least 3/4. The proof uses the single-valued logarithm near 1. -/
theorem unique_target {d:ℕ} {a b F:ℂ} (act:0<d) (power:a^d=b^d) (blo:3/4≤‖b‖)
    (a_near:‖F-a‖≤1/(16*(d:ℝ))) (b_near:‖F-b‖≤1/(16*(d:ℝ))) : a=b := by
  have dp:0<(d:ℝ):=by exact_mod_cast act
  have dl:1≤(d:ℝ):=by exact_mod_cast act
  have dc:(d:ℂ)≠0:=by exact_mod_cast act.ne'
  have bp:0<‖b‖:=by linarith
  have bn:b≠0:=norm_pos_iff.mp bp
  have close:‖a-b‖≤1/(8*(d:ℝ)):=by
    have tri:‖a-b‖≤‖F-a‖+‖F-b‖:=by simpa only [dist_eq_norm,norm_sub_rev a F] using dist_triangle a F b
    calc _≤1/(16*(d:ℝ))+1/(16*(d:ℝ)):=tri.trans (add_le_add a_near b_near)
         _=1/(8*(d:ℝ)):=by ring
  let u:=a/b
  have eq:u^d=1:=by dsimp [u];rw [div_pow,power,div_self (pow_ne_zero _ bn)]
  have un:u≠0:=by intro h;rw [h,zero_pow act.ne'] at eq;exact zero_ne_one eq
  have rel:‖u-1‖≤1/(4*(d:ℝ)):=by
    rw [show u-1=(a-b)/b by dsimp [u];field_simp,norm_div]
    calc _ ≤ (1/(8*(d:ℝ)))/(3/4):=div_le_div₀ (by positivity) close (by norm_num) blo
         _ = (1/6)/(d:ℝ) := by ring
         _ ≤ (1/4)/(d:ℝ) := div_le_div_of_nonneg_right (by norm_num) dp.le
         _ = 1/(4*(d:ℝ)) := by ring
  have four:0<4*(d:ℝ):=by positivity
  have small:‖u-1‖≤1/2 :=rel.trans ((div_le_iff₀ four).mpr (by linarith))
  have hl:=Complex.norm_log_one_add_half_le_self small
  rw [show 1+(u-1)=u by ring] at hl
  have narrow:‖(d:ℂ)*Complex.log u‖≤1:=by
    rw [norm_mul,Complex.norm_natCast]
    rw [le_div_iff₀ four] at rel
    nlinarith only [rel,mul_le_mul_of_nonneg_left hl dp.le]
  have z:=abs_le.mp ((Complex.abs_im_le_norm _).trans narrow)
  have e:Complex.exp ((d:ℂ)*Complex.log u)=1:=by rw [Complex.exp_nat_mul,Complex.exp_log un,eq]
  have cut:=Complex.log_exp (x:=(d:ℂ)*Complex.log u) (by linarith only [z.1,Real.pi_gt_three])
    (by linarith only [z.2,Real.pi_gt_three])
  rw [e,Complex.log_one] at cut
  have zl:Complex.log u=0:=(mul_eq_zero.mp cut.symm).resolve_left dc
  have unit:=Complex.exp_log un
  rw [zl,Complex.exp_zero] at unit
  exact (div_eq_one_iff_eq bn).mp unit.symm
theorem row_powerNineEleven {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (odd:Odd (j+2)) (ang:Angular L (j+1) q A xs J)
    (pos:0<d q (j+1) xs) (sy:Shell y) (zero:difference L j q xs A P J y=0) :
    ∃ζ:ℂ,ζ^(d q (j+1) xs)=target q (j+1) xs ∧
      ‖phase (logarithm L (j+1) q xs J) y-ζ‖≤135*(StepElevenEndpoint.cap (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs))/(d q (j+1) xs:ℝ) := by
  let F:=phase (logarithm L (j+1) q xs J) y
  let v:=FusionPhysicalPositiveEndpoint.G L (j+2) q xs A P y
  let w:=negative L j q xs A P y
  let a:=(StepElevenEndpoint.cap (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs))
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have ord:=FusionPhysicalPreviousLayer.occupied_H later
  have bp:0≤11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=by positivity
  have bl:11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1:=by linarith
  have ep:0≤a:=by unfold a StepElevenEndpoint.cap;rw [ite_eq_right (by omega:H (j+2) xs≠0)];positivity
  have lim:a≤11/32768:=StepElevenEndpoint.cap_le _ ord
  have sm:5*a≤1/8:=by linarith
  have ends:=XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved src nq large thin (by linarith) later
    (y:=y) (by linarith [sy.1]) (by linarith [sy.2])
  simp only [U,ite_eq_right (Nat.not_even_iff_odd.mpr odd),eval_one] at ends
  have vp:‖v-1‖≤5*a:=ends.1.trans (StepElevenEndpoint.loss_cap en small ord (le_refl _))
  have wp:‖w-1‖≤5*a:=ends.2.trans (StepElevenEndpoint.loss_cap en small ord (by
    have ord':=FusionPhysicalEqualLayerCounts.next_order q j xs
    omega))
  have wlo:7/8≤‖w‖:=by
    have h:=norm_sub_norm_le (1:ℂ) w
    rw [norm_one,norm_sub_rev] at h
    linarith
  have wn:w≠0:=norm_pos_iff.mp (by linarith)
  have den:(B q j xs).coeff 0*(B q (j+2) xs).coeff 0=target q (j+1) xs:=by
    simp only [target,FusionPhysicalLayerZero.constant,B,edge,coeff_zero_eq_eval_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show (j:ℤ)+2+1=(j:ℤ)+1+2 by ring]
  have eq:v=F^(d q (j+1) xs)/target q (j+1) xs*w:=by
    simpa only [difference,frequency,den,sub_eq_zero,v,w,F] using zero
  have frac : F^(d q (j+1) xs)/target q (j+1) xs=v/w := (eq_div_iff wn).mpr eq.symm
  have tri:‖v-w‖≤‖v-1‖+‖w-1‖:=by
    simpa only [dist_eq_norm,norm_sub_rev (1:ℂ) w] using dist_triangle v (1:ℂ) w
  have near:‖F^(d q (j+1) xs)/target q (j+1) xs-1‖≤15*a:=by
    rw [frac,show v/w-1=(v-w)/w by field_simp,norm_div,div_le_iff₀ (norm_pos_iff.mpr wn)]
    nlinarith only [vp,wp,tri,mul_le_mul_of_nonneg_left wlo ep,ep]
  have fbound:‖F‖≤3:=by
    have disp:=FusionAngularInverse.displacement ang.1 sy
    have dlt:=norm_sub_norm_le F y
    change ‖F-y‖≤1/256 at disp
    linarith [sy.2]
  have tbound:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) (j+1)
  obtain ⟨ζ,eqz,close⟩:=power_grid pos (norm_pos_iff.mp (by linarith [tbound.1])) fbound (by linarith) near
  exact ⟨ζ,eqz,close.trans_eq (by dsimp [a];ring)⟩
/-- The same physical angular coordinate and the same finite target grid
work for all zeros of the two specified physical factors in their bands. -/
theorem physicalNineEleven {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (odd:Odd (j+2))
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∃J:ℂ[X],∃E:ℂ→ℂ,Prior L (j+1) q A xs (1/R) J E ∧ Angular L (j+1) q A xs J ∧
      ∀y:ℂ, y∈K.roots ∨ y∈shell (numerator L (j+2) q A P xs) (1/8) 8 →
      ∃ζ:ℂ,ζ^(d q (j+1) xs)=target q (j+1) xs ∧
        ‖phase (logarithm L (j+1) q xs J) y-ζ‖≤135*(StepElevenEndpoint.cap (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs))/(d q (j+1) xs:ℝ) := by
  obtain ⟨J,E,prior,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin later (j+1) (by omega)
  have act:0<d q (j+1) xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,dz⟩:=later
    exact ⟨a,ha,by omega⟩
  refine ⟨J,E,prior,ang,?_⟩
  obtain ⟨S,K',mon,deg,list,loc,_,_⟩:=XXZ.FusionPhysicalTransferZeroFactor.physicalNineEleven src nq large thin small later
  intro y hy
  rcases hy with root|root
  · obtain ⟨lo,hi⟩:=XXZ.FusionPhysicalInteriorHoleLocation.allNineEleven XXZ.StepElevenProduct.improved src nq large thin small holes y root
    exact XXZ.FusionPhysicalOddAngularZeros.row_powerNineEleven src nq large thin small later odd ang act ⟨by linarith,by linarith⟩
      (XXZ.FusionPhysicalAngularDifference.hole_fixedEleven src nq large thin prior act ang holes
        (by linarith) (by linarith) (isRoot_of_mem_roots root))
  · obtain ⟨lo,hi⟩:=loc y (list.symm ▸ root)
    have nr:(numerator L (j+2) q A P xs).eval y=0:=isRoot_of_mem_roots (Multiset.mem_filter.mp root).1
    have tz:T L j q A P xs y=0:=by rw [T,nr,zero_div]
    exact XXZ.FusionPhysicalOddAngularZeros.row_powerNineEleven src nq large thin small later odd ang act ⟨by linarith,by linarith⟩
      (XXZ.FusionPhysicalBasicTransfer.difference_zeroEleven src nq large thin prior act ang (by linarith) (by linarith) tz)
/-- The containing grid point is unique, for each zero, with the same
small error as in the existence result. -/
theorem physical_uniqueNineEleven {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (odd:Odd (j+2))
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∃J:ℂ[X],∃E:ℂ→ℂ,Prior L (j+1) q A xs (1/R) J E ∧ Angular L (j+1) q A xs J ∧
      ∀y:ℂ, y∈K.roots ∨ y∈shell (numerator L (j+2) q A P xs) (1/8) 8 →
      ∃!ζ:ℂ,ζ^(d q (j+1) xs)=target q (j+1) xs ∧
        ‖phase (logarithm L (j+1) q xs J) y-ζ‖≤135*(StepElevenEndpoint.cap (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs))/(d q (j+1) xs:ℝ) := by
  obtain ⟨J,E,p,ang,all⟩:=XXZ.FusionPhysicalOddAngularZeros.physicalNineEleven src nq large thin small later odd holes
  have act:0<d q (j+1) xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,its,ord⟩:=later
    exact ⟨a,its,by omega⟩
  have dp:0<(d q (j+1) xs:ℝ):=by exact_mod_cast act
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have small':=StepElevenEndpoint.cap_le (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (FusionPhysicalPreviousLayer.occupied_H later)
  have radius : 135*(StepElevenEndpoint.cap (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs))/(d q (j+1) xs:ℝ)≤1/(16*(d q (j+1) xs:ℝ)):=by
    calc _ ≤ (1/16)/(d q (j+1) xs:ℝ) := div_le_div_of_nonneg_right (by linarith only [small']) dp.le
         _ = _:=by ring
  refine ⟨J,E,p,ang,fun y root=>?_⟩
  obtain ⟨b,pb,close⟩:=all y root
  have mod':=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) (j+1)
  have bnorm:=congrArg norm pb
  rw [norm_pow] at bnorm
  have blo:3/4≤‖b‖:=by
    by_contra! bad
    have pw:=pow_le_pow_of_le_one (norm_nonneg b) (by linarith) act
    rw [pow_one] at pw
    linarith [mod'.1]
  refine ⟨b,⟨pb,close⟩,fun a ha=>?_⟩
  exact unique_target act (ha.1.trans pb.symm) blo (ha.2.trans radius) (close.trans radius)
end XXZ.FusionPhysicalOddAngularZeros
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalFirstGrid
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalMarkedGrid (target)
open FusionAngularInverse (phase Shell)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalFirstAngularIdentity (power)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalPositiveEndpoint (G)
theorem active {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {s:ℝ}
    (holes:PhysicalHoles 1 q A P xs s K) : Active xs 2 := by
  by_contra no
  have top:∀a∈xs,a.1≤((1:ℕ):ℤ)-1:=by intro a ha;by_contra h;exact no ⟨a,ha,by omega⟩
  exact (by decide : ¬Even 1) (FusionPhysicalTerminalHole.terminal top holes).1

theorem positive {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {s:ℝ}
    (holes:PhysicalHoles 1 q A P xs s K) : 0<d q 0 xs := by
  obtain ⟨a,ha,h⟩:=active holes
  exact FusionPhysicalSmallerEndpoint.d_positive _ _ _ ⟨a,ha,by omega⟩
theorem small_powerNineEleven {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (holes:PhysicalHoles 1 q A P xs (1/R) K) :
    (11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^(H 1 xs)≤11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q := by
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  simpa using pow_le_pow_of_le_one (by positivity : 0≤11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (by linarith : 11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1)
    (FusionPhysicalPreviousLayer.occupied_H (active holes))
/-- At every first-row zero, the physical power divided by the same row's
target is the regular positive endpoint. No coprimality is needed. -/
theorem residualNineEleven {L:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (holes:PhysicalHoles 1 q A P xs (1/R) K) :
    ∃J:ℂ[X], Angular L 0 q A xs J ∧ ∀y∈K.roots, Shell y ∧
      ‖(phase (logarithm L 0 q xs J) y)^(d q 0 xs)/target q 0 xs-1‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H 1 xs) := by
  have qs:‖q‖<1/4:=by
    have g:2≤R^2:=by nlinarith [sq_nonneg (R-1)]
    linarith [mul_le_mul_of_nonneg_left g (norm_nonneg q)]
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have tau:target q 0 xs=(B q 1 xs).coeff 0:=by
    change FusionPhysicalLayerZero.constant q 0 xs*FusionPhysicalLayerZero.constant q 2 xs=_
    rw [FusionPhysicalLayerZero.at_origin src nq qs,one_mul,coeff_zero_eq_eval_zero]
    rfl
  have nz:target q 0 xs≠0:=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) 0).1)
  obtain ⟨J,ang,all⟩:=XXZ.FusionPhysicalFirstAngularIdentity.allNineEleven src nq large thin small holes
  refine ⟨J,ang,fun y hy=>?_⟩
  obtain ⟨eq,lo,hi⟩:=all y hy
  have g:=XXZ.FusionPhysicalPositiveEndpoint.uniformSharp XXZ.StepElevenProduct.improved (j:=1) src nq large thin (by linarith)
    (active holes) (FusionPhysicalAngularDifference.in_closure (by linarith : 1/4≤‖y‖) (by linarith : ‖y‖≤4))
  rw [←tau] at eq
  change _=(phase (logarithm L 0 q xs J) y)^(d q 0 xs) at eq
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [←eq,mul_div_cancel_left₀ _ nz]
  simpa [FusionPhysicalAnnulus.U] using g
/-- Every actual first-row hole occupies a unique degree-d root of the moving target. -/
theorem physical_uniqueNineEleven {L:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (holes:PhysicalHoles 1 q A P xs (1/R) K) :
    ∃J:ℂ[X], Angular L 0 q A xs J ∧ ∀y∈K.roots,
      ∃!ζ:ℂ,ζ^(d q 0 xs)=target q 0 xs ∧
        ‖phase (logarithm L 0 q xs J) y-ζ‖≤1/(16*(d q 0 xs:ℝ)) := by
  obtain ⟨J,ang,res⟩:=XXZ.FusionPhysicalFirstGrid.residualNineEleven src nq large thin small holes
  have act:=positive holes
  have dp:0<(d q 0 xs:ℝ):=by exact_mod_cast act
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have high:=StepElevenEndpoint.loss_small en small (FusionPhysicalPreviousLayer.occupied_H (active holes))
  have sq:=pow_le_pow_left₀ en (show XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1/744 by linarith) 2
  have mod:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) 0
  have nz:target q 0 xs≠0:=norm_pos_iff.mp (by linarith [mod.1])
  refine ⟨J,ang,fun y hy=>?_⟩
  obtain ⟨shell,err⟩:=res y hy
  let F:=phase (logarithm L 0 q xs J) y
  have shift:=FusionAngularInverse.displacement ang.1 shell
  have bound:‖F‖≤3:=by
    dsimp [F]
    linarith [norm_sub_norm_le (phase (logarithm L 0 q xs J) y) y,shell.2]
  obtain ⟨b,pb,close⟩:=FusionPhysicalOddAngularZeros.power_grid act nz bound (by linarith : StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H 1 xs)≤1/2) err
  have radius:9*(StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H 1 xs))/(d q 0 xs:ℝ)≤1/(16*(d q 0 xs:ℝ)):=by
    calc _≤(1/16)/(d q 0 xs:ℝ):=div_le_div_of_nonneg_right (by linarith only [sq,high]) dp.le
         _=_:=by ring
  have bn:=congrArg norm pb
  rw [norm_pow] at bn
  have blo:3/4≤‖b‖:=by
    by_contra! bad
    have pw:=pow_le_pow_of_le_one (norm_nonneg b) (by linarith) act
    rw [pow_one] at pw
    linarith [mod.1]
  exact ⟨b,⟨pb,close.trans radius⟩,fun a ha=>
    FusionPhysicalOddAngularZeros.unique_target act (ha.1.trans pb.symm) blo ha.2 (close.trans radius)⟩
end XXZ.FusionPhysicalFirstGrid
end

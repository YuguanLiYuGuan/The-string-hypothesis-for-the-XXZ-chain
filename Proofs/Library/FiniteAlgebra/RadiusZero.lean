import XXZ.PhaseThreeRadiusNormalized
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Ported from ../lean/XXZ/ (4.19), FusionTwoSidedAnnularComparison
    and FusionTransferZeroFactor. Use Multiset.filter_congr on the denominator
    and Multiset.monotone_filter_right on the numerator when comparing degrees. -/
noncomputable section
open Complex Metric Set
namespace XXZ.FusionTwoSidedAnnularComparison
open FusionAnnularUnits (annulus)

def closedRing (s:ℝ) : Set ℂ := closedBall 0 s⁻¹ \ ball 0 s

private def moment (r:ℝ) (f:ℂ→ℂ) := ∮ z in C(0,r),z⁻¹*f z
private def mean (r:ℝ) (f:ℂ→ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*moment r f

private theorem param {r:ℝ} (nr:r≠0) (f:ℂ→ℂ) :
    moment r f=I*(∫ t:ℝ in (0)..2*Real.pi,f (circleMap 0 r t)) := by
  unfold moment circleIntegral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [deriv_circleMap,smul_eq_mul]
  have nz:circleMap 0 r θ≠0 := circleMap_ne_center nr
  field_simp

private theorem inverse {r:ℝ} (pr:0<r) (f:ℂ→ℂ) :
    mean r (fun y=>f y⁻¹)=mean r⁻¹ f := by
  rw [mean,mean,param pr.ne',param (inv_ne_zero pr.ne')]
  congr 2
  calc
    _=∫ t:ℝ in (0)..2*Real.pi,f (circleMap 0 r⁻¹ (2*Real.pi-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [circleMap_zero_inv,show 2*Real.pi-t= -t+2*Real.pi by ring,periodic_circleMap]
    _=_ := by
      simpa using intervalIntegral.integral_comp_sub_left (a:=0) (b:=2*Real.pi)
        (fun t=>f (circleMap 0 r⁻¹ t)) (2*Real.pi)

private theorem at_zero {r:ℝ} (pr:0<r) {f:ℂ→ℂ} (h:DifferentiableOn ℂ f (closedBall 0 r)) :
    mean r f=f 0 := by
  simpa only [mean,moment,sub_zero,smul_eq_mul] using
    (h.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (mem_ball_self pr : (0:ℂ)∈ball 0 r)

private theorem shared {r:ℝ} (pr:0<r) (lt:r<1) {f:ℂ→ℂ} (reg:DifferentiableOn ℂ f (closedRing r)) :
    mean r⁻¹ f=mean r f := by
  have lr:r≤r⁻¹ := lt.le.trans ((one_lt_inv₀ pr).mpr lt).le
  apply congrArg (fun x=>(2*(Real.pi:ℂ)*I)⁻¹*x)
  apply (show moment r⁻¹ f=moment r f from ?_)
  simpa only [moment,sub_zero,smul_eq_mul] using
    Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      pr lr countable_empty reg.continuousOn (fun y (hy:y∈(ball 0 r⁻¹ \ closedBall 0 r) \ ∅)=>by
        have on:DifferentiableOn ℂ f (ball 0 r⁻¹ \ closedBall 0 r) :=
          reg.mono (fun x hx=>⟨ball_subset_closedBall hx.1,fun h=>hx.2 (ball_subset_closedBall h)⟩)
        exact on.differentiableAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hy.1))

private theorem estimate {r b:ℝ} (pr:0<r) {f g:ℂ→ℂ}
    (hf:ContinuousOn f (sphere 0 r)) (hg:ContinuousOn g (sphere 0 r))
    (bound:∀z:ℂ,‖z‖=r → ‖f z-g z‖≤b) : ‖mean r f-mean r g‖≤b := by
  have nonzero:∀z∈sphere (0:ℂ) r,z≠0 := fun z hz=>norm_pos_iff.mp (by simpa [mem_sphere] using (show 0<dist z 0 from pr.trans_eq (mem_sphere.mp hz).symm))
  have invReg:ContinuousOn (Inv.inv:ℂ→ℂ) (sphere 0 r) := continuousOn_id.inv₀ nonzero
  have hfin:CircleIntegrable (fun z=>z⁻¹*f z) 0 r := (invReg.mul hf).circleIntegrable pr.le
  have hgin:CircleIntegrable (fun z=>z⁻¹*g z) 0 r := (invReg.mul hg).circleIntegrable pr.le
  rw [mean,mean,←mul_sub,moment,moment,←circleIntegral.integral_sub hfin hgin]
  have bn:=circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const pr.le
    (f:=fun z:ℂ=>z⁻¹*f z-z⁻¹*g z) (c:=0) (C:=r⁻¹*b) (fun z hz=>by
      have eq:‖z‖=r:=by simpa [mem_sphere] using hz
      rw [←mul_sub,norm_mul,norm_inv,eq]
      exact mul_le_mul_of_nonneg_left (bound z eq) (inv_nonneg.mpr pr.le))
  simpa only [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ pr.ne',one_mul] using bn

private theorem maximum {r:ℝ} (pr:0<r) {f:ℂ→ℂ} (reg:DifferentiableOn ℂ f (closedBall 0 r)) :
    ∃w:ℂ,‖w‖=r ∧ ∀z:ℂ,‖z‖≤r → ‖f z-1‖≤‖f w-1‖ := by
  have dc:DiffContOnCl ℂ (fun z=>f z-1) (ball 0 r):=
    (reg.mono closure_ball_subset_closedBall).diffContOnCl.sub (differentiable_const (1:ℂ)).diffContOnCl
  obtain ⟨w,edge,wm⟩:=Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.mpr pr) dc
  refine ⟨w,by simpa [mem_sphere] using frontier_ball_subset_sphere edge,?_⟩
  intro z hz
  apply wm
  rwa [closure_ball (0:ℂ) pr.ne',mem_closedBall,dist_zero_right]

private theorem half {s M:ℝ} (ps:0<s) {f:ℂ→ℂ}
    (reg:DifferentiableOn ℂ f (closedBall 0 (2*s)))
    (bound:∀z:ℂ,‖z‖≤2*s → ‖f z-f 0‖≤M) (z:ℂ) (hz:‖z‖=s) :
    ‖f z-f 0‖≤M/2 := by

  have maps:MapsTo f (ball 0 (2*s)) (closedBall (f 0) M) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm]
    exact bound _ ((by simpa [mem_ball] using ht : ‖t‖<2*s).le)
  have inside:z∈ball (0:ℂ) (2*s) := by simpa [mem_ball,hz] using (show s<2*s by linarith)
  have schr:=Complex.dist_le_div_mul_dist_of_mapsTo_ball (reg.mono ball_subset_closedBall) maps inside
  rwa [dist_eq_norm,dist_zero_right,hz,show M/(2*s)*s=M/2 by field_simp] at schr

/-- On the two inner circles H compares with X. On the corresponding two
outer circles it compares with Y in the inverse coordinate. Only Y(0) is
normalized. No inversion symmetry of H and no analytic logarithm are needed. -/
theorem uniform_bounds {H X Y:ℂ→ℂ} {s ε:ℝ} (ps:0<s) (ss:s≤1/4) (pe:0≤ε) (small:ε≤1/32)
    (reg:DifferentiableOn ℂ H (closedRing s)) (xr:DifferentiableOn ℂ X (closedBall 0 (2*s)))
    (yr:DifferentiableOn ℂ Y (closedBall 0 (2*s))) (y0:Y 0=1)
    (cmp:∀v:ℂ,‖v‖=s ∨ ‖v‖=2*s →
      ‖H v-X v‖≤ε*‖X v‖ ∧ ‖H v⁻¹-Y v‖≤ε*‖Y v‖) :
    ∀z∈closure (annulus s),‖H z-1‖≤16*ε := by
  have tri (a b c:ℂ):‖a-c‖≤‖a-b‖+‖b-c‖ := by simpa only [dist_eq_norm] using dist_triangle a b c
  have p2:0<2*s := by positivity
  have large:1<s⁻¹ := (one_lt_inv₀ ps).mpr (by linarith)
  have on {z:ℂ} (lo:s≤‖z‖) (hi:‖z‖≤ s⁻¹) : z∈closedRing s := by
    simpa [closedRing,mem_closedBall,mem_ball,not_lt] using And.intro hi lo
  have closed:IsClosed (closedRing s) := isClosed_closedBall.sdiff isOpen_ball
  have cl:closure (annulus s) ⊆ closedRing s := by
    apply closure_minimal _ closed
    intro z hz
    simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le] at hz
    exact on hz.2.le hz.1.le
  have dc:DiffContOnCl ℂ H (annulus s) := (reg.mono cl).diffContOnCl
  obtain ⟨x,xe,xmax⟩:=maximum p2 xr
  obtain ⟨y,ye,ymax⟩:=maximum p2 yr
  let M:=max ‖X x-1‖ ‖Y y-1‖
  have xb (z:ℂ) (hz:‖z‖≤2*s): ‖X z-1‖≤M := (xmax _ hz).trans (le_max_left _ _)
  have yb (z:ℂ) (hz:‖z‖≤2*s): ‖Y z-1‖≤M := (ymax _ hz).trans (le_max_right _ _)
  have xsize (z:ℂ) (hz:‖z‖≤2*s): ‖X z‖≤1+M := by linarith [norm_sub_norm_le (X z) (1:ℂ),norm_one (α:=ℂ),xb z hz]
  have ysize (z:ℂ) (hz:‖z‖≤2*s): ‖Y z‖≤1+M := by linarith [norm_sub_norm_le (Y z) (1:ℂ),norm_one (α:=ℂ),yb z hz]
  let e:=ε*(1+M)
  have approx (v:ℂ) (hv:‖v‖=s ∨ ‖v‖=2*s) : ‖H v-X v‖≤e ∧ ‖H v⁻¹-Y v‖≤e := by
    have low:‖v‖≤2*s:=by rcases hv with eq|eq <;> linarith
    exact ⟨(cmp _ hv).1.trans (mul_le_mul_of_nonneg_left (xsize _ low) pe),
      (cmp _ hv).2.trans (mul_le_mul_of_nonneg_left (ysize _ low) pe)⟩
  have inS : sphere (0:ℂ) s⊆closedBall 0 (2*s) := by
    intro z hz
    exact closedBall_subset_closedBall (by linarith : s≤2*s) (sphere_subset_closedBall hz)
  have xmean:=at_zero ps (xr.mono (closedBall_subset_closedBall (by linarith:s≤2*s)))
  have ymean:=at_zero ps (yr.mono (closedBall_subset_closedBall (by linarith:s≤2*s)))
  have hreg:ContinuousOn H (sphere 0 s) :=reg.continuousOn.mono (fun z h=>by
    have eq:‖z‖=s:=by simpa [mem_sphere] using h
    exact on eq.ge (by linarith))
  have ireg:ContinuousOn (fun z:ℂ=>H z⁻¹) (sphere 0 s) := by
    have invreg : ContinuousOn (Inv.inv : ℂ → ℂ) (sphere 0 s) :=
      continuousOn_id.inv₀ (fun z hz => by
        change z ≠ 0
        have eq : ‖z‖ = s := by simpa [mem_sphere] using hz
        exact norm_pos_iff.mp (ps.trans_eq eq.symm))
    apply reg.continuousOn.comp invreg
    intro z hz
    have eq : ‖z⁻¹‖ = s⁻¹ := by rw [norm_inv, show ‖z‖ = s by simpa [mem_sphere] using hz]
    exact on (by linarith) eq.le
  have p:=estimate ps hreg (xr.continuousOn.mono inS) (b:=e) (fun z hz=>(approx z (Or.inl hz)).1)
  have q:=estimate ps ireg (yr.continuousOn.mono inS) (b:=e) (fun z hz=>(approx z (Or.inl hz)).2)
  rw [xmean,norm_sub_rev] at p
  rw [inverse ps,shared ps (by linarith) reg,ymean,y0] at q
  have anchor:‖X 0-1‖≤2*e := by linarith [tri (X 0) (mean s H) 1]
  have xhalf (v:ℂ) (hv:‖v‖=s) : ‖X v-1‖≤M/2+3*e := by
    have d:=half ps xr (M:=M+‖X 0-1‖) (fun z hz=>by
      linarith [tri (X z) 1 (X 0),norm_sub_rev (1:ℂ) (X 0),xb _ hz]) v hv
    linarith [tri (X v) (X 0) 1]
  have yhalf (v:ℂ) (hv:‖v‖=s) : ‖Y v-1‖≤M/2 := by
    simpa only [y0] using half ps yr (M:=M) (fun z hz=>by simpa only [y0] using yb z hz) v hv
  have e0:0≤e:=mul_nonneg pe (by linarith [(norm_nonneg _).trans (xb x xe.le)])
  have allH (z:ℂ) (hz:z∈closure (annulus s)) : ‖H z-1‖≤M/2+4*e := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
      (dc.sub (differentiable_const (1:ℂ)).diffContOnCl) _ hz
    intro w hw
    rcases frontier_inter_subset _ _ hw with h|h
    · have hi:‖w‖=s⁻¹ := by simpa [mem_sphere] using frontier_ball_subset_sphere h.1
      have wi:‖w⁻¹‖=s := by rw [norm_inv,hi,inv_inv]
      have cmp':= (approx _ (Or.inl wi)).2
      rw [inv_inv] at cmp'
      change ‖H w-1‖≤_
      linarith [tri (H w) (Y w⁻¹) 1,yhalf _ wi]
    · have inn:=h.2
      rw [frontier_compl] at inn
      have wi:‖w‖=s:=by simpa [mem_sphere] using frontier_closedBall_subset_sphere inn
      change ‖H w-1‖≤_
      linarith [tri (H w) (X w) 1,(approx _ (Or.inl wi)).1,xhalf _ wi]
  have inside {v:ℂ} (lo:s<‖v‖) (hi:‖v‖<s⁻¹) : v∈closure (annulus s) := by
    apply subset_closure
    simpa [annulus,mem_ball,mem_closedBall,not_le] using And.intro hi lo
  have ix:=inside (v:=x) (by linarith) (by linarith)
  have iy:y⁻¹∈closure (annulus s) := by
    apply inside
    · rw [norm_inv,lt_inv_comm₀ ps (by linarith)];linarith
    · rw [norm_inv,inv_lt_inv₀ (by linarith) ps];linarith
  have xbound:‖X x-1‖≤M/2+5*e := by
    have c:=(approx _ (Or.inr xe)).1
    rw [norm_sub_rev] at c
    linarith [tri (X x) (H x) 1,allH _ ix]
  have ybound:‖Y y-1‖≤M/2+5*e := by
    have c:=(approx _ (Or.inr ye)).2
    rw [norm_sub_rev] at c
    linarith [tri (Y y) (H y⁻¹) 1,allH _ iy]
  have bm:M≤M/2+5*e:=max_le xbound ybound
  have posM:0≤M := (norm_nonneg _).trans (xb x xe.le)
  dsimp only [e] at bm
  have smallM:=mul_le_mul_of_nonneg_right small posM
  have m:11*M≤160*ε := by nlinarith
  intro z hz
  have b:=allH z hz
  dsimp only [e] at b
  nlinarith

end XXZ.FusionTwoSidedAnnularComparison
end
noncomputable section
open Polynomial Complex Metric Set
namespace XXZ.FusionTransferZeroFactor
open FusionWronskianRootShell (OnCircle Comparison FourCircles signed_count shell)
open FusionWronskianNormalized (Band)
open FusionWronskianNormalized (split rev_eval)
open FusionTwoSidedAnnularComparison (closedRing)

/-- On the four exterior test circles, compare the rational transfer
function with the ratio of the two consecutive monic marked polynomials. -/
structure Data (P B N D:ℂ[X]) (ε:ℝ) : Prop where
  pmon : P.Monic
  bmon : B.Monic
  pm : ∀z∈P.roots,1/2≤‖z‖ ∧ ‖z‖≤2
  bm : ∀z∈B.roots,1/2≤‖z‖ ∧ ‖z‖≤2
  den : ∀z:ℂ,1/8≤‖z‖ → ‖z‖≤8 → D.eval z≠0
  error : 0≤ε ∧ ε≤1/32
  near : ∀z:ℂ, ‖z‖=1/8 ∨ ‖z‖=1/4 ∨ ‖z‖=4 ∨ ‖z‖=8 →
    ‖(N.eval z/D.eval z)/(P.eval z/B.eval z)-1‖≤ε

private theorem polynomial_counts {P:ℂ[X]} (mon:P.Monic) (loc:∀z∈P.roots,1/2≤‖z‖ ∧ ‖z‖≤2)
    {r:ℝ} (rp:0<r) (side:r≤1/4 ∨ 4≤r) :
    OnCircle P.eval r (if r≤1/4 then 0 else (P.natDegree:ℤ)) := by
  classical
  have w:=FusionWronskianRootShell.polynomial_winding rp mon.ne_zero (fun z hz zero=>by
    obtain ⟨lo,hi⟩:=loc z ((mem_roots mon.ne_zero).mpr zero)
    rcases side with h|h <;> linarith)
  rcases side with h|h
  · have f:P.roots.filter (·∈ball (0:ℂ) r)=0:=Multiset.filter_eq_nil.mpr (by
      intro z hz ins
      simp only [mem_ball,dist_zero_right] at ins
      linarith [(loc z hz).1])
    rw [ite_eq_left h]
    simpa only [spectrumDiskCount,f,Multiset.card_zero,Nat.cast_zero] using w
  · have f:P.roots.filter (·∈ball (0:ℂ) r)=P.roots:=Multiset.filter_eq_self.mpr (by
      intro z hz
      simp only [mem_ball,dist_zero_right]
      linarith [(loc z hz).2])
    have deg:=(IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [ite_eq_right (show ¬r≤1/4 by linarith)]
    simpa only [spectrumDiskCount,f,deg] using w

private theorem compare {P B N D:ℂ[X]} {ε r:ℝ} (dat:Data P B N D ε) (c:r=1/8 ∨ r=1/4 ∨ r=4 ∨ r=8) :
    Comparison N D r (if r≤1/4 then 0 else (P.natDegree:ℤ)-B.natDegree) := by
  have ps:0<r:=by rcases c with e|e|e|e <;> rw [e] <;> norm_num
  have side:r≤1/4 ∨ 4≤r:=by rcases c with e|e|e|e <;> rw [e] <;> norm_num
  have a:=polynomial_counts dat.pmon dat.pm ps side
  have b:=polynomial_counts dat.bmon dat.bm ps side
  have d (z:ℂ) (hz:‖z‖=r):D.eval z≠0:=dat.den z
    (by rcases c with e|e|e|e <;> linarith) (by rcases c with e|e|e|e <;> linarith)
  refine ⟨d,fun z=>P.eval z/B.eval z,?_,fun z hz=>(dat.near z (hz ▸ c)).trans_lt (by linarith [dat.error.2])⟩
  by_cases small:r≤1/4 <;> simp only [small,ite_true,ite_false] at a b ⊢
  · simpa [OnCircle] using a.div b
  · exact a.div b

/-- The wide annulus contains precisely deg(P) - deg(B) transfer zeros.
This also proves that this degree difference is nonnegative. -/
theorem factor {P B N D:ℂ[X]} {ε:ℝ} (dat:Data P B N D ε) :
    ∃S K:ℂ[X], S.Monic ∧ S.natDegree+B.natDegree=P.natDegree ∧
      S.roots=shell N (1/8) 8 ∧ (∀z∈S.roots,1/4<‖z‖ ∧ ‖z‖<4) ∧
      N=S*K ∧ ∀z:ℂ,1/8≤‖z‖ → ‖z‖≤8 → K.eval z≠0 := by
  classical
  have inn:=compare dat (r:=1/8) (Or.inl rfl)
  have out:=compare dat (r:=8) (Or.inr (Or.inr (Or.inr rfl)))
  norm_num at inn out
  have i:=signed_count (by norm_num : 0<(1:ℝ)/8) inn
  have o:=signed_count (by norm_num : (0:ℝ)<8) out

  have dn : spectrumDiskCount D 0 (1/8) = spectrumDiskCount D 0 8 := by
    unfold spectrumDiskCount
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro z hz
    simp only [mem_ball,dist_zero_right]
    refine ⟨fun h => h.trans (by norm_num), fun h => ?_⟩
    exact lt_of_not_ge (fun h' => dat.den z h' h.le (isRoot_of_mem_roots hz))
  have nn : spectrumDiskCount N 0 (1/8) ≤ spectrumDiskCount N 0 8 :=
    Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h => ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 8) h)
  have non:B.natDegree≤P.natDegree:=by have a:=i.2;have b:=o.2;omega
  have row:FourCircles N D (1/8) (P.natDegree-B.natDegree):=by
    refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
    · intro r hr
      rcases hr with h|h <;> subst r
      · exact inn
      · norm_num
        exact (by simpa using compare dat (r:=1/4) (Or.inr (Or.inl rfl)))
    · intro r hr
      rcases hr with h|h <;> subst r <;> norm_num
      · simpa [Int.ofNat_sub non] using out
      · rw [Int.ofNat_sub non]
        have at4:=compare dat (r:=4) (Or.inr (Or.inr (Or.inl rfl)))
        norm_num at at4; exact at4
    · intro z hz lo hi
      exact dat.den z lo.le (by norm_num at hi;linarith) (isRoot_of_mem_roots hz)
  obtain ⟨S,K,mon,deg,roots,loc,fac,safe⟩:=split (by norm_num) row
  refine ⟨S,K,mon,by omega,by simpa using roots,?_,fac,?_⟩
  · intro z hz
    have h:=loc z hz
    norm_num at h
    exact h
  · intro z lo hi
    exact safe z ⟨lo,by norm_num;exact hi⟩

private theorem reverse_zero {F:ℂ[X]} (m:F.Monic) : F.reverse.eval 0=1 := by
  rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,m.leadingCoeff]

private theorem outer_eq {P B S:ℂ[X]} (eq:S.natDegree+B.natDegree=P.natDegree)
    {v:ℂ} (nv:v≠0) :
    P.reverse.eval v/(B.reverse.eval v*S.reverse.eval v)=P.eval v⁻¹/(B.eval v⁻¹*S.eval v⁻¹) := by
  rw [rev_eval _ nv,rev_eval _ nv,rev_eval _ nv,←eq,pow_add,
    show v^B.natDegree*B.eval v⁻¹*(v^S.natDegree*S.eval v⁻¹)=
      (v^S.natDegree*v^B.natDegree)*(B.eval v⁻¹*S.eval v⁻¹) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ nv) (pow_ne_zero _ nv))]

private theorem disk_regular {F:ℂ[X]} {z:ℂ} (mon:F.Monic) (loc:∀w∈F.roots,1/4<‖w‖ ∧ ‖w‖<4)
    (small:‖z‖≤1/4) : F.eval z≠0 ∧ F.reverse.eval z≠0 := by
  have safe (v:ℂ) (out:‖v‖≤1/4 ∨ 4≤‖v‖):F.eval v≠0:=by
    intro zero
    obtain ⟨l,u⟩:=loc v ((mem_roots mon.ne_zero).mpr zero)
    rcases out with h|h <;> linarith
  refine ⟨safe z (Or.inl small),?_⟩
  by_cases nz:z=0
  · rw [nz,reverse_zero mon];exact one_ne_zero
  · rw [rev_eval _ nz]
    apply mul_ne_zero (pow_ne_zero _ nz)
    apply safe _ (Or.inr ?_)
    rw [norm_inv,←one_div,le_div_iff₀ (norm_pos_iff.mpr nz)]
    linarith

/-- After division by the monic polynomial of *all actual transfer
zeros*, the remaining factor is close to one on the entire annulus. -/
theorem normalized {P B N D:ℂ[X]} {ε:ℝ} (dat:Data P B N D ε) :
    ∃S K:ℂ[X], S.Monic ∧ S.natDegree+B.natDegree=P.natDegree ∧ S.roots=shell N (1/8) 8 ∧
      (∀z∈S.roots,1/4<‖z‖ ∧ ‖z‖<4) ∧ N=S*K ∧
      ∀z∈closure (FusionAnnularUnits.annulus (1/8)), ‖K.eval z/D.eval z-1‖≤16*ε := by
  obtain ⟨S,K,mon,degs,roots,loc,eq,safe⟩:=factor dat
  refine ⟨S,K,mon,degs,roots,loc,eq,?_⟩
  let X₀:=fun z:ℂ=>P.eval z/(B.eval z*S.eval z)
  let X₁:=fun z:ℂ=>P.reverse.eval z/(B.reverse.eval z*S.reverse.eval z)
  have bm:∀w∈B.roots,1/4<‖w‖ ∧ ‖w‖<4:=fun w h=>⟨by linarith [(dat.bm w h).1],by linarith [(dat.bm w h).2]⟩
  have disk (z:ℂ) (small:z∈closedBall (0:ℂ) (2*(1/8:ℝ))) :
      (B.eval z≠0 ∧ B.reverse.eval z≠0) ∧ S.eval z≠0 ∧ S.reverse.eval z≠0:=by
    simp only [mem_closedBall,dist_zero_right] at small
    exact ⟨disk_regular dat.bmon bm (by linarith),disk_regular mon loc (by linarith)⟩
  have yr:X₁ 0=1:=by simp only [X₁,reverse_zero mon,reverse_zero dat.bmon,reverse_zero dat.pmon,mul_one,div_one]
  refine FusionTwoSidedAnnularComparison.uniform_bounds (s:=1/8) (H:=fun z=>K.eval z/D.eval z)
    (X:=X₀) (Y:=X₁) (by norm_num) (by norm_num) dat.error.1 dat.error.2 ?_ ?_ ?_ yr ?_
  · exact K.differentiable.differentiableOn.div D.differentiable.differentiableOn (fun z hz=>by
      simp only [closedRing,mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hz
      exact dat.den z hz.2 (by norm_num at hz;exact hz.1))
  · exact P.differentiable.differentiableOn.div (B.differentiable.differentiableOn.mul
      S.differentiable.differentiableOn) (fun z hz=>mul_ne_zero (disk z hz).1.1 (disk z hz).2.1)
  · exact P.reverse.differentiable.differentiableOn.div (B.reverse.differentiable.differentiableOn.mul
      S.reverse.differentiable.differentiableOn) (fun z hz=>mul_ne_zero (disk z hz).1.2 (disk z hz).2.2)
  · intro v hv
    have n:0<‖v‖:=by rcases hv with e|e <;> linarith
    have comp (y:ℂ) (cy:‖y‖=1/8 ∨ ‖y‖=1/4 ∨ ‖y‖=4 ∨ ‖y‖=8) :
        ‖K.eval y/D.eval y-X₀ y‖≤ε*‖X₀ y‖:=by
      have free {J:ℂ[X]} (m:J.Monic) (h:∀a∈J.roots,1/4<‖a‖ ∧ ‖a‖<4) : J.eval y≠0:=by
        intro z
        obtain ⟨l,u⟩:=h y ((mem_roots m.ne_zero).mpr z)
        rcases cy with e|e|e|e <;> linarith
      have np:=free dat.pmon (fun a h=>⟨by linarith [(dat.pm a h).1],by linarith [(dat.pm a h).2]⟩)
      have nb:=free dat.bmon bm
      have ns:=free mon loc
      have nx:X₀ y≠0:=div_ne_zero np (mul_ne_zero nb ns)
      have ratio:(K.eval y/D.eval y)/X₀ y=(N.eval y/D.eval y)/(P.eval y/B.eval y):=by
        rw [eq,eval_mul]
        simp only [X₀,div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring
      have h:=dat.near y cy
      rw [←ratio,div_sub_one nx,norm_div,div_le_iff₀ (norm_pos_iff.mpr nx)] at h
      exact h
    refine ⟨comp v (by rcases hv with e|e;exact Or.inl e;right;left;linarith),?_⟩
    rw [show X₁ v=X₀ v⁻¹ from outer_eq degs (norm_pos_iff.mp n)]
    apply comp
    rw [norm_inv]
    rcases hv with e|e <;> rw [e] <;> norm_num

end XXZ.FusionTransferZeroFactor

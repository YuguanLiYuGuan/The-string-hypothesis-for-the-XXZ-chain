import XXZ.PhaseThreeRadiusWinding
import XXZ.PhaseThreeRadiusCompare
import Mathlib.Analysis.Complex.Schwarz
/-! Port from ../lean/XXZ/ (4.19). FusionAnnularUnits, FusionWronskianNormalized,
    FusionPhysicalRowComparison from extend_inv to physical, and
    FusionPhysicalInnerComparison from next_on_disk to normalized_next. -/
noncomputable section
open Set Metric
namespace XXZ.FusionAnnularUnits

def annulus (s : ℝ) : Set ℂ := ball 0 s⁻¹ ∩ (closedBall 0 s)ᶜ

/-- E is the normalized Wronskian after removing its zeros, X its inner comparison.
The only estimates are the two relative bounds directly on W/V. -/
def Comparison (E X : ℂ→ℂ) (s ε : ℝ) : Prop :=
  DiffContOnCl ℂ E (annulus s) ∧ DiffContOnCl ℂ X (ball 0 (2*s)) ∧ X 0=1 ∧
  (∀ z, ‖z‖=s⁻¹ → E z=E z⁻¹) ∧
  ∀ z, ‖z‖=s ∨ ‖z‖=2*s → ‖E z-X z‖≤ε*‖X z‖

/-- Both units are controlled uniformly on their entire respective domains. -/
theorem uniform_bounds {E X : ℂ→ℂ} {s ε : ℝ} (ps : 0<s) (ss : s≤1/4) (pe : 0≤ε)
    (se : ε≤1/16) (cmp : Comparison E X s ε) :
    (∀ z∈closure (annulus s), ‖E z-1‖≤4*ε) ∧
    (∀ z∈closedBall 0 (2*s), ‖X z-1‖≤5*ε) := by
  obtain ⟨dE,dX,x0,inv,rel⟩ := cmp
  have s2 : 0<2*s := by positivity
  have xreg : DiffContOnCl ℂ (fun z => X z-1) (ball 0 (2*s)) :=
    dX.sub (differentiable_const (1:ℂ)).diffContOnCl
  obtain ⟨w,hew,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.mpr s2) xreg
  have hw : ‖w‖=2*s := by simpa [mem_sphere] using frontier_ball_subset_sphere hew
  let M := ‖X w-1‖
  have mx (z : ℂ) (hz : z∈closedBall 0 (2*s)) : ‖X z-1‖≤M := by
    apply hmax
    rwa [closure_ball (0:ℂ) s2.ne']
  have half (z : ℂ) (hz : ‖z‖=s) : ‖X z-1‖≤M/2 := by
    apply le_of_not_gt
    intro h
    let R := M/2+‖X z-1‖
    have hr : M<R := by dsimp [R];linarith
    have maps : MapsTo X (ball 0 (2*s)) (ball (X 0) R) := by
      intro t ht
      rw [mem_ball,dist_eq_norm,x0]
      exact (mx t (ball_subset_closedBall ht)).trans_lt hr
    have hn : z∈ball (0:ℂ) (2*s) := by simpa [mem_ball,hz] using (by linarith : s<2*s)
    have sh := Complex.dist_le_div_mul_dist_of_mapsTo_ball dX.1 (maps.mono_right ball_subset_closedBall) hn
    rw [dist_eq_norm,x0,dist_zero_right,hz] at sh
    have rat : R/(2*s)*s=R/2 := by field_simp
    rw [rat] at sh
    dsimp [R] at sh
    linarith
  let A := ε + (1+ε)*M/2
  have inside (z : ℂ) (hz : ‖z‖=s) : ‖E z-1‖≤A := by
    have h := half z hz
    have hnorm := norm_sub_norm_le (X z) (1:ℂ)
    rw [norm_one] at hnorm
    have v := (dist_triangle (E z) (X z) 1).trans (add_le_add (show dist (E z) (X z)≤ε*‖X z‖ by simpa [dist_eq_norm] using rel z (Or.inl hz)) (show dist (X z) (1:ℂ)≤M/2 by simpa [dist_eq_norm] using h))
    rw [dist_eq_norm] at v
    have e := mul_le_mul_of_nonneg_left (by linarith : ‖X z‖≤1+M/2) pe
    dsimp [A]
    nlinarith
  have allE (z : ℂ) (hz : z∈closure (annulus s)) : ‖E z-1‖≤A := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset inter_subset_left) (dE.sub (differentiable_const (1:ℂ)).diffContOnCl) _ hz
    intro y hy
    rcases frontier_inter_subset _ _ hy with h|h
    · have outer : ‖y‖=s⁻¹ := by simpa [mem_sphere] using frontier_ball_subset_sphere h.1
      change ‖E y-1‖≤A
      rw [inv y outer]
      exact inside y⁻¹ (by rw [norm_inv,outer,inv_inv])
    · have inn := h.2
      rw [frontier_compl] at inn
      exact inside y (by simpa [mem_sphere] using frontier_closedBall_subset_sphere inn)
  have middle : w∈closure (annulus s) := by
    apply subset_closure
    simp only [annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le,hw]
    constructor
    · rw [←one_div,lt_div_iff₀ ps]; nlinarith [mul_le_mul ss ss ps.le (by norm_num)]
    · linarith
  have back := rel w (Or.inr hw)
  have tri := dist_triangle (X w) (E w) 1
  simp only [dist_eq_norm] at tri
  have tri := tri.trans (add_le_add (show ‖X w-E w‖≤ε*‖X w‖ by rwa [norm_sub_rev]) (allE w middle))
  have hn := norm_sub_norm_le (X w) (1:ℂ)
  rw [norm_one] at hn
  change ‖X w‖-1≤M at hn
  change M≤ε*‖X w‖+A at tri
  have v := mul_le_mul_of_nonneg_left (by linarith : ‖X w‖≤1+M) pe
  have mpos : 0≤M := norm_nonneg _
  have budget : M≤5*ε := by
    dsimp [A] at tri
    nlinarith [mul_nonneg (sub_nonneg.mpr se) mpos]
  have ea : A≤4*ε := by
    dsimp [A]
    have x := mul_le_mul (by linarith : (1+ε)≤17/16) budget mpos (by norm_num)
    nlinarith
  exact ⟨fun z hz => (allE z hz).trans ea,fun z hz => (mx z hz).trans budget⟩

end XXZ.FusionAnnularUnits
end

noncomputable section
open Polynomial Filter Set Metric Complex
open scoped Topology
namespace XXZ.FusionWronskianNormalized
open FusionWronskianRootShell

def Band (s : ℝ) (y : ℂ) : Prop := s≤‖y‖ ∧ ‖y‖≤ s⁻¹

/-- The four rational polynomials are the row N/D and its inner comparison
P/Q. The only off-circle data are the physical inversion and pole exclusions. -/
structure Row (N D P Q : ℂ[X]) (s ε : ℝ) (h : ℕ) : Prop where
  positive : 0<s
  small : s≤1/4
  error : 0≤ε ∧ ε≤1/16
  poles : ∀ y, Band s y → D.eval y ≠ 0
  inversion : ∀ y, Band s y → N.eval y/D.eval y= -(y^h)*(N.eval y⁻¹/D.eval y⁻¹)
  inner_unit : ∀ y, ‖y‖≤2*s → P.eval y≠0 ∧ Q.eval y≠0
  origin : P.eval 0=Q.eval 0
  near : ∀ y, ‖y‖=s ∨ ‖y‖=2*s →
    ‖(N.eval y/D.eval y)/(P.eval y/Q.eval y)-1‖≤ε

theorem b_inv {s : ℝ} (p : 0<s) {y : ℂ} (b : Band s y) : Band s y⁻¹ := by
  have ny := p.trans_le b.1
  simp only [Band,norm_inv]
  exact ⟨by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr p) ny).mpr b.2,
    (inv_le_inv₀ ny p).mpr b.1⟩

theorem circles {N D P Q : ℂ[X]} {s ε : ℝ} {h : ℕ} (v : Row N D P Q s ε h) :
    FourCircles N D s h := by
  have ps := v.positive
  have tiny := v.small
  have width : 2*s<1 := by linarith
  have two : 1<(2*s)⁻¹ := (one_lt_inv₀ (by positivity)).mpr width
  have one : 1<s⁻¹ := (one_lt_inv₀ ps).mpr (by linarith)
  have inb (z : ℂ) (hz : ‖z‖=s ∨ ‖z‖=2*s) : Band s z := by
    rcases hz with hz|hz <;> constructor <;> linarith
  have outb (z : ℂ) (hz : ‖z‖=s⁻¹ ∨ ‖z‖=(2*s)⁻¹) : Band s z := by
    have le := (inv_le_inv₀ (by positivity : 0<2*s) ps).mpr (by linarith : s≤2*s)
    rcases hz with hz|hz <;> constructor <;> linarith
  apply four_of_inversion ps width _ (fun z hz => v.poles z (outb z hz))
    (fun z hz => v.inversion z (outb z hz))
    (fun z hz lo hi => v.poles z ⟨lo.le,hi.le⟩ (isRoot_of_mem_roots hz))
  intro r choice
  have pr : 0<r := by rcases choice with rfl|rfl <;> positivity
  have sr : r≤2*s := by rcases choice with rfl|rfl <;> linarith
  exact ⟨fun y hy => v.poles y (inb y (hy ▸ choice)),_,disk_unit pr sr v.inner_unit,
    fun y hy => (v.near y (hy ▸ choice)).trans_lt (v.error.2.trans_lt (by norm_num))⟩

theorem split {N D : ℂ[X]} {s : ℝ} {h : ℕ} (ps : 0<s) 
    (row : FourCircles N D s h) :
    ∃ J K : ℂ[X], J.Monic ∧ J.natDegree=h ∧ J.roots=shell N s s⁻¹ ∧
      (∀ a∈J.roots, 2*s<‖a‖ ∧ ‖a‖<(2*s)⁻¹) ∧ N=J*K ∧
      ∀ y, Band s y → K.eval y≠0 := by
  classical
  have inside := (signed_count ps (row.inner s (Or.inl rfl))).1
  have outside := (signed_count (inv_pos.mpr ps) (row.outer _ (Or.inl rfl))).1
  have ns : ‖(s:ℂ)‖=s := by simp [abs_of_pos ps]
  have nN : N≠0 := by intro e; exact inside (s:ℂ) ns (by simp [e])
  obtain ⟨J,mon,deg,roots,loc⟩ := factor row
  have dvd : J∣N := by
    have jprod := (IsAlgClosed.splits J).eq_prod_roots
    rw [mon.leadingCoeff,map_one,one_mul] at jprod
    rw [jprod,Multiset.prod_X_sub_C_dvd_iff_le_roots nN,roots]
    exact Multiset.filter_le .. 
  obtain ⟨K,fac⟩ := dvd
  have nJK : J*K≠0 := fac ▸ nN
  refine ⟨J,K,mon,deg,roots,loc,fac,?_⟩
  intro y band zero
  have atN : N.eval y=0 := by rw [fac,eval_mul,zero,mul_zero]
  have lo : s<‖y‖ := lt_of_le_of_ne band.1 (fun e => inside y e.symm atN)
  have hi : ‖y‖<s⁻¹ := lt_of_le_of_ne band.2 (fun e => outside y e atN)
  have term : y∈K.roots := (mem_roots (right_ne_zero_of_mul nJK)).mpr zero
  have count : N.roots.count y=J.roots.count y+K.roots.count y := by
    rw [fac,roots_mul nJK,Multiset.count_add]
  rw [roots,shell,Multiset.count_filter_of_pos ⟨lo,hi⟩] at count
  have := Multiset.count_pos.mpr term
  omega

theorem rev_eval (F : ℂ[X]) {y : ℂ} (ny : y≠0) :
    F.reverse.eval y = y^F.natDegree*F.eval y⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero ny)
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ F
  simp only [invOf_eq_inv,inv_inv,inv_pow] at e
  change F.reverse.eval y*(y^F.natDegree)⁻¹=F.eval y⁻¹ at e
  rw [←e]
  field_simp [pow_ne_zero F.natDegree ny]

private theorem reflection {N D P Q J K : ℂ[X]} {s ε : ℝ} {h : ℕ}
    (v : Row N D P Q s ε h) (mon : J.Monic) (deg : J.natDegree=h)
    (loc : ∀ y∈J.roots,2*s<‖y‖ ∧ ‖y‖<(2*s)⁻¹) (fac : N=J*K)
    (unit : ∀ y, Band s y → K.eval y≠0) :
    J.reverse= -J ∧ ∀ y, Band s y → K.eval y/D.eval y=K.eval y⁻¹/D.eval y⁻¹ := by
  have ps := v.positive
  have ss : s<1 := by linarith [v.small]
  have one := (one_lt_inv₀ ps).mpr ss
  have eqn : J*(K*D.reverse*X^K.natDegree) =
      -(J.reverse*(K.reverse*D*X^D.natDegree)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (1:ℂ)
    have cv := continuous_norm.tendsto (1:ℂ)
    have lo : ∀ᶠ z in 𝓝 (1:ℂ), s<‖z‖ := cv (lt_mem_nhds (by simpa using ss))
    have hi : ∀ᶠ z in 𝓝 (1:ℂ), ‖z‖<s⁻¹ := cv (gt_mem_nhds (by simpa using! one))
    filter_upwards [lo,hi] with z below above
    have bz : Band s z := ⟨below.le,above.le⟩
    have nz := norm_pos_iff.mp (ps.trans below)
    have eq := v.inversion z bz
    rw [fac,eval_mul,eval_mul] at eq
    rw [mul_div_assoc'] at eq
    have cross := (div_eq_div_iff (v.poles z bz) (v.poles z⁻¹ (b_inv ps bz))).mp eq
    simp only [eval_mul,eval_neg,eval_pow,eval_X,rev_eval _ nz,deg]
    linear_combination (z^K.natDegree*z^D.natDegree)*cross
  have cp : IsCoprime J (K.reverse*D*X^D.natDegree) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    simp only [coe_aeval_eq_eval]
    by_cases hz : J.eval z=0
    · right
      have l := loc z ((mem_roots mon.ne_zero).mpr hz)
      have b : Band s z := ⟨by linarith [l.1],l.2.le.trans ((inv_le_inv₀ (by positivity : 0<2*s) ps).mpr (by linarith))⟩
      have nz := norm_pos_iff.mp (ps.trans_le b.1)
      simp only [eval_mul,eval_pow,eval_X,rev_eval _ nz]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nz) (unit _ (b_inv ps b))) (v.poles _ b)) (pow_ne_zero _ nz)
    · exact Or.inl hz
  have dvd : J∣J.reverse := cp.dvd_of_dvd_mul_right ⟨-(K*D.reverse*X^K.natDegree),by rw [←neg_mul_eq_mul_neg,←neg_eq_iff_eq_neg.mpr eqn]⟩
  let c := J.reverse.leadingCoeff
  have cj : J.reverse=C c*J := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mon dvd J.reverse_natDegree_le
  have reduced : K*D.reverse*X^K.natDegree = -C c*(K.reverse*D*X^D.natDegree) := by
    apply mul_left_cancel₀ mon.ne_zero
    rw [eqn,cj]
    ring
  have b1 : Band s 1 := by simpa [Band] using And.intro ss.le one.le
  have cval := congrArg (Polynomial.eval (1:ℂ)) reduced
  simp only [eval_mul,eval_pow,eval_X,eval_neg,eval_C,rev_eval _ one_ne_zero,inv_one,one_pow,
    mul_one,one_mul] at cval
  have cneg : c= -1 := by
    apply mul_right_cancel₀ (mul_ne_zero (unit 1 b1) (v.poles 1 b1))
    linear_combination cval
  refine ⟨by simpa [cneg] using cj,?_⟩
  intro y byy
  have inv := b_inv ps byy
  have ny := norm_pos_iff.mp (ps.trans_le byy.1)
  have e := congrArg (Polynomial.eval y) reduced
  simp only [eval_mul,eval_neg,eval_C,eval_pow,eval_X,rev_eval _ ny,cneg,neg_neg,one_mul] at e
  apply (div_eq_div_iff (v.poles _ byy) (v.poles _ inv)).mpr
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K.natDegree ny) (pow_ne_zero D.natDegree ny))
  linear_combination e

theorem quotient_regular (F G : ℂ[X]) {U : Set ℂ}
    (off : ∀ z∈closure U, G.eval z≠0) :
    DiffContOnCl ℂ (fun z => F.eval z/G.eval z) U := by
  exact ⟨F.differentiable.differentiableOn.div G.differentiable.differentiableOn
    (fun z hz => off z (subset_closure hz)),F.continuous.continuousOn.div G.continuous.continuousOn off⟩

theorem band_closure {s : ℝ} : closure (FusionAnnularUnits.annulus s) ⊆
    {z | Band s z} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  simp only [FusionAnnularUnits.annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,
    mem_closedBall,not_le] at hz
  exact ⟨hz.2.le,hz.1.le⟩

/-- Remove exactly the roots in the annulus. Their monic polynomial has constant
coefficient -1. The two remaining factors have absolute errors at most
4ε and 5ε, regardless of the degrees or the row index. -/
theorem normalized {N D P Q : ℂ[X]} {s ε : ℝ} {h : ℕ} (v : Row N D P Q s ε h) :
    ∃ J K : ℂ[X], J.Monic ∧ J.natDegree=h ∧ J.roots=shell N s s⁻¹ ∧
      (∀ y∈J.roots,2*s<‖y‖ ∧ ‖y‖<(2*s)⁻¹) ∧ N=J*K ∧ J.reverse= -J ∧ J.eval 0= -1 ∧
      (∀ y, Band s y → K.eval y≠0 ∧ K.eval y/D.eval y=K.eval y⁻¹/D.eval y⁻¹) ∧
      (∀ y∈closure (FusionAnnularUnits.annulus s), ‖-K.eval y/D.eval y-1‖≤4*ε) ∧
      (∀ y∈closedBall 0 (2*s), ‖-P.eval y/(Q.eval y*J.eval y)-1‖≤5*ε) := by
  obtain ⟨J,K,mon,deg,roots,loc,fac,unit⟩ := split v.positive (circles v)
  obtain ⟨rev,rs⟩ := reflection v mon deg loc fac unit
  have j0 : J.eval 0= -1 := by
    have e := congrArg (fun f : ℂ[X] => f.coeff 0) rev
    change J.reverse.coeff 0=(-J).coeff 0 at e
    rw [coeff_zero_reverse,mon.leadingCoeff,coeff_neg,coeff_zero_eq_eval_zero] at e
    linear_combination e
  have free (y : ℂ) (hy : ‖y‖≤2*s) : J.eval y≠0 :=
    fun z => (not_lt_of_ge hy) (loc y ((mem_roots mon.ne_zero).mpr z)).1
  have s2 : 0<2*s := by linarith [v.positive]
  have outer := (one_lt_inv₀ v.positive).mpr (by linarith [v.small] : s<1)
  let E := fun y : ℂ => -K.eval y/D.eval y
  let T := fun y : ℂ => -P.eval y/(Q.eval y*J.eval y)
  have regE : DiffContOnCl ℂ E (FusionAnnularUnits.annulus s) := by
    simpa only [eval_neg] using quotient_regular (-K) D (fun z hz => v.poles z (band_closure hz))
  have regT : DiffContOnCl ℂ T (ball 0 (2*s)) := by
    have bnd (z : ℂ) (hz : z∈closure (ball (0:ℂ) (2*s))) : ‖z‖≤2*s := by
      rwa [closure_ball (0:ℂ) s2.ne',mem_closedBall,dist_zero_right] at hz
    simpa only [eval_mul,eval_neg] using quotient_regular (-P) (Q*J) (U:=ball 0 (2*s))
      (fun z hz => by rw [eval_mul];exact mul_ne_zero (v.inner_unit z (bnd z hz)).2 (free z (bnd z hz)))
  have cmp : FusionAnnularUnits.Comparison E T s ε := by
    refine ⟨regE,regT,?_,?_,?_⟩
    · dsimp [T]
      rw [j0,v.origin,mul_neg_one,neg_div_neg_eq,div_self]
      exact (v.inner_unit 0 (by simpa using s2.le)).2
    · intro y hy
      have b : Band s y := ⟨by linarith [v.small],hy.le⟩
      simpa only [E,neg_div] using congrArg Neg.neg (rs y b)
    · intro y hy
      have le : ‖y‖≤2*s := by rcases hy with e|e <;> linarith [v.positive]
      have b : Band s y := by rcases hy with e|e <;> constructor <;> linarith [v.positive,v.small]
      have pq := v.inner_unit y le
      have z := v.near y hy
      have dif : E y-T y=((N.eval y/D.eval y)/(P.eval y/Q.eval y)-1)*T y := by
        dsimp [E,T]
        rw [fac,eval_mul]
        field_simp [pq.1,pq.2,free y le,v.poles y b]
        ring
      rw [dif,norm_mul]
      exact mul_le_mul_of_nonneg_right z (norm_nonneg _)
  exact ⟨J,K,mon,deg,roots,loc,fac,rev,j0,fun y hy => ⟨unit y hy,rs y hy⟩,
    FusionAnnularUnits.uniform_bounds v.positive v.small v.error.1 v.error.2 cmp⟩

end XXZ.FusionWronskianNormalized
end

noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace XXZ.FusionPhysicalRowComparison
open FusionPhysicalShallowShift (Layers Marks actual)
open FusionPhysicalAnnulus
open FusionWidePhysical (W V)
open WronskianFusionEndpoint (ClearedWronskian)
open FusionWronskianNormalized (Row Band)
theorem extend_inv {N D:ℂ[X]} {s:ℝ} {h:ℕ} (ps:0<s)
    (off:∀y,Band s y → D.eval y≠0)
    (ev:∀ᶠ y:ℂ in cofinite,N.eval y/D.eval y= -(y^h)*(N.eval y⁻¹/D.eval y⁻¹)) :
    ∀y,Band s y → N.eval y/D.eval y= -(y^h)*(N.eval y⁻¹/D.eval y⁻¹) := by
  intro y hy
  have py := ps.trans_le hy.1
  have iy : Band s y⁻¹ := by
    simp only [Band,norm_inv]
    exact ⟨by simpa using (inv_le_inv₀ (inv_pos.mpr ps) py).mpr hy.2,(inv_le_inv₀ py ps).mpr hy.1⟩
  let f (x:ℂ) := N.eval x/D.eval x
  have cf (z:ℂ) (hz:Band s z) : ContinuousAt f z := N.continuous.continuousAt.div D.continuous.continuousAt (off _ hz)
  have ci := (cf _ iy).comp (continuousAt_inv₀ (norm_pos_iff.mp py))
  have cg : ContinuousAt (fun x:ℂ=> -(x^h)*f x⁻¹) y := ((continuousAt_id.pow h).neg).mul ci
  by_contra ne
  have dis := ((cf _ hy).ne_iff_eventually_ne cg).mp ne
  exact (infinite_of_mem_nhds y dis) (mem_cofinite.mp ev)

/-- Only the two actual relative comparisons and the root locations are
assumed. The rational main term, its disk regularity, the row symmetry and
the absence of poles are deduced from the same scalar Wronskian. -/
theorem physical {L j:ℕ} {A P:ℂ[X]} (mon:A.Monic) (deg:A.natDegree=L) (a0:A.eval 0=1)
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) {q:ℂ} (nq:q≠0) (uq:‖q‖≤1)
    (wr:ClearedWronskian L q A P) {xs:Layers} (marks:Marks q xs A)
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) {s ε:ℝ} (gap:2*‖q‖<s) (small:s<1/4)
    (err:0≤ε ∧ ε≤1/16)
    (near:∀y:ℂ,‖y‖=s ∨ ‖y‖=2*s → ‖W L q A j y/V L q A (j:ℤ) y-1‖≤ε) :
    Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs) := by
  have ps:0<s := (by positivity : 0≤2*‖q‖).trans_lt gap
  have outer := (one_lt_inv₀ ps).mpr (by linarith : s<1)
  have nz:=FusionPhysicalShallowShift.marked_nonzero mon a0 marks
  have off (y:ℂ) (b:Band s y) := denominator_nonzero (L:=L) (j:=j) nq uq gap shell y b.1 b.2
  have den : D L j q xs≠0 := by
    intro zero
    exact off 1 (by simp [Band];constructor <;> linarith) (by simp [zero])
  refine ⟨ps,small.le,err,off,extend_inv ps off (rational_inversion mon deg recip nq wr marks den),
    fun y hy => inner_units nq uq shell L j (by linarith),origin L j q xs,?_⟩
  intro y hy
  have hys : s≤‖y‖ ∧ ‖y‖<1/2 := by rcases hy with h|h <;> constructor <;> linarith
  have b:Band s y := ⟨hys.1,by linarith [hys.2]⟩
  rw [on_wide_circles mon deg recip nq uq wr marks shell gap y b.1 b.2 (Or.inl hys.2)]
  let g:ℂ:=normConstant q j xs*(pairs (tails q j xs)).eval y*(pairs (selected q (edge j) xs)).eval y*(U j).eval y
  have eq : g*V L q A (j:ℤ) y=(mainNum L j q xs).eval y/(mainDen j q xs).eval y := by
    have ok := ordinary_on_annulus nq uq gap mon marks shell j y b.1 b.2 (Or.inl hys.2)
    have a := ok.2 j (by simp)
    have b' := ok.2 (j+1) (by simp)
    rw [show idx j j-1=(j:ℤ)-1 by unfold idx;ring] at a
    rw [show idx j (j+1)-1=edge j by unfold idx edge;push_cast;ring] at b'
    have ab := mul_ne_zero a b'
    have part := shifted_pair mon a0 nq xs marks nz j y
    have okH := left_ne_zero_of_mul (part ▸ ab)
    have okL := right_ne_zero_of_mul (part ▸ ab)
    have oneq : (1+(q^j)*y)≠0 := by
      have bare:=ok.1 j (by simp)
      rw [show idx j j=(j:ℤ) by unfold idx;ring,zpow_natCast,add_comm] at bare
      exact bare
    dsimp [g]
    rw [hnorm nq nz]
    simp only [V,mainNum,mainDen,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,zpow_natCast]
    rw [show q^((j:ℤ)+1)=q^(edge j) by rfl,
      mul_assoc (q^j*y+1),part,show q^j*y-1= -(1-q^j*y) by ring,
      Odd.neg_pow (by exact ⟨L,by omega⟩ : Odd (2*L+1)),add_comm (q^j*y) 1]
    field_simp [okH,okL,oneq]
  have unit:=inner_units nq uq shell L j hys.2
  have gn := left_ne_zero_of_mul (eq ▸ div_ne_zero unit.1 unit.2)
  change ‖g*W L q A j y/(_/_)-1‖≤ε
  rw [←eq,mul_div_mul_left _ _ gn]
  exact near y hy

end XXZ.FusionPhysicalRowComparison
end

noncomputable section
open Polynomial Metric
namespace XXZ.FusionPhysicalInnerComparison
open FusionPhysicalRowComparison FusionPhysicalAnnulus FusionPhysicalShallowShift
open FusionWronskianNormalized (Row Band)
theorem next_on_disk {L j:ℕ} {q:ℂ} (nq:q≠0) {xs:Layers} {A P J:ℂ[X]} {s ε:ℝ}
    (row:Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs))
    (mon:J.Monic) (at0:J.eval 0= -1) (loc:∀z∈J.roots,2*s<‖z‖) (y:ℂ) (hy:‖q*y‖≤2*s) :
    G L q y ((j:ℤ)+1) xs=
      J0 J (q*y)*Xi L q (q*y) j xs J/
        (innerFactor q (q*y) j xs*middle (q*y) ((j:ℤ)+1) xs) := by
  have inner := (row.inner_unit (q*y) hy).1
  rw [main_num] at inner
  apply compressed L nq
  · apply div_ne_zero _ (at0 ▸ (neg_ne_zero.mpr one_ne_zero))
    intro zero
    exact (not_lt_of_ge hy) (loc _ ((mem_roots mon.ne_zero).mpr zero))
  · exact left_ne_zero_of_mul inner

theorem unit_bounds {z:ℂ} {ε:ℝ} (small:ε≤1/16) (bound:‖z-1‖≤5*ε) :
    ‖z‖≤2 ∧ ‖z⁻¹‖≤2 := by
  have up:=norm_sub_norm_le z (1:ℂ)
  have down:=norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at up down
  rw [norm_sub_rev] at down
  have lower:1/2≤‖z‖ := by linarith
  constructor
  · linarith
  · rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num),←one_div];exact lower

/-- The factor furnished by the physical row controls the very same Xi and
its inverse on the shifted probes of the next row. -/
theorem normalized_next {L j:ℕ} {q:ℂ} (nq:q≠0) {xs:Layers} {A P:ℂ[X]} {s ε:ℝ}
    (row:Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs)) :
    ∃ J:ℂ[X], J.Monic ∧ J.eval 0= -1 ∧ J.roots=FusionWronskianRootShell.shell (N j q A P xs) s s⁻¹ ∧
      (∀z∈J.roots,2*s<‖z‖ ∧ ‖z‖<(2*s)⁻¹) ∧
      (∀x:ℂ, ‖x‖≤2*s → ‖Xi L q x j xs J-1‖≤5*ε ∧ ‖Xi L q x j xs J‖≤2 ∧ ‖(Xi L q x j xs J)⁻¹‖≤2) ∧
      ∀ y:ℂ, ‖q*y‖≤2*s → G L q y ((j:ℤ)+1) xs=
        J0 J (q*y)*Xi L q (q*y) j xs J/(innerFactor q (q*y) j xs*middle (q*y) ((j:ℤ)+1) xs) := by
  obtain ⟨J,K,mon,_,roots,loc,_,_,at0,_,_,bound⟩:=FusionWronskianNormalized.normalized row
  refine ⟨J,mon,at0,roots,loc,?_,next_on_disk nq row mon at0 (fun z hz=>(loc z hz).1)⟩
  intro x hx
  have h:=bound x (by simpa only [mem_closedBall,dist_zero_right] using hx)
  rw [←xi_eq L j q x xs J at0] at h
  exact ⟨h,unit_bounds row.error.2 h⟩

end XXZ.FusionPhysicalInnerComparison

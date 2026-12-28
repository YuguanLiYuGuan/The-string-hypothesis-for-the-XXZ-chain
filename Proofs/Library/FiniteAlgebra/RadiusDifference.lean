import XXZ.PhaseThreeRadiusAngularRow
import XXZ.PhaseThreeRadiusPositive
/-! Ported from ../lean/XXZ/ (4.19). The identity in StepElevenRow,
    lines 243–456, uses the algebraic and continuation lemmas of
    FusionPhysicalAngularDifference. -/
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
def negative (L j:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) (y:ℂ) :=
  ((B q j xs).coeff 0)^2*y^(if Even j then 1 else 0)*G L j q xs A P y⁻¹
def frequency (L j:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) (y:ℂ) :=
  (phase (logarithm L (j+1) q xs J) y)^(d q (j+1) xs)/
    ((B q j xs).coeff 0*(B q (j+2) xs).coeff 0)

theorem atoms (zs:List ℂ) (nz:∀a∈zs,a≠0) (y:ℂ) :
    (zs.map (shellFactor y)).prod=(zs.map (fun a=>y-a)).prod/(zs.map (fun a=>1-a*y)).prod := by
  induction zs with
  | nil=>simp
  | cons a xs ih=>
    have na:=nz a (by simp)
    have single:shellFactor y a=(y-a)/(1-a*y):=by
      rw [shellFactor,mul_comm y a]
      congr 1
      field_simp [na]
      ring
    simp only [List.map_cons,List.prod_cons,single,ih (fun b hb=>nz b (by simp [hb]))]
    rw [mul_div_mul_comm]

theorem layer_product {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {y:ℂ} (ny:y≠0) :
    ((selected q (edge j) xs).map (shellFactor y)).prod=
      (B q j xs).eval y/((B q j xs).coeff 0*(reciprocal (B q j xs)).eval y) := by
  have nz :∀a∈selected q (edge j) xs,a≠0:=fun a h=>
    norm_pos_iff.mp (by linarith [(FusionPhysicalFirstUniform.middle_bound (q:=q) src.shell _ a h).1])
  have b0:=origin src.monic src.origin nq src.marks j
  rw [atoms _ nz,reciprocal,eval_mul,eval_C,mul_inv_cancel_left₀ b0]
  dsimp only [B]
  rw [eval_marked,rev_linear _ ny,lin_eval]

theorem phi_of_ratio {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (ny:y≠0)
    (t: V L q A (-(((j+1:ℕ):ℤ)+1)) y / V L q A (((j+1:ℕ):ℤ)+1) y =
      -(phase (logarithm L (j+1) q xs J) y)^(d q (j+1) xs)*((middleRoots q (j+1) xs).map (shellFactor y)).prod) :
    V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y =
      -frequency L j q xs J y*((B q j xs).eval y/(reciprocal (B q j xs)).eval y)*
        ((B q (j+2) xs).eval y/(reciprocal (B q (j+2) xs)).eval y) := by
  have ls:middleRoots q (j+1) xs=selected q (edge j) xs++selected q (edge (j+2)) xs:=by
    simp only [middleRoots,FusionPhysicalFirstUniform.markAt,edge,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show (j:ℤ)+1+2=j+2+1 by ring]
  rw [ls,List.map_append,List.prod_append,layer_product (j:=j) src nq ny,
    layer_product (j:=j+2) src nq ny] at t
  rw [show ((j+1:ℕ):ℤ)+1=(j:ℤ)+2 by omega] at t
  rw [t,frequency]
  simp only [div_eq_mul_inv,mul_inv_rev,neg_mul]
  ring

theorem phi {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (ang:Angular L (j+1) q A xs J) (sy:Shell y) :
    V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y =
      -frequency L j q xs J y*((B q j xs).eval y/(reciprocal (B q j xs)).eval y)*
        ((B q (j+2) xs).eval y/(reciprocal (B q (j+2) xs)).eval y) := by
  exact phi_of_ratio src nq (norm_pos_iff.mp (by linarith [sy.1])) (ang.2.1 y sy)
theorem combine (u b t p f w w₀ v v₀ v₂:ℂ)
    (nb:b≠0) (nt:t≠0) (nv:v≠0) (nv₀:v₀≠0) (nv₂:v₂≠0)
    (ang:v₀/v= -f*p*(b/t)) (add:w=v₀+w₀+v) :
    u*(t/b*(1+w/v₂))-f*(u*(p*(1+w₀/v₀)))=
      u*t/b*w*(v⁻¹+v₂⁻¹) := by
  have same:f*p= -(v₀/v)*(t/b):=by rw [ang];field_simp [nb,nt]
  rw [show f*(u*(p*(1+w₀/v₀)))=u*(f*p)*(1+w₀/v₀) by ring,same,add]
  field_simp [nb,nv,nv₀,nv₂]
  ring
theorem genericV {L:ℕ} {q:ℂ} {A:ℂ[X]} (nq:q≠0) (nA:A≠0) (e:ℤ) :
    ∀ᶠ y:ℂ in cofinite,V L q A e y≠0 := by
  have inject (f:ℤ) : Function.Injective (fun z:ℂ=>q^f*z):=fun _ _ h=>mul_left_cancel₀ (zpow_ne_zero _ nq) h
  have free (f:ℤ) : ∀ᶠ y:ℂ in cofinite,A.eval (q^f*y)≠0:=
    (inject f).tendsto_cofinite (finite_setOfPred_isRoot nA).compl_mem_cofinite
  filter_upwards [(inject e).tendsto_cofinite (eventually_cofinite_ne (1:ℂ)),
    (inject e).tendsto_cofinite (eventually_cofinite_ne (-1:ℂ)),free (e-1),free (e+1)] with y h₁ h₂ l r
  have nn:q^e*y+1≠0:=by intro z;apply h₂;linear_combination z
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr h₁)))
    (mul_ne_zero (mul_ne_zero nn l) r)

def difference (L j:ℕ) (q:ℂ) (xs:Layers) (A P J:ℂ[X]) (y:ℂ) :=
  G L (j+2) q xs A P y-frequency L j q xs J y*negative L j q xs A P y
theorem extend_shell {f g:ℂ→ℂ} (cf:ContinuousOn f {z|Shell z})
    (cg:ContinuousOn g {z|Shell z}) (eq:∀ᶠ y:ℂ in cofinite,Shell y → f y=g y)
    {z:ℂ} (sz:Shell z) : f z=g z := by
  let path:=fun t:ℝ=>z*((Complex.I-(t:ℂ))/(Complex.I+(t:ℂ)))
  have nz:z≠0:=norm_pos_iff.mp (by linarith [sz.1])
  have den (t:ℝ):Complex.I+(t:ℂ)≠0:=by
    intro zero
    have h:=congrArg Complex.im zero
    simp at h
  have on (t:ℝ):Shell (path t):=by
    have mirror:Complex.I-(t:ℂ)= -star (Complex.I+(t:ℂ)):=by simp;ring
    have n:‖path t‖=‖z‖:=by
      simp only [path,norm_mul,norm_div,mirror,norm_neg,norm_star,div_self (norm_ne_zero_iff.mpr (den t)),mul_one]
    simpa only [Shell,n] using sz
  have inj:Function.Injective path:=by
    intro t u h
    have cross:=(div_eq_div_iff (den t) (den u)).mp (mul_left_cancel₀ nz h)
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (show (2*Complex.I:ℂ)≠0 by simp)
    linear_combination -cross
  have pp:Continuous path:=continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).div
    (continuous_const.add Complex.continuous_ofReal) den)
  have cc:=cf.comp_continuous pp on
  have cd:=cg.comp_continuous pp on
  have ee:∀ᶠ t:ℝ in cofinite, f (path t)=g (path t):=by
    filter_upwards [inj.tendsto_cofinite eq] with t ht
    exact ht (on t)
  have same:f (path 0)=g (path 0):=by
    by_contra ne
    exact (infinite_of_mem_nhds 0 ((cc.continuousAt.ne_iff_eventually_ne cd.continuousAt).mp ne))
      (mem_cofinite.mp ee)
  simpa [path] using same

theorem phase_cont {l:ℂ→ℂ} (sl:FusionAngularInverse.SmallLog l) :
    ContinuousOn (phase l) {z:ℂ|Shell z} := by
  have lips:LipschitzOnWith 2 (phase l) {z:ℂ|Shell z} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    rw [dist_eq_norm,dist_eq_norm]
    have c:=FusionAngularInverse.chord sl hz hw
    have t:=norm_add_le ((phase l z-z)-(phase l w-w)) (z-w)
    rw [show (phase l z-z)-(phase l w-w)+(z-w)=phase l z-phase l w by ring] at t
    norm_num
    linarith [norm_nonneg (z-w)]
  exact lips.continuousOn

theorem shell_in : {z:ℂ|Shell z}⊆FusionAnnularRemainder.annulus := by
  intro z hz
  simp only [FusionAnnularRemainder.annulus,mem_inter_iff,mem_ball,dist_zero_right,mem_compl_iff,mem_closedBall,not_le]
  constructor <;> linarith [hz.1,hz.2]
theorem endpoint_safe {L k:ℕ} {q z:ℂ} {A:ℂ[X]} (_nq:q≠0)
    (gap:2*‖q‖<1/4) (pos:1≤k) (hi:‖z‖≤4) (o:Ordinary q A k z) :
    V L q A k z≠0 := by
  have t:=o.1 k (by simp)
  have l:=o.2 k (by simp)
  have r:=o.2 (k+1) (by simp)
  have e:idx k k=(k:ℤ):=by unfold idx;ring
  rw [e] at t l
  rw [show idx k (k+1)-1=(k:ℤ)+1 by unfold idx;push_cast;ring] at r
  have power:‖q‖^k≤‖q‖:=by simpa using pow_le_pow_of_le_one (norm_nonneg q) (by linarith:‖q‖≤1) pos
  have free:q^(k:ℤ)*z-1≠0:=by
    intro eq
    have normed:=congrArg norm (sub_eq_zero.mp eq)
    rw [norm_mul,zpow_natCast,norm_pow,norm_one] at normed
    nlinarith [mul_le_mul power hi (norm_nonneg z) (norm_nonneg q)]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ free)) (mul_ne_zero (mul_ne_zero t l) r)
theorem in_closure {y:ℂ} (lo:1/4≤‖y‖) (hi:‖y‖≤4) : y∈closure FusionAnnularRemainder.annulus := by
  by_cases mid:‖y‖<4
  · apply isOpen_ball.inter_closure
    refine ⟨by simpa [mem_ball] using mid,?_⟩
    rw [closure_compl,interior_closedBall _ (by norm_num)]
    simpa [mem_ball] using lo
  · apply isClosed_closedBall.isOpen_compl.closure_inter
    refine ⟨?_,?_⟩
    · rw [closure_ball _ (by norm_num)]
      simpa using hi
    · simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
      linarith
theorem phi_wideEleven {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) {R:ℝ} (large:R=256) (thin:‖q‖*R^2≤1/65536) {E:ℂ→ℂ}
    (prior:FusionPhysicalPriorRow.Prior L (j+1) q A xs (1/R) J E) (act:0<d q (j+1) xs)
    (ny:y≠0) (uy:‖y‖≤R/2) (iy:‖y⁻¹‖≤R/2) :
    V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y =
      -frequency L j q xs J y*((B q j xs).eval y/(reciprocal (B q j xs)).eval y)*
        ((B q (j+2) xs).eval y/(reciprocal (B q (j+2) xs)).eval y) := by
  exact phi_of_ratio src nq ny (XXZ.FusionPhysicalWidePhase.identityEleven src nq large thin prior act ny uy iy)
theorem neg_ordinaryEleven {L j:ℕ} {q y:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) (o:Ordinary q A j y⁻¹) (o':Ordinary q A (j+2) y⁻¹) :
    negative L j q xs A P y=(U (j+2)).eval y*FusionPhysicalPreviousLayer.factor L j q A xs y := by
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have p:0<‖y‖:=norm_pos_iff.mpr ny
  have li:1/4≤‖y⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ p];linarith
  have ui:‖y⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ p];linarith
  have u:y^(if Even j then 1 else 0)*(U j).eval y⁻¹=(U (j+2)).eval y:=by
    have par:Even (j+2)↔Even j:=by
      constructor
      · rintro ⟨k,h⟩;exact ⟨k-1,by omega⟩
      · rintro ⟨k,h⟩;exact ⟨k+1,by omega⟩
    by_cases ev:Even j <;> simp [U,par,ev]
    field_simp
    ring
  rw [negative,XXZ.FusionPhysicalPositiveEndpoint.on_ordinaryEleven src nq large thin li ui o o',
    FusionPhysicalPositiveEndpoint.factor,FusionPhysicalPreviousLayer.factor,reflected nq ny src.reciprocal,
    ←reciprocal_flip _ ny (origin src.monic src.origin nq src.marks j),←u]
  ring
theorem ordinaryEleven {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (gap:2*‖q‖<1/4) (lo:1/4≤‖y‖) (hi:‖y‖≤4)
    (ratio: V L q A (-((j:ℤ)+2)) y/V L q A ((j:ℤ)+2) y =
      -frequency L j q xs J y*((B q j xs).eval y/(reciprocal (B q j xs)).eval y)*
        ((B q (j+2) xs).eval y/(reciprocal (B q (j+2) xs)).eval y))
    (o:Ordinary q A (j+2) y) (o':Ordinary q A (j+2+2) y)
    (oi:Ordinary q A j y⁻¹) (oi':Ordinary q A (j+2) y⁻¹)
    (vp:V L q A ((j:ℤ)+2) y≠0) (vm:V L q A (-((j:ℤ)+2)) y≠0) (vn:V L q A (((j+2:ℕ):ℤ)+2) y≠0)
    (nb:(B q (j+2) xs).eval y≠0) (nr:(reciprocal (B q (j+2) xs)).eval y≠0) :
    difference L j q xs A P J y=(N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs y := by
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have den: (D L (j+2) q xs).eval y≠0:=FusionPhysicalAnnulus.denominator_nonzero nq (by linarith)
    gap src.shell y lo (by norm_num;exact hi)
  have z:Z L (j+2) q A xs y=(N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y:=
    (eq_div_iff den).mpr (numerator_on_ordinary src.monic src.degree src.reciprocal nq src.wronskian src.marks y ny o)
  have sum:=FusionWidePhysical.split L j q y A
  rw [show ((j+2:ℕ):ℤ)=(j:ℤ)+2 by omega] at sum
  have cmp:=combine ((U (j+2)).eval y) _ _ _ _ _ _ _ _ _ nb nr vp vm vn ratio sum
  rw [difference,XXZ.FusionPhysicalPositiveEndpoint.on_ordinaryEleven src nq large thin lo hi o o',
    XXZ.FusionPhysicalAngularDifference.neg_ordinaryEleven src nq large thin lo hi oi oi',FusionPhysicalPositiveEndpoint.factor,FusionPhysicalPreviousLayer.factor]
  rw [show ((j+2:ℕ):ℤ)=(j:ℤ)+2 by omega] at *
  rw [cmp]
  have s:=FusionPhysicalAdjacentSquare.scaled (j:=j+2) src nq gap (by omega) lo hi nb
  rw [z] at s
  simpa only [Nat.cast_add,Nat.cast_ofNat] using s
/-- Outside finitely many points the difference of the two continued
endpoints equals the actual fused numerator times an explicit regular quotient. -/
theorem almostEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) :
    ∀ᶠ y:ℂ in cofinite,Shell y → difference L j q xs A P J y=
      (N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y*
        FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs y := by
  have scale:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have ord (k:ℕ):=ev_ordinary nq A src.monic.ne_zero k
  have b:=FusionPhysicalAdjacentTelescope.marked_monic (selected q (edge (j+2)) xs)
  have nzb:B q (j+2) xs≠0:=b.ne_zero
  have nrb:reciprocal (B q (j+2) xs)≠0:=mul_ne_zero
    (C_ne_zero.mpr (inv_ne_zero (origin src.monic src.origin nq src.marks _)))
    (mt reverse_eq_zero.mp nzb)
  have v (e:ℤ):=genericV (L:=L) nq src.monic.ne_zero e
  filter_upwards [ord (j+2),ord (j+2+2),(@inv_injective ℂ _).tendsto_cofinite (ord j),
    (@inv_injective ℂ _).tendsto_cofinite (ord (j+2)),v ((j:ℤ)+2),v (-((j:ℤ)+2)),v (((j+2:ℕ):ℤ)+2),
    (finite_setOfPred_isRoot nzb).compl_mem_cofinite,(finite_setOfPred_isRoot nrb).compl_mem_cofinite] with y o o' oi oi' vp vm vn nb nr
  intro sy
  have lo:1/4≤‖y‖:=by linarith [sy.1]
  have hi:‖y‖≤4:=by linarith [sy.2]
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  exact XXZ.FusionPhysicalAngularDifference.ordinaryEleven src nq large thin gap lo hi (phi src nq ang sy) o o' oi oi' vp vm vn nb nr
theorem identityEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) {y:ℂ} (sy:Shell y) :
    difference L j q xs A P J y=(N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs y := by
  have scale:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have sub:{z:ℂ|Shell z}⊆closure FusionAnnularRemainder.annulus:=Set.Subset.trans shell_in subset_closure
  have pos:=XXZ.FusionPhysicalPositiveEndpoint.regularEleven (j:=j+2) src nq large thin
  have prev:=XXZ.FusionPhysicalPositiveEndpoint.regularEleven (j:=j) src nq large thin
  have inv:=prev.comp regular_inverse.1 regular_inverse.2
  have minus:ContinuousOn (negative L j q xs A P) {z:ℂ|Shell z}:=
    (continuousOn_const.mul (continuousOn_id.pow _)).mul (inv.2.mono sub)
  have freq:ContinuousOn (frequency L j q xs J) {z:ℂ|Shell z}:=
    (phase_cont ang.1).pow _ |>.div_const _
  have cont:ContinuousOn (difference L j q xs A P J) {z:ℂ|Shell z}:=(pos.2.mono sub).sub (freq.mul minus)
  have mult:=FusionPhysicalAdjacentSquare.regular (j:=j+2) src nq gap (by omega)
  have denomin (z:ℂ) (h:Shell z):(D L (j+2) q xs).eval z≠0:=
    FusionPhysicalAnnulus.denominator_nonzero nq (by linarith) gap src.shell z (by linarith [h.1])
      (by norm_num;linarith [h.2])
  exact extend_shell cont (((N (j+2) q A P xs).continuous.continuousOn.div
    (D L (j+2) q xs).continuous.continuousOn denomin).mul (mult.2.mono sub)) (XXZ.FusionPhysicalAngularDifference.almostEleven src nq large thin ang) sy
/-- Includes all actual fused roots in the domain of the physical angular
phase, even when either marked-layer polynomial vanishes at the same point. -/
theorem at_holeEleven {L j:ℕ} {q:ℂ} {A P J K:ℂ[X]} {xs:Layers} {R s:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J)
    (holes:FusionPhysicalHoleCoincidence.PhysicalHoles (j+2) q A P xs s K)
    {y:ℂ} (sy:Shell y) (hy:K.eval y=0) : difference L j q xs A P J y=0 := by
  have mem: y∈K.roots:=(mem_roots holes.monic.ne_zero).mpr hy
  rw [holes.complete] at mem
  have nr: y∈(N (j+2) q A P xs).roots:=(Multiset.mem_filter.mp mem).1
  have zero: (N (j+2) q A P xs).eval y=0:=isRoot_of_mem_roots nr
  rw [XXZ.FusionPhysicalAngularDifference.identityEleven src nq large thin ang sy,zero,zero_div,zero_mul]
theorem outsideEleven {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:FusionPhysicalPriorRow.Prior L (j+1) q A xs (1/R) J E) (act:0<d q (j+1) xs)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) (out:‖y‖<1/2 ∨ 2<‖y‖) :
    difference L j q xs A P J y=(N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs y := by
  have scale:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤R^2 by nlinarith [sq_nonneg (R-1)]) (norm_nonneg q)
  have gap:2*‖q‖<1/4:=by linarith
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have p:0<‖y‖:=norm_pos_iff.mpr ny
  have li:1/4≤‖y⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ p];linarith
  have ui:‖y⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ p];linarith
  have io:‖y⁻¹‖<1/2 ∨ 2<‖y⁻¹‖:=by
    rw [norm_inv,←one_div]
    rcases out with a|a
    · right;rw [lt_div_iff₀ p];linarith
    · left;rw [div_lt_iff₀ p];linarith
  have o (k:ℕ):=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell k y lo
    (by norm_num;exact hi) out
  have oi (k:ℕ):=ordinary_on_annulus nq (by linarith) gap src.monic src.marks src.shell k y⁻¹ li
    (by norm_num;simpa only [norm_inv] using ui) io
  have nb (z:ℂ) (h:Ordinary q A (j+2) z):(B q (j+2) xs).eval z≠0:=by
    have f:=h.2 (j+2+1) (by simp)
    rw [show idx (j+2) (j+2+1)-1=edge (j+2) by unfold idx edge;push_cast;ring,
      plus nq src.monic src.degree src.marks] at f
    exact right_ne_zero_of_mul (left_ne_zero_of_mul f)
  have nr:(reciprocal (B q (j+2) xs)).eval y≠0:=by
    rw [reciprocal,eval_mul,eval_C,rev_eval _ ny]
    exact mul_ne_zero (inv_ne_zero (origin src.monic src.origin nq src.marks _))
      (mul_ne_zero (pow_ne_zero _ ny) (nb _ (oi _)))
  have vp:=endpoint_safe (L:=L) nq gap (by omega : 1≤j+2) hi (o _)
  have vn:=endpoint_safe (L:=L) nq gap (by omega : 1≤j+2+2) hi (o _)
  have vi:=endpoint_safe (L:=L) nq gap (by omega : 1≤j+2) ui (oi _)
  have vm:V L q A (-((j:ℤ)+2)) y≠0:=by
    rw [FusionWidePhysical.flip L nq ny A src.reciprocal,neg_ne_zero]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using vi
  apply XXZ.FusionPhysicalAngularDifference.ordinaryEleven src nq large thin gap lo hi (XXZ.FusionPhysicalAngularDifference.phi_wideEleven src nq large thin prior act ny (by linarith) (by linarith))
    (o _) (o _) (oi _) (oi _) _ vm _ (nb _ (o _)) nr
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using vp
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using vn
theorem fixed_annulusEleven {L j:ℕ} {q y:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:FusionPhysicalPriorRow.Prior L (j+1) q A xs (1/R) J E) (act:0<d q (j+1) xs)
    (ang:Angular L (j+1) q A xs J) (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    difference L j q xs A P J y=(N (j+2) q A P xs).eval y/(D L (j+2) q xs).eval y*
      FusionPhysicalAdjacentSquare.multiplier L (j+2) q A P xs y := by
  by_cases sh:Shell y
  · exact XXZ.FusionPhysicalAngularDifference.identityEleven src nq large thin ang sh
  · apply XXZ.FusionPhysicalAngularDifference.outsideEleven src nq large thin prior act lo hi
    have h : ¬(1/2≤‖y‖ ∧ ‖y‖≤2):=sh
    push Not at h
    by_cases l:‖y‖<1/2
    · exact Or.inl l
    · exact Or.inr (h (by linarith))
theorem hole_fixedEleven {L j:ℕ} {q y:ℂ} {A P J K:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R s:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:FusionPhysicalPriorRow.Prior L (j+1) q A xs (1/R) J E) (act:0<d q (j+1) xs)
    (ang:Angular L (j+1) q A xs J) (holes:FusionPhysicalHoleCoincidence.PhysicalHoles (j+2) q A P xs s K)
    (lo:1/4≤‖y‖) (hi:‖y‖≤4) (hy:K.eval y=0) :
    difference L j q xs A P J y=0 := by
  have mem: y∈K.roots:=(mem_roots holes.monic.ne_zero).mpr hy
  rw [holes.complete] at mem
  have zero: (N (j+2) q A P xs).eval y=0:=isRoot_of_mem_roots (Multiset.mem_filter.mp mem).1
  rw [XXZ.FusionPhysicalAngularDifference.fixed_annulusEleven src nq large thin prior act ang lo hi,zero,zero_div,zero_mul]
theorem negative_regularEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536) :
    DiffContOnCl ℂ (negative L j q xs A P) FusionAnnularRemainder.annulus := by
  have p:=(XXZ.FusionPhysicalPositiveEndpoint.regularEleven (j:=j) src nq large thin).comp regular_inverse.1 regular_inverse.2
  exact ⟨(differentiableOn_const _ |>.mul (differentiableOn_id.pow _)).mul p.1,
    (continuousOn_const.mul (continuousOn_id.pow _)).mul p.2⟩
end XXZ.FusionPhysicalAngularDifference
end

import XXZ.PhaseThreeRadiusBandRatio
import XXZ.PhaseThreeRadiusZero
import XXZ.PhaseThreeRadiusCounts
/-! The strict radial estimate for the actual reciprocal equations.
    From ../lean/XXZ/ (4.19), FusionPhysicalTransferZeroFactor.layer, Factors,
    StepElevenBandsBound lines 635–727, and StepElevenRadialBound lines 3–20,
    218–268 and 278–285. The outer interface uses Window.source directly. -/
noncomputable section
open Polynomial Set
namespace XXZ.FusionPhysicalTransferZeroFactor
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAdjacentTelescope (B marked marked_monic)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalInteriorDegrees (H)

open FusionPhysicalBasicTransfer (den T)
open FusionPhysicalAdjacentSquare (numerator)
open FusionWronskianRootShell (shell)
private theorem layer {L:ℕ} {A P:ℂ[X]} {xs:Layers} {q:ℂ}
    (src:Source L q A P xs) (i:ℕ) : ∀z∈(B q i xs).roots,1/2≤‖z‖ ∧ ‖z‖≤2 := by
  intro z hz
  rw [B,FusionPhysicalAllPositiveShell.root_list] at hz
  exact FusionPhysicalFirstUniform.middle_bound src.shell _ z hz
theorem constant_le_squareNineEleven {q:ℂ} {R:ℝ} (_large:R=256) : XXZ.FusionPhysicalBandRatio.constantNineEleven R q≤(XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^2 := by
  have square:=(XXZ.FusionPhysicalLayerConstant.budget_leNineEleven XXZ.StepElevenProduct.improved R q).1
  change 594*13*‖q‖≤_ at square
  have nonneg:0≤(40*256)*‖q‖:=by positivity
  unfold XXZ.FusionPhysicalBandRatio.constantNineEleven
  nlinarith only [square,nonneg]
theorem constant_smallNineEleven {q:ℂ} {R:ℝ} (large:R=256) (sm:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) :
    XXZ.FusionPhysicalBandRatio.constantNineEleven R q≤1/512 := by
  have en:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have eq:=pow_le_pow_left₀ en (by linarith : XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1/744) 2
  exact (XXZ.FusionPhysicalTransferZeroFactor.constant_le_squareNineEleven large).trans (by linarith only [eq])
/-- Four physical circle comparisons. The error keeps the full order of
the contribution of the deeper Baxter roots. -/
theorem dataNineEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (sm:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (last:Active xs (j+3)) :
    FusionTransferZeroFactor.Data (B q j xs) (B q (j+2) xs) (numerator L (j+2) q A P xs)
      (den L j q xs) (16*(XXZ.FusionPhysicalBandRatio.constantNineEleven R q)^(H (j+2) xs)) := by
  have gap:2*‖q‖<1/8:=by
    have h:8≤R^2:=by nlinarith [sq_nonneg (R-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg q),thin]
  have pos:0≤XXZ.FusionPhysicalBandRatio.constantNineEleven R q:=by unfold XXZ.FusionPhysicalBandRatio.constantNineEleven;positivity
  have eta0:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have upper:=XXZ.FusionPhysicalTransferZeroFactor.constant_smallNineEleven (q:=q) large sm
  have order:=FusionPhysicalPreviousLayer.occupied_H (j:=j+2) last
  have err:16*(XXZ.FusionPhysicalBandRatio.constantNineEleven R q)^(H (j+2) xs)≤1/32:=by
    have p:=pow_le_pow_of_le_one pos (show XXZ.FusionPhysicalBandRatio.constantNineEleven R q≤1 by linarith) order
    rw [pow_one] at p
    linarith
  refine ⟨marked_monic _,marked_monic _,layer src _,layer src _,
    fun z lo hi=>FusionPhysicalBasicTransfer.den_off (j:=j) src nq gap ⟨lo,hi⟩,
    ⟨by positivity,err⟩,?_⟩
  intro z circle
  have win:FusionPhysicalBandRatio.Inner z ∨ FusionPhysicalBandRatio.Outer z:=by
    rcases circle with h|h|h|h
    · left;exact ⟨h.ge,by linarith⟩
    · left;exact ⟨by linarith,h.le⟩
    · right;exact ⟨h.ge,by linarith⟩
    · right;exact ⟨by linarith,h.le⟩
  have hz:z∈FusionPhysicalBasicTransfer.band:=by
    rcases win with h|h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have outside:‖z‖<1/2 ∨ 2<‖z‖:=by
    rcases win with h|h
    · left;linarith [h.2]
    · right;linarith [h.1]
  have nz (i:ℕ):(B q i xs).eval z≠0:=by
    intro eq
    obtain ⟨l,u⟩:=layer src i z ((mem_roots (marked_monic _).ne_zero).mpr eq)
    rcases outside with h|h <;> linarith
  change ‖T L j q A P xs z/(_/_)-1‖≤_
  rw [FusionPhysicalBasicTransfer.on_ordinary src nq gap hz (nz j) (nz (j+2)),
    mul_div_cancel_left₀ _ (div_ne_zero (nz j) (nz (j+2))),add_sub_cancel_left]
  simpa only [show ((j+2:ℕ):ℤ)+2=(j:ℤ)+4 by omega] using
    XXZ.FusionPhysicalBandRatio.adjacentNineEleven src nq large thin (by linarith) last win
def Factors (L j:ℕ) (q:ℂ) (A P:ℂ[X]) (xs:Layers) (base:ℝ) : Prop :=
  ∃S K:ℂ[X], S.Monic ∧ S.natDegree+(B q (j+2) xs).natDegree=(B q j xs).natDegree ∧
    S.roots=shell (numerator L (j+2) q A P xs) (1/8) 8 ∧
    (∀z∈S.roots,3/4<‖z‖ ∧ ‖z‖<4/3) ∧ numerator L (j+2) q A P xs=S*K ∧
    ∀z∈closure (FusionAnnularUnits.annulus (1/8)), ‖K.eval z/(den L j q xs).eval z-1‖≤256*base^(H (j+2) xs)
theorem physicalNineEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (sm:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (last:Active xs (j+3)) :
    Factors L j q A P xs (XXZ.FusionPhysicalBandRatio.constantNineEleven R q) := by
  obtain ⟨S,K,m,degs,rs,loc,fac,unit⟩:=FusionTransferZeroFactor.normalized (XXZ.FusionPhysicalTransferZeroFactor.dataNineEleven src nq large thin sm last)
  refine ⟨S,K,m,degs,rs,?_,fac,fun z hz=>(unit z hz).trans_eq (by ring)⟩
  obtain ⟨J,E,pr,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin last (j+1) (by omega)
  intro z zr
  obtain ⟨lo,hi⟩:=loc z zr
  have out:¬FusionPhysicalTransferAnnulus.Band z:=by
    intro band
    have ne:=(XXZ.FusionPhysicalTransferAnnulus.comparisonNineEleven src nq large thin sm last pr ang band).2.2
    have atz:S.eval z=0:=isRoot_of_mem_roots zr
    exact ne (by simp only [FusionPhysicalAdjacentSquare.multiplier,fac,eval_mul,atz,zero_mul,zero_div])
  exact ⟨lt_of_not_ge (fun h=>out (Or.inl ⟨lo.le,h⟩)),lt_of_not_ge (fun h=>out (Or.inr ⟨h,hi.le⟩))⟩
theorem coarseNineEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (sm:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (last:Active xs (j+3)) :
    Factors L j q A P xs ((XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^2) := by
  obtain ⟨S,K,m,degs,rs,loc,fac,unit⟩:=XXZ.FusionPhysicalTransferZeroFactor.physicalNineEleven src nq large thin sm last
  refine ⟨S,K,m,degs,rs,loc,fac,fun z hz=>(unit z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold XXZ.FusionPhysicalBandRatio.constantNineEleven;positivity)
    (XXZ.FusionPhysicalTransferZeroFactor.constant_le_squareNineEleven large) _) (by norm_num)
end XXZ.FusionPhysicalTransferZeroFactor
end
noncomputable section
namespace XXZ.FusionPhysicalWiderBudget

/-- Two inequalities suffice when even rows are compared directly to roots of unity. -/
theorem tightNineEleven {q:ℂ} (size:‖q‖≤(1/4294967296:ℝ)) :
    ‖q‖*(256:ℝ)^2≤1/65536 ∧ 744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved (256:ℝ) q≤1 := by
  refine ⟨(mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans (by norm_num),?_⟩
  unfold XXZ.FusionPhysicalLayerConstant.etaNineEleven
  rw [mul_comm,←le_div_iff₀ (by norm_num : (0:ℝ)<744)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,max_le ?_ ?_⟩
  · norm_num [XXZ.StepElevenProduct.improved]
    linarith only [size]
  · linarith only [size]
end XXZ.FusionPhysicalWiderBudget
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalRadialImprovement
open FusionPhysicalAnnulus (selected edge)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAdjacentTelescope (B)
theorem transfer_stepsNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) : FusionPhysicalAllPositiveShell.LocalEleven q xs (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) := by
  intro j _ next Q qm deg loc
  obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil _ next
  obtain ⟨a,ha,_⟩:=List.mem_map.mp hy
  obtain ⟨ha,e⟩:=List.mem_filter.mp ha
  have idx:a.1=edge (j+2):=by simpa using e
  have active:Active xs (j+3):=⟨a,ha,by unfold edge at idx;omega⟩
  obtain ⟨S,K,sm,degs,_,sl,fac,unit⟩:=XXZ.FusionPhysicalTransferZeroFactor.coarseNineEleven src nq large thin small active
  refine ⟨S,sm,degs,sl,?_⟩
  have two:2≤FusionPhysicalInteriorDegrees.H (j+2) xs:=by
    have h:=FusionPhysicalReciprocalRootDisk.twice_length q (j+2) xs
    have b:=List.length_pos_of_ne_nil next
    omega
  apply XXZ.FusionPhysicalTransferStep.stepNineEleven src nq large thin small active two sm sl qm deg loc
  intro z circle
  have ins:z∈closure (FusionAnnularUnits.annulus (1/8)):=by
    apply subset_closure
    simp only [FusionAnnularUnits.annulus,Set.mem_inter_iff,Metric.mem_ball,dist_zero_right,Set.mem_compl_iff,Metric.mem_closedBall,not_le]
    rcases circle with e|e <;> rw [e] <;> norm_num
  have ns: S.eval z≠0:=(FusionPhysicalTransferStep.test_free sm sl circle).2
  rw [FusionPhysicalBasicTransfer.T,fac,eval_mul,div_right_comm,mul_div_cancel_left₀ _ ns]
  exact unit z ins
theorem positiveNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) :
    ∀j:ℕ,∀y∈selected q (edge j) xs,5/7<‖y‖ ∧ ‖y‖<7/5 :=
  XXZ.FusionPhysicalAllPositiveShell.allNineEleven src nq large thin small (XXZ.FusionPhysicalRadialImprovement.transfer_stepsNineEleven src nq large thin small)
theorem allNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) : ∀a∈xs,2/3<‖a.2‖ ∧ ‖a.2‖<3/2 :=
  XXZ.FusionPhysicalCentralRadial.allNineEleven src nq large thin small (XXZ.FusionPhysicalRadialImprovement.positiveNineEleven src nq large thin small)
/-- A single explicit punctured parameter disk, with no hypothesis on the
number of occupied exponents, their multiplicities, or their column type. -/
theorem fixed_disk_wideNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} (src:Source L q A P xs)
    (nq:q≠0) (bound:‖q‖≤(1/4294967296:ℝ)) : ∀a∈xs,2/3<‖a.2‖ ∧ ‖a.2‖<3/2 := by
  obtain ⟨thin,sm⟩:=XXZ.FusionPhysicalWiderBudget.tightNineEleven bound
  exact XXZ.FusionPhysicalRadialImprovement.allNineEleven src nq rfl thin sm
end XXZ.FusionPhysicalRadialImprovement
end

noncomputable section
namespace XXZ.Arithmetic.Exterior.Window
open Polynomial Finset

theorem strict (n : ℕ) : RadialEstimate n := by
  intro q A B eq nq sm v f hroot hbound i
  let u (j : Fin (2*n)) := v j / q^(f j)
  have root : A.roots = univ.val.map (fun j => q^(f j)*u j) := by
    simpa only [u,mul_div_cancel₀ _ (zpow_ne_zero _ nq)] using hroot
  have src := source eq root hbound
  have mem : (f i,u i) ∈ layers f u := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨lo,hi⟩ := FusionPhysicalRadialImprovement.fixed_disk_wideNineEleven src nq sm _ mem
  exact ⟨lt_trans (by norm_num) lo, lt_trans hi (by norm_num)⟩

end XXZ.Arithmetic.Exterior.Window

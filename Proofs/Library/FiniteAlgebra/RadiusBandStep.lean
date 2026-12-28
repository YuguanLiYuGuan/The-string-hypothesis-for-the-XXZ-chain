import XXZ.PhaseThreeRadiusCentral
/-! The two test circles from ../lean/XXZ/ (4.19). StepElevenBandsBound
    lines 5–349 with the supporting lemmas from FusionPhysicalEqualLayerCounts,
    FusionPhysicalAllPositiveShell, FusionPhysicalTransferAnnulus,
    FusionPhysicalTransferStep and FusionRadialCircles.OnTestCircle. -/
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalEqualLayerCounts
open FusionPhysicalAnnulus (selected edge)
open FusionPhysicalRowInduction (Source)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalInteriorDegrees (H)

/-- Multiplicities are retained. The two-step difference of H pays at
least twice the full multiplicity of this layer. -/
theorem next_order (q:ℂ) (r:ℕ) (xs:Layers) :
    2*(selected q (edge r) xs).length+H (r+2) xs≤H r xs := by
  induction xs with
  | nil=>simp [selected,H]
  | cons a xs ih=>
    simp only [selected,List.length_map,List.filter_cons] at ih ⊢
    by_cases eq:a.1=edge r
    · simp only [eq,edge,decide_true,ite_true,List.length_cons,H,List.map_cons,List.sum_cons] at *
      push_cast at *
      omega
    · simp only [eq,decide_false,H,List.map_cons,List.sum_cons] at *
      push_cast at *
      omega
end XXZ.FusionPhysicalEqualLayerCounts
end
namespace XXZ.FusionRadialCircles
def OnTestCircle (z : ℂ) : Prop := ‖z‖=5/7 ∨ ‖z‖=7/5
end XXZ.FusionRadialCircles
noncomputable section
open Polynomial Metric
namespace XXZ.FusionPhysicalAllPositiveShell
open FusionPhysicalRowInduction (Source)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalAnnulus (edge selected)
open FusionPhysicalAdjacentTelescope (B marked marked_monic)
open FusionWronskianRootShell (Comparison signed_count)

def Good (P:ℂ[X]) := ∀z∈P.roots,3/4<‖z‖ ∧ ‖z‖<4/3
def Circle (y:ℂ) := ‖y‖=5/7 ∨ ‖y‖=7/5
theorem root_list (zs:List ℂ) : (marked zs).roots=(zs:Multiset ℂ) := by
  induction zs with
  | nil=>simp [marked]
  | cons a zs ih=>
    change ((X-C a)*marked zs).roots=_
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (marked_monic _).ne_zero),roots_X_sub_C,ih]
    simp

private theorem off {P:ℂ[X]} (mon:P.Monic) (good:Good P) (y:ℂ) (cy:Circle y) : P.eval y≠0 := by
  intro z
  obtain ⟨lo,hi⟩:=good y ((mem_roots mon.ne_zero).mpr z)
  rcases cy with l|r <;> linarith

private theorem good_mul {P Q:ℂ[X]} (p:P.Monic) (q:Q.Monic) (hp:Good P) (hq:Good Q) : Good (P*Q) := by
  intro z hz
  rw [roots_mul (mul_ne_zero p.ne_zero q.ne_zero),Multiset.mem_add] at hz
  exact hz.elim (hp _) (hq _)

private def allowance (n:ℕ) := (1-(1/2:ℝ)^n)/2
private theorem ring_count {P Q:ℂ[X]} (hq:Q.Monic) (deg:Q.natDegree=P.natDegree)
    (good:Good Q) (close:∀y:ℂ,Circle y → ‖P.eval y/Q.eval y-1‖≤1/2) :
    ∀y∈P.roots,5/7<‖y‖ ∧ ‖y‖<7/5 := by
  classical
  have count (r:ℝ) (pos:0<r) (rc:r=5/7 ∨ r=7/5) :
      (∀z:ℂ,‖z‖=r → P.eval z≠0) ∧ spectrumDiskCount P 0 r=spectrumDiskCount Q 0 r := by
    have circle (z:ℂ) (hz:‖z‖=r) : Circle z:=by unfold Circle;rw [hz];exact rc
    have near:Comparison P Q r 0:=by
      refine ⟨fun z hz=>off hq good z (circle z hz),fun _=>1,ScalarTQ.constant (one_ne_zero : (1:ℂ)≠0),?_⟩
      intro z hz
      rw [div_one]
      exact (close z (circle z hz)).trans_lt (by norm_num)
    obtain ⟨non,eq⟩:=signed_count pos near
    exact ⟨non,by omega⟩
  obtain ⟨non,inner⟩:=count (5/7) (by norm_num) (Or.inl rfl)
  obtain ⟨_,outer⟩:=count (7/5) (by norm_num) (Or.inr rfl)
  have zero:spectrumDiskCount Q 0 (5/7)=0:=by
    unfold spectrumDiskCount
    apply Multiset.card_eq_zero.mpr
    apply Multiset.filter_eq_nil.mpr
    intro z hz
    simp only [mem_ball,dist_zero_right,not_lt]
    linarith [(good z hz).1]
  have full:spectrumDiskCount Q 0 (7/5)=Q.roots.card:=by
    unfold spectrumDiskCount
    rw [Multiset.filter_eq_self.mpr (by intro z hz;simp only [mem_ball,dist_zero_right];linarith [(good z hz).2])]
  have card (A:ℂ[X]):A.roots.card=A.natDegree:=by simpa using ((IsAlgClosed.splits A).natDegree_eq_card_roots).symm
  have all:P.roots.filter (fun z=>z∈ball (0:ℂ) (7/5))=P.roots:=by
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    change P.roots.card≤ spectrumDiskCount P 0 (7/5)
    rw [outer,full,card,card,deg]
  intro y hy
  constructor
  · have ne:‖y‖≠5/7:=fun eq=>non y eq (isRoot_of_mem_roots hy)
    apply lt_of_le_of_ne _ (Ne.symm ne)
    by_contra! lt
    have mem:y∈P.roots.filter (fun y=>y∈ball (0:ℂ) (5/7)):=Multiset.mem_filter.mpr ⟨hy,by simpa using lt⟩
    exact (Multiset.card_pos_iff_exists_mem.mpr ⟨y,mem⟩).ne' (inner.trans zero)
  · exact (by simpa using (Multiset.filter_eq_self.mp all y hy))
def LocalEleven (q:ℂ) (xs:Layers) (η:ℝ) : Prop :=
  ∀j:ℕ,selected q (edge j) xs≠[] → selected q (edge (j+2)) xs≠[] →
  ∀Q:ℂ[X],Q.Monic → Q.natDegree=(B q (j+2) xs).natDegree → Good Q →
  ∃S:ℂ[X], S.Monic ∧ S.natDegree+(B q (j+2) xs).natDegree=(B q j xs).natDegree ∧ Good S ∧
    ∀y:ℂ,Circle y → ‖(B q j xs).eval y/(S*Q).eval y-(B q (j+2) xs).eval y/Q.eval y‖≤
      12*(32*η)^(H (j+2) xs)*(‖(B q (j+2) xs).eval y/Q.eval y‖+1)

private theorem compareEleven {u x:ℂ} {η:ℝ} {m n:ℕ} (positive:0≤η) (sm:744*η≤1)
    (two:2≤ m) (step:m<n) (diff:‖u-x‖≤12*(32*η)^m*(‖x‖+1))
    (tail:‖x-1‖≤allowance m) : ‖u-1‖≤allowance n := by
  have pwr:(0:ℝ)≤(1/2:ℝ)^m:=by positivity
  have upper:allowance m≤1/2:=by unfold allowance;linarith
  have mx:=norm_sub_norm_le x (1:ℂ)
  rw [norm_one] at mx
  have xm:‖x‖+1≤5/2:=by linarith only [mx,tail,upper]
  have le:32*η≤(1/11:ℝ)*(1/2):=by linarith only [sm]
  have pw:=pow_le_pow_left₀ (by positivity : 0≤32*η) le m
  rw [mul_pow (1/11:ℝ) (1/2) m] at pw
  have tw:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/11) (by norm_num) two
  have loss:12*(32*η)^m≤((1/2:ℝ)^m)/10 := by
    nlinarith only [pw,mul_le_mul_of_nonneg_right tw pwr,pwr]
  have e:=mul_le_mul loss xm (by positivity) (by positivity)
  have next:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) (show m+1≤n by omega)
  rw [pow_succ] at next
  have tri:‖u-1‖≤‖u-x‖+‖x-1‖:=by simpa only [dist_eq_norm] using dist_triangle u x (1:ℂ)
  unfold allowance at tail ⊢
  linarith only [tri,tail,diff,e,next,pwr]

/-- Q at entry to a step is the product of the previously constructed
factors. Its roots keep the stronger annulus throughout the recursion. -/
theorem comparisonNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (local_step:LocalEleven q xs (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)) (j:ℕ) :
    ∃Q:ℂ[X], Q.Monic ∧ Q.natDegree=(B q j xs).natDegree ∧ Good Q ∧
      ∀y:ℂ,Circle y → ‖(B q j xs).eval y/Q.eval y-1‖≤allowance (H j xs) := by
  generalize eq:H j xs=n
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih=>
    have zero:0≤allowance n:=by unfold allowance;have z:=pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num) (n:=n);linarith
    have mon: (B q j xs).Monic:=marked_monic _
    by_cases nil:selected q (edge j) xs=[]
    · have b:B q j xs=1:=by simp [B,nil,marked]
      exact ⟨1,monic_one,by rw [b],by simp [Good],by simp [b,zero]⟩
    by_cases stop:selected q (edge (j+2)) xs=[]
    · have last:B q (j+2) xs=1:=by simp [B,stop,marked]
      have good:Good (B q j xs):=by
        intro a ha
        rw [B,root_list] at ha
        have k:=XXZ.FusionPhysicalLastMarkedLayer.physicalNineEleven XXZ.StepElevenProduct.improved src nq large thin small last a ha
        exact ⟨by linarith [k.1],by linarith [k.2]⟩
      exact ⟨B q j xs,mon,rfl,good,fun y cy=>by rw [div_self (off mon good y cy),sub_self,norm_zero];exact zero⟩
    have count:=FusionPhysicalEqualLayerCounts.next_order q j xs
    have pos:=List.length_pos_of_ne_nil nil
    have step:H (j+2) xs<n:=by omega
    obtain ⟨Q,qmon,qdeg,qgood,qclose⟩:=ih _ step (j+2) rfl
    obtain ⟨S,smon,deg,sgood,near⟩:=local_step j nil stop Q qmon qdeg qgood
    refine ⟨S*Q,smon.mul qmon,by rw [natDegree_mul smon.ne_zero qmon.ne_zero,qdeg,deg],good_mul smon qmon sgood qgood,?_⟩
    intro y cy
    have sz:=FusionPhysicalReciprocalRootDisk.twice_length q (j+2) xs
    have hl:=List.length_pos_of_ne_nil stop
    exact compareEleven (Real.sqrt_nonneg _) small (by omega) step (near y cy) (qclose y cy)
theorem allNineEleven {L:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (local_step:LocalEleven q xs (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)) (j:ℕ) :
    ∀z∈selected q (edge j) xs,5/7<‖z‖ ∧ ‖z‖<7/5 := by
  obtain ⟨Q,mon,deg,good,close⟩:=XXZ.FusionPhysicalAllPositiveShell.comparisonNineEleven src nq large thin small local_step j
  intro z hz
  apply ring_count (P:=B q j xs) mon deg good (fun y cy=>(close y cy).trans ?_) z
  · rw [B,root_list];exact hz
  · unfold allowance
    have p:0≤(1/2:ℝ)^(H j xs):=by positivity
    linarith
end XXZ.FusionPhysicalAllPositiveShell
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalTransferAnnulus
open FusionPhysicalAnnulus (U N D)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAngularDifference (difference frequency negative)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalAdjacentTelescope (B)
open FusionAngularInverse (phase)
/-- These two closed annuli include all four intermediate radial test circles. -/
def Band (y:ℂ) : Prop :=
  (1/4≤‖y‖ ∧ ‖y‖≤3/4) ∨ (4/3≤‖y‖ ∧ ‖y‖≤4)

private theorem relative {u f g c:ℂ} {e:ℝ} (hu:1/4≤‖u‖)
    (hf:‖f‖≤7/8 ∨ 8/7≤‖f‖) (hg:‖g-u‖≤e) (hc:‖c-u‖≤e) :
    u*(1-f)≠0 ∧ ‖(g-f*c)/(u*(1-f))-1‖≤60*e := by
  have en:0≤e:=(norm_nonneg _).trans hg
  have flip:=norm_sub_norm_le (1:ℂ) f
  have dir:=norm_sub_norm_le f (1:ℂ)
  rw [norm_one] at flip dir
  rw [norm_sub_rev] at dir
  have comp:1+‖f‖≤15*‖1-f‖:=by rcases hf with l|r <;> linarith
  have pos:0<‖1-f‖:=by linarith [norm_nonneg f]
  have un:=mul_ne_zero (norm_pos_iff.mp (by linarith : 0<‖u‖)) (norm_pos_iff.mp pos)
  refine ⟨un,?_⟩
  rw [div_sub_one un,norm_div,norm_mul,div_le_iff₀ (mul_pos (by linarith) pos)]
  rw [show g-f*c-u*(1-f)=(g-u)-f*(c-u) by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  calc
    _ ≤ e+‖f‖*e := add_le_add hg (mul_le_mul_of_nonneg_left hc (norm_nonneg f))
    _ = (1+‖f‖)*e := by ring
    _ ≤ (15*‖1-f‖)*e := mul_le_mul_of_nonneg_right comp en
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg en pos.le)]
theorem boundsNineEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ} {E:ℂ→ℂ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (last:Active xs (j+3)) (pr:Prior L (j+1) q A xs (1/R) J E)
    (ang:Angular L (j+1) q A xs J) {y:ℂ} (hy:Band y) :
    let k:=j+2
    let model:=(U k).eval y*(1-frequency L j q xs J y)
    let z:=(N k q A P xs).eval y/(D L k q xs).eval y
    let t:=FusionPhysicalAdjacentSquare.multiplier L k q A P xs y
    model≠0 ∧ ‖z*t/model-1‖≤300*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^(H k xs) ∧ t≠0 ∧ 1/8≤‖1-frequency L j q xs J y‖ ∧ 1/4≤‖(U k).eval y‖ := by
  dsimp only
  have ep:0≤XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q:=Real.sqrt_nonneg _
  have low:1/4≤‖y‖:=by rcases hy with h|h <;> linarith [h.1]
  have high:‖y‖≤4:=by rcases hy with h|h <;> linarith [h.2]
  have ny:y≠0:=norm_pos_iff.mp (by linarith)
  have iy:‖y⁻¹‖≤4 := by rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr ny)];linarith
  have hpos:0<d q (j+1) xs:=by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨x,hx,ord⟩:=last
    exact ⟨x,hx,by omega⟩
  have phys:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin last (j+1) (by omega)
  let F:=phase (logarithm L (j+1) q xs J) y
  let f:=frequency L j q xs J y
  have near:‖F/y-1‖≤1/256:=XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large (XXZ.FusionPhysicalInteriorHoleLocation.wideNineEleven thin) phys pr hpos ny (by linarith) (by linarith)
  have down:=norm_sub_norm_le (F/y) (1:ℂ)
  have up:=norm_sub_norm_le (1:ℂ) (F/y)
  rw [norm_sub_rev] at up
  rw [norm_one,norm_div] at down up
  have FL:255/256*‖y‖≤‖F‖:=(le_div_iff₀ (norm_pos_iff.mpr ny)).mp (by linarith)
  have FU:‖F‖≤257/256*‖y‖:=(div_le_iff₀ (norm_pos_iff.mpr ny)).mp (by linarith)
  have den:(B q j xs).coeff 0*(B q (j+2) xs).coeff 0=target q (j+1) xs:=by
    simp only [target,FusionPhysicalLayerZero.constant,B,FusionPhysicalAnnulus.edge,coeff_zero_eq_eval_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show (j:ℤ)+2+1=(j:ℤ)+1+2 by ring]
  have mf:=XXZ.FusionPhysicalMarkedGrid.target_modulusNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) (j+1)
  have nz:0<‖target q (j+1) xs‖:=by linarith [mf.1]
  have nf:‖f‖=‖F‖^d q (j+1) xs/‖target q (j+1) xs‖:=by simp only [f,frequency,F,den,norm_div,norm_pow]
  have freq:‖f‖≤7/8 ∨ 8/7≤‖f‖:=by
    rw [nf]
    rcases hy with h|h
    · left;rw [div_le_iff₀ nz]
      have pw:=pow_le_pow_of_le_one (norm_nonneg F) (show ‖F‖≤1 by linarith [h.2]) hpos
      rw [pow_one] at pw
      linarith [mf.1,h.2]
    · right;rw [le_div_iff₀ nz]
      have pw:=pow_le_pow_right₀ (show 1≤‖F‖ by linarith [h.1]) hpos
      rw [pow_one] at pw
      linarith [mf.2,h.1]
  have bare:1/4≤‖(U (j+2)).eval y‖:=by
    by_cases ev:Even (j+2)
    · simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one]
      have a:=norm_sub_norm_le y (-1:ℂ)
      have b:=norm_sub_norm_le (-1:ℂ) y
      rw [norm_sub_rev] at b
      simp only [sub_neg_eq_add,norm_neg,norm_one] at a b
      rcases hy with h|h <;> linarith [h.1,h.2]
    · norm_num [U,ev]
  have ends:=XXZ.FusionPhysicalAngularDifference.ends_closeNineEleven XXZ.StepElevenProduct.improved src nq large thin (by linarith) last low high
  have ord:=FusionPhysicalEqualLayerCounts.next_order q j xs
  have pow:=pow_le_pow_of_le_one (by positivity : 0≤11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (show 11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1 by linarith)
    (show H (j+2) xs≤H j xs by omega)
  obtain ⟨_,err⟩:=relative bare freq ends.1 (ends.2.trans (mul_le_mul_of_nonneg_left pow (by norm_num)))
  have hi:=FusionPhysicalPreviousLayer.occupied_H (j:=j+2) last
  have s:=XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved src nq large thin small last low high
  have left:=s.1.trans (StepElevenEndpoint.loss_small ep small hi)
  have right:=s.2.trans (StepElevenEndpoint.loss_small ep small (show 1≤H j xs by omega))
  obtain ⟨ok,safe⟩:=relative bare freq left right
  have id:=XXZ.FusionPhysicalAngularDifference.fixed_annulusEleven src nq large thin pr hpos ang low high
  unfold difference at id
  change ‖(_-frequency L j q xs J y*_)/_-1‖≤_ at err safe
  rw [id] at err safe
  have sq:=pow_le_pow_left₀ ep (show XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1/744 by linarith) 2
  refine ⟨ok,by linarith only [err],?_,?_,bare⟩
  · intro zero
    rw [zero,mul_zero,zero_div,zero_sub,norm_neg,norm_one] at safe
    linarith only [safe,sq]
  · have a:=norm_sub_norm_le (1:ℂ) f
    have b:=norm_sub_norm_le f (1:ℂ)
    rw [norm_sub_rev] at b
    rw [norm_one] at a b
    change 1/8≤‖1-f‖
    rcases freq with h|h <;> linarith
theorem comparisonNineEleven {L j:ℕ} {q:ℂ} {A P J:ℂ[X]} {xs:Layers} {R:ℝ} {E:ℂ→ℂ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (last:Active xs (j+3)) (pr:Prior L (j+1) q A xs (1/R) J E)
    (ang:Angular L (j+1) q A xs J) {y:ℂ} (hy:Band y) :
    let k:=j+2
    let model:=(U k).eval y*(1-frequency L j q xs J y)
    let z:=(N k q A P xs).eval y/(D L k q xs).eval y
    let t:=FusionPhysicalAdjacentSquare.multiplier L k q A P xs y
    model≠0 ∧ ‖z*t/model-1‖≤300*(11*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^(H k xs) ∧ t≠0 := by
  obtain ⟨a,b,c,_⟩:=XXZ.FusionPhysicalTransferAnnulus.boundsNineEleven src nq large thin small last pr ang hy
  exact ⟨a,b,c⟩
end XXZ.FusionPhysicalTransferAnnulus
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalTransferStep
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAnnulus (selected edge U)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalAngularDifference (frequency negative difference)
open FusionPhysicalAngularInverse (Angular)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalPositiveEndpoint (G)
open FusionReciprocalRemainder (reciprocal)
open FusionPhysicalBasicTransfer (T)
open FusionRadialCircles (OnTestCircle)
open FusionPhysicalAdjacentTelescope (degree_marked)
theorem test_free {Q:ℂ[X]} (mon:Q.Monic) (loc:∀a∈Q.roots,3/4<‖a‖ ∧ ‖a‖<4/3)
    {y:ℂ} (test:OnTestCircle y) : (1/32:ℝ)^Q.natDegree≤‖Q.eval y‖ ∧ Q.eval y≠0 := by
  let zs:=Q.roots.toList
  have le (a:ℂ) (ha:a∈zs) : 1/32≤‖y-a‖:=by
    have ra:=loc a (by simpa [zs] using ha)
    have v:=norm_sub_norm_le y a
    have w:=norm_sub_norm_le a y
    rw [norm_sub_rev] at w
    rcases test with h|h <;> linarith [ra.1,ra.2]
  have prod (l:List ℂ) (f:∀a∈l,1/32≤‖y-a‖) : (1/32:ℝ)^l.length≤‖(l.map (fun a=>y-a)).prod‖:=by
    induction l with
    | nil=>simp
    | cons a l ih=>
      simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
      rw [mul_comm]
      exact mul_le_mul (f _ (by simp)) (ih (fun z hz=>f z (by simp [hz]))) (by positivity) (norm_nonneg _)
  have deg:=(IsAlgClosed.splits Q).natDegree_eq_card_roots
  have ev:=(IsAlgClosed.splits Q).eval_eq_prod_roots_of_monic mon y
  have bound: (1/32:ℝ)^Q.natDegree≤‖Q.eval y‖:=by
    rw [ev,deg]
    simpa [zs,←Multiset.prod_coe,←Multiset.map_coe] using prod zs le
  exact ⟨bound,norm_pos_iff.mp ((pow_pos (by norm_num : 0<(1:ℝ)/32) _).trans_le bound)⟩
private theorem scalarEleven {x b v u g t a:ℂ} {e:ℝ}
    (en:0≤e) (small:e≤1/256) (unit:‖t-1‖≤e) (num:‖a‖≤e)
    (endp:‖u-g‖≤e/16) (bare:‖u‖≤10*‖v‖) (den:1/64≤‖v‖)
    (eq:x*v=t*(v*b+u*a+(u-g)*b)) : ‖x-b‖≤12*e*(‖b‖+1) := by
  have vp:0<‖v‖:=by linarith
  have vn:v≠0:=norm_pos_iff.mp vp
  have rt:=norm_sub_norm_le t (1:ℂ)
  rw [norm_one] at rt
  have tn:‖t‖≤11/10:=by linarith
  have rv:‖v⁻¹‖≤64:=by rw [norm_inv,←one_div,div_le_iff₀ vp];linarith
  have uv:‖u/v‖≤10:=by rw [norm_div,div_le_iff₀ vp];exact bare
  have alg:x-b=(t-1)*b+t*(u/v)*a+t*v⁻¹*(u-g)*b:=by
    field_simp [vn]
    linear_combination eq
  rw [alg]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  simp only [norm_mul]
  have h:=mul_le_mul (mul_le_mul tn uv (norm_nonneg _) (by norm_num)) num (norm_nonneg _) (by norm_num)
  have g':=mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul tn rv (norm_nonneg _) (by norm_num))
    endp (norm_nonneg _) (by norm_num)) (norm_nonneg b)
  nlinarith only [h,g',mul_le_mul_of_nonneg_right unit (norm_nonneg b),en,mul_nonneg en (norm_nonneg b)]

set_option maxHeartbeats 1200000 in
theorem stepNineEleven {L j:ℕ} {q:ℂ} {A P S Q:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (act:Active xs (j+3)) (two:2≤H (j+2) xs)
    (sm:S.Monic) (sl:∀a∈S.roots,3/4<‖a‖ ∧ ‖a‖<4/3)
    (qm:Q.Monic) (qd:Q.natDegree=(B q (j+2) xs).natDegree)
    (ql:∀a∈Q.roots,3/4<‖a‖ ∧ ‖a‖<4/3)
    (unit:∀y:ℂ, OnTestCircle y →
      ‖T L j q A P xs y/S.eval y-1‖≤256*((XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^2)^(H (j+2) xs)) {y:ℂ} (cy:OnTestCircle y) :
    ‖(B q j xs).eval y/(S*Q).eval y-(B q (j+2) xs).eval y/Q.eval y‖≤
      12*(32*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q)^(H (j+2) xs)*(‖(B q (j+2) xs).eval y/Q.eval y‖+1) := by
  let k:=j+2
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q
  let n:=H k xs
  let b:=B q k xs
  let u:=(U k).eval y
  have en:0≤e:=Real.sqrt_nonneg _
  have hn:1≤n:=FusionPhysicalPreviousLayer.occupied_H (j:=j+2) act
  have ea:Active xs (j+2):=by
    obtain ⟨v,hv,ord⟩:=act
    exact ⟨v,hv,by omega⟩
  obtain ⟨J,E,pr,ang,_⟩:=XXZ.FusionPhysicalInteriorHoleLocation.prior_dataEleven src nq large thin ea
  let g:=G L k q xs A P y
  let v:=difference L j q xs A P J y
  have band:FusionPhysicalTransferAnnulus.Band y:=by
    rcases cy with c|c <;> unfold FusionPhysicalTransferAnnulus.Band <;> rw [c] <;> norm_num
  have sh:FusionAngularInverse.Shell y:=by rcases cy with c|c <;> constructor <;> linarith
  obtain ⟨nz,close,_,freq,bare⟩:=XXZ.FusionPhysicalTransferAnnulus.boundsNineEleven src nq large thin small act pr ang band
  let model:=u*(1-frequency L j q xs J y)
  have eqv:=XXZ.FusionPhysicalAngularDifference.fixed_annulusEleven (y:=y) src nq large thin pr
    (show 0<FusionPhysicalSmallerEndpoint.d q (j+1) xs from by
      apply FusionPhysicalSmallerEndpoint.d_positive
      obtain ⟨a,ha,o⟩:=act
      exact ⟨a,ha,by omega⟩) ang (by linarith [sh.1]) (by linarith [sh.2])
  rw [←eqv] at close
  change ‖v/model-1‖≤300*(11*e)^n at close
  have es:744*e≤1:=small
  have hn2:2≤n:=two
  have pw (c:ℝ) (lc:0≤c) (hc:c≤32) : (c*e)^n≤(c/744)^2:=by
    have p:=pow_le_pow_of_le_one (mul_nonneg lc en) (show c*e≤1 by nlinarith [mul_le_mul_of_nonneg_right hc en]) hn2
    exact p.trans (pow_le_pow_left₀ (mul_nonneg lc en) (by nlinarith [mul_le_mul_of_nonneg_left es lc]) _)
  have modelLo:1/32≤‖model‖:=by
    calc
      _ = (1/4:ℝ)*(1/8) := by norm_num
      _ ≤ _ := by simpa only [model,norm_mul] using mul_le_mul bare freq (by norm_num) (norm_nonneg _)
  have good:1/64≤‖v‖:=by
    have dist:=norm_sub_norm_le (1:ℂ) (v/model)
    rw [norm_sub_rev,norm_one,norm_div] at dist
    have lo:1/2≤‖v‖/‖model‖:=by linarith [pw 11 (by norm_num) (by norm_num)]
    have a:=(le_div_iff₀ (show 0<‖model‖ by linarith)).mp lo
    linarith
  have ub:‖u‖≤10*‖v‖:=by
    have dist:=norm_sub_norm_le (1:ℂ) (v/model)
    rw [norm_sub_rev,norm_one,norm_div] at dist
    have lo:4/5≤‖v‖/‖model‖:=by linarith [pw 11 (by norm_num) (by norm_num)]
    have a:=(le_div_iff₀ (show 0<‖model‖ by linarith)).mp lo
    change 4/5*‖u*(1-frequency L j q xs J y)‖≤‖v‖ at a
    rw [norm_mul] at a
    linarith only [a,mul_le_mul_of_nonneg_left freq (norm_nonneg u)]
  have ends:=XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved (y:=y) src nq large thin small act
    (by linarith [sh.1]) (by linarith [sh.2])
  have E₀:0≤(32*e)^n:=by positivity
  have E₁:(32*e)^n≤1/256:=(pw 32 (by norm_num) (le_refl _)).trans (by linarith)
  have t:=unit y cy
  have tbound:‖T L j q A P xs y/S.eval y-1‖≤(32*e)^n:=by
    apply t.trans
    have f:256≤(256:ℝ)^n:=by simpa using pow_le_pow_right₀ (show (1:ℝ)≤256 by norm_num) hn
    apply (mul_le_mul_of_nonneg_right f (pow_nonneg (sq_nonneg e) n)).trans
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right es en]) _
  have gn:‖u-g‖≤(32*e)^n/16:=by
    rw [norm_sub_rev]
    apply ends.1.trans
    change StepElevenEndpoint.loss e n≤_
    rw [StepElevenEndpoint.loss,ite_eq_right (by omega:n≠1),le_div_iff₀ (by norm_num:0<(16:ℝ))]
    have f:16≤(16:ℝ)^n:=by simpa using pow_le_pow_right₀ (show (1:ℝ)≤16 by norm_num) hn
    apply (mul_le_mul_of_nonneg_left f (pow_nonneg (show 0≤2*e by positivity) n)).trans
    rw [←mul_pow,show 2*e*16=32*e by ring]
  have sq:=test_free qm ql cy
  have ss: S.eval y≠0:=(test_free sm sl cy).2
  have nc:(selected q (edge k) xs).length=Q.natDegree:=by
    rw [qd]
    exact (degree_marked _).symm
  have twice:2*Q.natDegree≤n:=by simpa only [←nc] using FusionPhysicalReciprocalRootDisk.twice_length q k xs
  have diff:=XXZ.FusionPhysicalReciprocalRootDisk.disk_orderNineEleven XXZ.StepElevenProduct.improved src nq large thin (show XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1 by linarith [small]) k y (by linarith [sh.2])
  have bn:‖((reciprocal b).eval y-b.eval y)/Q.eval y‖≤(32*e)^n:=by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr sq.2)]
    rw [nc] at diff
    have pw₁: (18:ℝ)^Q.natDegree≤32^Q.natDegree:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have pw₂: (32:ℝ)^(2*Q.natDegree)≤32^n:=pow_le_pow_right₀ (by norm_num) twice
    rw [mul_comm 2 _,pow_mul,pow_two] at pw₂
    have f: (18:ℝ)^Q.natDegree*32^Q.natDegree≤32^n:=(mul_le_mul_of_nonneg_right pw₁ (by positivity)).trans pw₂
    have qq:=mul_le_mul_of_nonneg_left sq.1 E₀
    apply diff.trans (le_trans ?_ qq)
    rw [mul_pow,show (1/32:ℝ)=32⁻¹ by norm_num,inv_pow]
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (by norm_num : 0<(32:ℝ)) _)]
    change 18^Q.natDegree*e^n*32^Q.natDegree≤32^n*e^n
    nlinarith only [mul_le_mul_of_nonneg_right f (pow_nonneg en n)]
  have id:=XXZ.FusionPhysicalBasicTransfer.identityEleven src nq large thin ang sh
  rw [eval_mul]
  apply scalarEleven E₀ E₁ tbound bn gn ub good
  field_simp [sq.2,ss]
  unfold v u g b
  unfold difference at id
  change _*(_-_*_)=_*(_-_*_*_) at id
  unfold difference
  linear_combination id
end XXZ.FusionPhysicalTransferStep
end

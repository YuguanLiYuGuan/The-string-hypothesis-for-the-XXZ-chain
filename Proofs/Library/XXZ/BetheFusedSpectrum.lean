import XXZ.BetheFusedSpinRow
import XXZ.BetheGenericPairedPoints
import XXZ.FcTransferSites
import Mathlib.Logic.Equiv.Fin.Basic

/-! The product of singlets gives a joint vector in the half-filled sector.
At regular spectral parameters the eigenvalue equals the scalar Bethe
formula. Adapted from ../lean/XXZ/BetheFusedSpectrum.lean. The site
labels are from BetheFusedVector.lean and BetheFusedSiteWitness.lean. -/

noncomputable section
open Complex Function XXZ XXZ.Bethe Finset Polynomial
open scoped BigOperators
namespace XXZ.BetheFusion.FusedVector

attribute [local implicit_reducible] Config

def siteOrder (n : ℕ) : Fin n × Bool ≃ Fin (2*n) :=
  (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm n 2))

private theorem order_val (n : ℕ) (i : Fin n) (r : Bool) :
    (siteOrder n (i,r)).val=(if r then 1 else 0)+2*i.val := by cases r <;> rfl

theorem pairedSites_order {J : Type*} (n : ℕ) (f : Fin (2*n) → J) :
    pairedSites n (fun i r => f (siteOrder n (i,r))) = List.ofFn f := by
  induction n with
  | zero => simp [pairedSites]
  | succ n ih =>
    let tail : Fin (2*n) → J := fun i => f ⟨i.val+2,by omega⟩
    have tailEq (i : Fin n) (r : Bool) :
        f (siteOrder (n+1) (i.succ,r))=tail (siteOrder n (i,r)) := by
      apply congrArg f; apply Fin.ext
      dsimp [tail]; rw [order_val,order_val,Fin.val_succ]; omega
    have top : f (siteOrder (n+1) (0,false))=f 0 := rfl
    have next : f (siteOrder (n+1) (0,true))=f 1 := rfl
    simp only [pairedSites,top,next,tailEq,ih tail]
    rw [List.ofFn_succ,List.ofFn_succ]
    rfl

theorem trace_singlets {n : ℕ} {η : ℂ} (hη : sinh η≠0) (t : Fin n → ℂ) (u : ℂ)
    (x : Fin (2*n) → Bool) :
    partialTrace (physicalRow (siteOrder n) η t u) (physStage (siteOrder n) 0) x =
      (2*scatterWeight η u n t/sinh η^(4*n)) * physStage (siteOrder n) 0 x := by
  have diag (s : Bool) :
      physicalRow (siteOrder n) η t u (auxKet s (physStage (siteOrder n) 0)) (addAux s x) =
      (scatterWeight η u n t/sinh η^(4*n))*physStage (siteOrder n) 0 x := by
    have eq := physicalRow_on_singlets (siteOrder n) hη t u
      (fun b => if b=s then 1 else 0) s x
    have vi : (fun z : Option (Fin (2*n)) → Bool =>
        (if z none=s then (1:ℂ) else 0)*physStage (siteOrder n) 0 (fun j => z (some j))) =
        auxKet s (physStage (siteOrder n) 0) := by
      funext z; by_cases h : z none=s <;> simp [auxKet,h,comp_def]
    rw [vi] at eq; simpa using eq
  rw [partialTrace,diag,diag]
  ring

private theorem stage_opposite {n : ℕ} (p : Config n) (h : stage n 0 p ≠ 0) (i : Fin n) :
    spinBit n p i true ≠ spinBit n p i false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨x,y,z⟩ := p
    have hxy := left_ne_zero_of_mul h
    have hz := right_ne_zero_of_mul h
    refine Fin.cases ?_ (fun j => ih z hz j) i
    cases x <;> cases y <;> simp_all [singlet,spinBit]

private theorem sector_support {n : ℕ} (x : Fin (2*n) → Bool)
    (h : physStage (siteOrder n) 0 x ≠ 0) : ∃ v : Sector (2*n) n, x=sectorBits v := by
  let e := siteOrder n
  have opp (i : Fin n) : x (e (i,true)) ≠ x (e (i,false)) := by
    simpa [spinConfig,e] using stage_opposite (spinConfig e x) h i
  let emb : Fin n ↪ Fin (2*n) := ⟨fun i => e (i,x (e (i,true))),
    fun i j he => congrArg Prod.fst (e.injective he)⟩
  let v : Sector (2*n) n := ⟨univ.map emb,by simp⟩
  refine ⟨v,?_⟩
  funext j
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective j
  have hit : e (i,r) ∈ v.1 ↔ x (e (i,true))=r := by
    change _ ∈ univ.map emb ↔ _
    simp only [mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨k,hk⟩
      have eq : (k,x (e (k,true)))=(i,r) := e.injective hk
      obtain rfl := congrArg Prod.fst eq
      exact congrArg Prod.snd eq
    · intro hr; exact ⟨i,congrArg e (Prod.ext rfl hr)⟩
  simp only [sectorBits,hit]
  have oi := opp i
  cases r <;> cases ht : x (e (i,true)) <;> cases hf : x (e (i,false)) <;> simp_all

private theorem bits_inj {L m : ℕ} : Injective (@sectorBits L m) := by
  intro v w h; apply Subtype.ext; ext j; simpa [sectorBits] using congrFun h j

private theorem expand_singlets (n : ℕ) :
    physStage (siteOrder n) 0 = fun x => ∑ v : Sector (2*n) n,
      physStage (siteOrder n) 0 (sectorBits v) * basisAmplitude v x := by
  classical
  funext x
  by_cases h : ∃ v : Sector (2*n) n, x=sectorBits v
  · obtain ⟨v,rfl⟩ := h
    simp [basisAmplitude,bits_inj.eq_iff]
  · have hz : physStage (siteOrder n) 0 x=0 := by_contra fun ne => h (sector_support x ne)
    simp [basisAmplitude,hz,show ∀ v : Sector (2*n) n, x≠sectorBits v from fun v hh => h ⟨v,hh⟩]

private theorem trace_sector_sum {I K : Type*} [DecidableEq I] [Fintype K]
    (η u : ℂ) (δ : Option I → ℂ) (bs : List (Option I))
    (c : K → ℂ) (v : K → SpinAmplitudes I) (x : I → Bool) :
    partialTrace (inhomogeneousSpinRow none η δ bs u) (fun y => ∑ k, c k*v k y) x =
      ∑ k, c k*partialTrace (inhomogeneousSpinRow none η δ bs u) (v k) x := by
  classical
  have lr (b : Option I) (a : ℂ) (w : K → SpinAmplitudes (Option I)) :
      localR none b η a (fun y => ∑ k, c k*w k y) =
        fun y => ∑ k, c k*localR none b η a (w k) y := by
    funext y; by_cases he : y none=y b <;>
      simp [localR,swapSpin,he,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
        mul_left_comm]
  have sumRow (l : List (Option I)) (w : K → SpinAmplitudes (Option I)) :
      inhomogeneousSpinRow none η δ l u (fun y => ∑ k, c k*w k y) =
        fun y => ∑ k, c k*inhomogeneousSpinRow none η δ l u (w k) y := by
    induction l generalizing w with
    | nil => rfl
    | cons b l ih => simp only [inhomogeneousSpinRow,lr,ih]
  have av (s : Bool) : auxKet s (fun y => ∑ k, c k*v k y) =
      fun y => ∑ k, c k*auxKet s (v k) y := by
    funext y; by_cases h : y none=s <;> simp [auxKet,h]
  simp only [partialTrace,av,sumRow,mul_add,sum_add_distrib]

theorem halfFilled_singlet_eigenvector {n : ℕ} {η : ℂ} (hη : sinh η≠0) (t : Fin n → ℂ) :
    ∃ v : Sector (2*n) n → ℂ, v≠0 ∧ ∀ u : ℂ,
      (inhomogeneousSectorTransfer (2*n) n η (pairShifts (siteOrder n) η t) u).mulVec v =
        (2*scatterWeight η u n t/sinh η^(4*n)) • v := by
  classical
  let e := siteOrder n
  let v := fun s : Sector (2*n) n => physStage e 0 (sectorBits s)
  refine ⟨v,?_,?_⟩
  · let x := configBits e (alternating n)
    have hx : physStage e 0 x=1 := by simp [physStage,x]
    obtain ⟨s,hs⟩ := sector_support x (hx ▸ one_ne_zero)
    intro zero
    have hv := congrFun zero s
    simp [v,←hs,hx] at hv
  · intro u
    funext s
    have he := trace_singlets hη t u (sectorBits s)
    conv_lhs at he => arg 2; rw [expand_singlets n]
    simp only [physicalRow,trace_sector_sum] at he
    have order : pairedSites n (fun i r => some (e (i,r))) =
        (List.ofFn (id : Fin (2*n) → Fin (2*n))).map some := by
      rw [pairedSites_order,List.map_ofFn]; rfl
    change ∑ j, _ * v j = _ * v s
    simpa only [e,inhomogeneousSectorTransfer, v, mul_comm,order] using he

private def siteFactor (η y d : ℂ) := sinh (y+d)*sinh (y-d)/sinh η^2

private theorem pair_site_factor (η y : ℂ) {n : ℕ} (t : Fin n → ℂ) :
    transferSiteFactor (2*n) η (latticeSitePolynomial (pairShifts (siteOrder n) η t)) y =
      ∏ i, (siteFactor η y (t i) * siteFactor η y (t i+η)) := by
  let e := siteOrder n
  rw [latticeSitePolynomial,transferSiteFactor_product]
  change (∏ j, siteFactor η y (pairShifts e η t j)) = _
  rw [←e.prod_comp (fun j => siteFactor η y (pairShifts e η t j)),Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  simp [pairShifts,mul_comm]

private theorem first_root_cancel (η u A : ℂ) (hη : sinh η≠0)
    (ha : sinh (A-u)≠0) (hb : sinh (A+η+u)≠0) :
    (siteFactor η (u+η) A*siteFactor η (u+η) (A+η))*transferRootFirst A η u =
      inWeight η u A*outWeight η u A/sinh η^4 := by
  have m : sinh (u+η-A)=sinh (u-A+η) := by congr 1; ring
  have w : sinh (u+η-(A+η)) = -sinh (A-u) := by rw [←sinh_neg]; congr 1; ring
  have z : sinh ((A+η)-u) = -sinh (u-A-η) := by rw [←sinh_neg]; congr 1; ring
  unfold siteFactor transferRootFirst inWeight outWeight
  rw [w,z,m,show u+η+A=A+η+u by ring,show u+η+(A+η)=u+A+η+η by ring,add_comm A u]
  field_simp [hη,ha,hb]

private theorem second_root_cancel (η u A : ℂ) (hη : sinh η≠0)
    (ha : sinh (u-A)≠0) (hb : sinh (u+(A+η))≠0) :
    (siteFactor η u A*siteFactor η u (A+η))*transferRootSecond A η u =
      inWeight η u A*outWeight η u A/sinh η^4 := by
  unfold siteFactor transferRootSecond inWeight outWeight
  rw [show u-(A+η)=u-A-η by ring,show u+(A+η)+η=u+A+η+η by ring]
  field_simp [hη,ha,hb]

theorem scatterWeight_prod (η u : ℂ) (n : ℕ) (t : Fin n → ℂ) :
    scatterWeight η u n t = ∏ i, (inWeight η u (t i)*outWeight η u (t i)) := by
  induction n with
  | zero => simp [scatterWeight]
  | succ n ih => rw [scatterWeight,Fin.prod_univ_succ,ih]

/-- The two summands in the scalar Bethe formula have the same product of
weights after cancellation of their rapidity denominators. Their boundary
prefactors then add to two. -/
theorem siteTransferEigenvalue_paired {n : ℕ} {η u : ℂ} (hη : sinh η≠0)
    (t : Fin n → ℂ) (hu : TransferSpectralParameterRegular η t u) :
    siteTransferEigenvalue (2*n) η t (latticeSitePolynomial (pairShifts (siteOrder n) η t)) u =
      2*scatterWeight η u n t/sinh η^(4*n) := by
  let f := fun y i => siteFactor η y (t i)*siteFactor η y (t i+η)
  have prodval : (∏ i, (inWeight η u (t i)*outWeight η u (t i)/sinh η^4)) =
      scatterWeight η u n t / sinh η^(4*n) := by
    rw [scatterWeight_prod,prod_div_distrib]
    simp [pow_mul]
  have one : (∏ i, f (u+η) i)*(∏ i, transferRootFirst (t i) η u) =
      scatterWeight η u n t / sinh η^(4*n) := by
    rw [←prod_mul_distrib,←prodval]
    apply prod_congr rfl; intro i _
    exact first_root_cancel η u (t i) hη (hu.2.2.2 i).1 (hu.2.2.2 i).2.1
  have two : (∏ i, f u i)*(∏ i, transferRootSecond (t i) η u) =
      scatterWeight η u n t / sinh η^(4*n) := by
    rw [←prod_mul_distrib,←prodval]
    apply prod_congr rfl; intro i _
    exact second_root_cancel η u (t i) hη (hu.2.2.2 i).2.2.2 (hu.2.2.2 i).2.2.1
  simp only [siteTransferEigenvalue,pair_site_factor]
  change (1+_)* (∏ i, f (u+η) i) * _ + (∏ i, f u i)*((1-_) * _) = _
  rw [mul_assoc,one,mul_left_comm (∏ i, f u i),two]
  ring

def nodes {n : ℕ} (η : ℂ) (t : Fin n → ℂ) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i => cosh (2*t i)) (fun i => cosh (2*(t i+η)))

theorem nodes_eq_siteNodes {η q : ℂ} {n : ℕ} {t a : Fin n → ℂ}
    (hq : exp η=q) (ha : ∀ i, exp (2*t i)=a i) :
    nodes η t = XXZ.Bethe.siteNodes q a := by
  funext j
  cases j with
  | inl i => simp [nodes, XXZ.Bethe.siteNodes, XXZ.Bethe.siteAbscissa, cosh,exp_neg,ha]
  | inr i =>
    have e : exp (2*η)=q^2 := by rw [two_mul,exp_add,hq,pow_two]
    have ei : exp (2*(t i+η))=q^2*a i := by rw [mul_add,exp_add,ha,e,mul_comm]
    simp [nodes, XXZ.Bethe.siteNodes, XXZ.Bethe.siteAbscissa, cosh,exp_neg, ei]

def nodeIndex (n : ℕ) : Fin n × Bool → Fin n ⊕ Fin n :=
  fun p => if p.2 then .inr p.1 else .inl p.1

theorem nodeIndex_injective (n : ℕ) : Injective (nodeIndex n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp_all [nodeIndex]

theorem paired_cosh_eq {n : ℕ} (η : ℂ) (A : Fin n → ℂ) (j : Fin (2*n)) :
    cosh (2*pairShifts (siteOrder n) η A j) = nodes η A (nodeIndex n ((siteOrder n).symm j)) := by
  rcases (siteOrder n).surjective j with ⟨⟨i,r⟩,rfl⟩
  cases r <;> simp [nodeIndex,nodes,pairShifts]

end XXZ.BetheFusion.FusedVector

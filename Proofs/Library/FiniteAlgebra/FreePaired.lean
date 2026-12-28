import XXZ.FcComplete
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import XXZ.FcSiteAnalyticDense
import XXZ.PhaseThreeBaxterRows
import XXZ.PhaseThreeFreePhysical
import XXZ.FcEtale
section
-- PhaseThreeFreePairedNodes

/-! Step 60, free point §2. The paired-site argument in FcComplete
is used off X=0. We need the interpolation nodes for complex η.
In BetheGenericPairedPoints.separated_shifted_abscissae_powers
the only powers to distinguish for these nodes are the pairs
(0,2), (-1,3), (1,-1), (1,3). This needs sinh η ≠ 0 and cosh η ≠ 0.
In particular no assertion about separation is made at X=0.

The proofs below adapt BetheGenericPairedPoints (pairedAbscissae,
center_ne_pairedAbscissa), BethePairedGeometry (pairedNodes_formula
and paired_geometry_of_separated), and FcPairedPencil
(inj_of_sep and Regular.paired_spectrum). -/
noncomputable section
open Complex Polynomial Finset XXZ.BetheFusion.FusedVector Function
namespace XXZ.Step60.Free.Physical.Paired
open Bethe Step37 Step37.FcWronskian Step37.FcPairing

structure Powers (q : ℂ) : Prop where
  site : q^(0:ℤ) ≠ q^(2:ℤ)
  edge : q^(-1:ℤ) ≠ q^(3:ℤ)
  low : q^(1:ℤ) ≠ q^(-1:ℤ)
  high : q^(1:ℤ) ≠ q^(3:ℤ)

theorem powers_of_ne {η : ℂ} (hs : sinh η ≠ 0) (hc : cosh η ≠ 0) :
    Powers (exp η) := by
  let q := exp η
  have hq : q ≠ 0 := exp_ne_zero _
  have h : q ≠ q⁻¹ := by
    intro he
    apply hs
    rw [sinh,exp_neg,sub_eq_zero.mpr he,zero_div]
  have h₂ : q^2 ≠ 1 := by
    intro he
    apply h
    exact (inv_eq_of_mul_eq_one_right (show q*q = 1 by rw [←sq,he])).symm
  have h₃ : q^2 ≠ -1 := by
    intro he
    apply hc
    rw [cosh,exp_neg]
    change (q+q⁻¹)/2 = 0
    field_simp
    linear_combination he
  have h₄ : q^4 ≠ 1 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact fun ht => (sq_eq_one_iff.mp ht).elim h₂ h₃
  change Powers q
  constructor
  · simpa using h₂.symm
  · intro he
    apply h₄
    have he' : q⁻¹ = q^3 := by simpa using he
    rw [show 4 = 3+1 by decide,pow_succ,←he',inv_mul_cancel₀ hq]
  · simpa using h
  · intro he
    apply h₂
    have he' : q = q^3 := by simpa using he
    apply mul_right_cancel₀ hq
    rw [one_mul,←pow_succ]
    exact he'.symm

private theorem pairedAbscissae_injective {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (n1 : Powers q) (na : ∀ i, a i≠0)
    (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a) : Injective (pairedAbscissae q a) := by
  rintro (_|⟨i,b⟩) (_|⟨j,c⟩) eq
  · rfl
  · have h := separated_anchor nq na h j (if c then 3 else -1) (by cases c <;> norm_num)
    exact (h eq.symm).elim
  · have h := separated_anchor nq na h i (if b then 3 else -1) (by cases b <;> norm_num)
    exact (h eq).elim
  · obtain ⟨rfl,k⟩ := (separated_shifted_abscissae_powers nq na h i j
      (if b then 3 else -1) (if c then 3 else -1)
      (by cases b <;> norm_num) (by cases c <;> norm_num)).mp eq
    cases b <;> cases c
    · rfl
    · exact (n1.edge k).elim
    · exact (n1.edge k.symm).elim
    · rfl

private theorem center_ne_pairedAbscissa {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (n1 : Powers q) (na : ∀ i, a i≠0)
    (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i : Fin m) (j : Option (Fin m × Bool)) : siteAbscissa (q*a i)≠pairedAbscissae q a j := by
  cases j with
  | none => simpa [pairedAbscissae] using separated_anchor nq na h i 1 (by norm_num)
  | some p =>
    obtain ⟨j,c⟩ := p
    intro e
    obtain ⟨_,bad⟩ := (separated_shifted_abscissae_powers nq na h i j 1 (if c then 3 else -1)
      (by norm_num) (by cases c <;> norm_num)).mp (by simpa [pairedAbscissae] using e)
    cases c
    · exact n1.low bad
    · exact n1.high bad

private theorem reflected (η u : ℂ) : crossingVariable η (-u)=crossingVariable η (u-η) := by
  rw [crossingVariable,crossingVariable,show 2*(-u)+η= -(2*(u-η)+η) by ring,cosh_neg]

private theorem fused_edge (η : ℂ) {m : ℕ} (A : Fin m → ℂ) (i : Fin m) (b : Bool) :
    crossingVariable η (pairedEdge (pairShifts (siteOrder m) η A) (siteOrder m (i,b))) =
      if b then crossingVariable η (A i+η) else crossingVariable η (A i-η) := by
  cases b <;> simp [pairedEdge,pairShifts,reflected]

private theorem s_exp (w : ℂ) : siteAbscissa (exp w)=cosh w := by simp [siteAbscissa,cosh,exp_neg]

private theorem powers (η A : ℂ) (k : ℤ) :
    siteAbscissa (exp η^k*exp (2*A))=cosh (2*A+(k:ℂ)*η) := by
  rw [←exp_int_mul,←exp_add,s_exp,add_comm]

private def pairedLabel (m : ℕ) : Fin (2*m+1) → Option (Fin m × Bool) :=
  Fin.cases none (fun j => some ((siteOrder m).symm j))

private theorem label_inj (m : ℕ) : Injective (pairedLabel m) := by
  intro i; induction i using Fin.cases with
  | zero => intro j; induction j using Fin.cases <;> simp [pairedLabel]
  | succ i =>
    intro j; induction j using Fin.cases with
    | zero => simp [pairedLabel]
    | succ j => simp [pairedLabel]

private theorem pairedNodes_formula (η : ℂ) {m : ℕ} (A : Fin m → ℂ) :
    pairedNodes η (pairShifts (siteOrder m) η A) =
      pairedAbscissae (exp η) (fun i => exp (2*A i)) ∘ pairedLabel m := by
  funext j
  induction j using Fin.cases with
  | zero => simp [pairedNodes,pairedLabel,pairedAbscissae,crossingVariable,s_exp]
  | succ j =>
    obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
    simp only [pairedNodes,Fin.cases_succ,comp_apply,pairedLabel,Equiv.symm_apply_apply,
      pairedAbscissae,fused_edge,powers]
    cases b <;> simp [crossingVariable] <;> congr 1 <;> ring

private theorem hyperbolic_regular (z : ℂ) (p : exp (2*z)≠1) (m : exp (2*z)≠-1) :
    sinh z≠0 ∧ cosh z≠0 := by
  rw [two_mul,exp_add] at p m
  constructor
  · intro zero
    have eq : exp z=(exp z)⁻¹ := by rw [sinh,exp_neg] at zero; linear_combination 2*zero
    apply p
    calc _ = (exp z)⁻¹*exp z := congrArg (· * exp z) eq
         _ = _ := inv_mul_cancel₀ (exp_ne_zero z)
  · intro zero
    have eq : exp z= -(exp z)⁻¹ := by rw [cosh,exp_neg] at zero; linear_combination 2*zero
    apply m
    calc _ = (-(exp z)⁻¹)*exp z := congrArg (· * exp z) eq
         _ = _ := by rw [neg_mul,inv_mul_cancel₀ (exp_ne_zero z)]

set_option maxHeartbeats 600000 in
/-- The explicit forbidden powers separate all the interpolation nodes,
protect the central evaluations, and ensure that the fused site shifts
and the spectral origin are regular. -/
theorem paired_geometry_of_separated {m : ℕ} (η : ℂ) (A : Fin m → ℂ)
    (η₀ : sinh η ≠ 0) (cη : cosh η ≠ 0)
    (h : SeparatedRapidities (shiftedForbiddenPowers (exp η) 8) (fun i => exp (2*A i))) :
    let δ₀ := pairShifts (siteOrder m) η A
    Injective (pairedNodes η δ₀) ∧
      (∀ i j, crossingVariable η (A i)≠crossingVariable η (A j-η) ∧
        crossingVariable η (A i)≠crossingVariable η (A j+η)) ∧
      (∀ j, sinh (2*δ₀ j)≠0) ∧ TransferSpectralParameterRegular η A 0 := by
  let q := exp η
  let a := fun i => exp (2*A i)
  have nq : q≠0 := exp_ne_zero η
  have n1 : Powers q := powers_of_ne η₀ cη
  have na (i) : a i≠0 := exp_ne_zero _
  have nz (i : Fin m) : (sinh (A i)≠0 ∧ cosh (A i)≠0) ∧ (sinh (A i+η)≠0 ∧ cosh (A i+η)≠0) := by
    have z := (separated_shifted_not_sign nq h i 0 (by norm_num)).1
    have s := (separated_shifted_not_sign nq h i 2 (by norm_num)).1
    have ex : exp (2*(A i+η)) = q^(2:ℤ)*a i := by
      dsimp [q,a]
      rw [mul_add,exp_add,←exp_int_mul]; norm_num; ring
    exact ⟨hyperbolic_regular _ (by simpa using z.1) (by simpa using z.2),
      hyperbolic_regular _ (ex ▸ s.1) (ex ▸ s.2)⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [pairedNodes_formula]
    exact (pairedAbscissae_injective nq n1 na h).comp (label_inj m)
  · intro i j
    have lm := center_ne_pairedAbscissa nq n1 na h i (some (j,false))
    have lp := center_ne_pairedAbscissa nq n1 na h i (some (j,true))
    have ce : siteAbscissa (q*a i)=crossingVariable η (A i) := by
      simpa [q,a,crossingVariable] using powers η (A i) 1
    have low : pairedAbscissae q a (some (j,false))=crossingVariable η (A j-η) := by
      calc _ = cosh (2*A j+((-1:ℤ):ℂ)*η) := powers η (A j) (-1)
           _ = _ := by unfold crossingVariable; norm_num; congr 1; ring
    have high : pairedAbscissae q a (some (j,true))=crossingVariable η (A j+η) := by
      calc _ = cosh (2*A j+((3:ℤ):ℂ)*η) := powers η (A j) 3
           _ = _ := by unfold crossingVariable; norm_num; congr 1; ring
    rw [← ce,← low,← high]
    exact ⟨lm,lp⟩
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
    cases b
    · simpa [pairShifts,sinh_two_mul] using mul_ne_zero (mul_ne_zero two_ne_zero (nz i).1.1) (nz i).1.2
    · simpa [pairShifts,sinh_two_mul] using mul_ne_zero (mul_ne_zero two_ne_zero (nz i).2.1) (nz i).2.2
  · refine ⟨by simpa using η₀,by simp,by simpa using cη,fun i => ?_⟩
    simpa using And.intro (nz i).1.1 (And.intro (nz i).2.1 (And.intro (nz i).2.1 (nz i).1.1))

variable {n : ℕ} {η q : ℂ} {θ : Fin (2*n) → ℂ}
  {x : Index n → ℂ} {v : Fin n → ℂ} {r : ℝ}

private theorem inj_of_sep {a : Fin n → ℂ} (nq : q≠0) (n1 : Powers q)
    (na : ∀ i, a i≠0) (sep : SeparatedRapidities (shiftedForbiddenPowers q 8) a) :
    Injective (siteNodes q a) := by
  have hs := separated_shifted_abscissae_powers nq na sep
  rintro (i|i) (j|j) h
  · simpa using ((hs i j 0 0 (by norm_num) (by norm_num)).mp (by simpa [siteNodes] using h))
  · have e := (hs i j 0 2 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h)
    exact (n1.site e.2).elim
  · have e := (hs i j 2 0 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h)
    exact (n1.site e.2.symm).elim
  simpa using ((hs i j 2 2 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h))

theorem paired_spectrum (h : Regular η θ x v) (cη : cosh η ≠ 0)
    (sep : SeparatedRapidities (shiftedForbiddenPowers (exp η) 8)
      (fun i => exp (2*halfShift η v i)))
    (hr : SwapRadius (2*n) n η r) (ht : SmallSites r θ)
    (u : ℂ) (ru : TransferSpectralParameterRegular η (halfShift η v) u) :
    siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u ∈
      spectrum ℂ (inhomogeneousSectorTransfer (2*n) n η θ u) := by
  let A := halfShift η v
  let d := pairShifts (siteOrder n) η A
  have inj := inj_of_sep (exp_ne_zero _) (powers_of_ne h.eta cη)
    (fun _ => exp_ne_zero _) sep
  obtain ⟨sample,centers,simple,r0⟩ := paired_geometry_of_separated η A h.eta cη sep
  have he := h.eta
  obtain ⟨δ,conv,pencil,regular⟩ :=
    exists_regular_paired_site_shifts η A θ inj h.paired_avoid simple
  obtain ⟨Q,qd,qe⟩ := h.paired_candidate
  obtain ⟨w,wn,hw⟩ := singletPolynomial_physical he A
  have hf : (physicalSitePencilParameters (L:=2*n) η u A
      (latticeSitePolynomial d) (latticeSitePolynomial θ)).Infinite := by
    apply infinite_physical_pencil_of_paired_polynomials he A u ru r0 d (latticeSitePolynomial θ)
      (singletPolynomial η A) Q (fun j => ((siteOrder n).symm j).2)
      (singletPolynomial_degree η A) qd (singletPolynomial_candidate he A) qe w wn hw sample
      (fun j => pairedEdge_fused_zero η A j) _ δ conv pencil regular
    intro j
    change (singletPolynomial η A).eval (crossingVariable η (-pairedEdge d j))≠0
    rw [pairedEdge_fused_center]
    exact singlet_center_ne_zero he A _ (centers _)
  obtain ⟨e,hb,hg⟩ := physical_pencil_target hf
  rwa [near_site_spectrum h.eta hr u ht hb] at hg

end XXZ.Step60.Free.Physical.Paired
end
end
section
-- PhaseThreeFreePairedGeneric

/-! Step 60, free point §2 and (F). The arguments in
FcOrderedSep.generic_separation, FcPairedRegular and
FcComplete.paired_physical work over ℂ once the regular
crossing variables have infinite image. The differential
of u ↦ cosh(2u+η) is nonzero at u=0 when sinh η ≠ 0.
The polynomial identity is used at every u with nonvanishing
sinh(2u+η), without requiring regular Bethe denominators. -/
noncomputable section
open Complex Filter Matrix Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical.Paired
open Step33 Step37 Bethe Step37.FcWronskian Step37.FcPairing
variable {n : ℕ} {η : ℂ} {θ : Fin (2*n) → ℂ} {x : Index n → ℂ} {v : Fin n → ℂ}

theorem infinite_crossing (hη : sinh η ≠ 0) {S : Set ℂ} (hs : S ∈ 𝓝 (0:ℂ)) :
    (crossingVariable η '' S).Infinite := by
  have hd : HasStrictDerivAt (crossingVariable η) (sinh η * 2) 0 := by
    simpa using! ((((hasStrictDerivAt_id (0:ℂ)).const_mul 2).add_const η).ccosh)
  apply infinite_of_mem_nhds (crossingVariable η 0)
  rw [←hd.map_nhds_eq (mul_ne_zero hη two_ne_zero)]
  exact image_mem_map hs

theorem paired_infinite {A : Fin n → ℂ} (hη : sinh η ≠ 0)
    (h0 : TransferSpectralParameterRegular η A 0) :
    (crossingVariable η '' {u | TransferSpectralParameterRegular η A u}).Infinite := by
  have hh : ∀ᶠ u in 𝓝 (0:ℂ), TransferSpectralParameterRegular η A u := by
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (2*u+η)) (by fun_prop) h0.1).and ?_
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => cosh u) (by fun_prop) h0.2.1).and ?_
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => cosh (u+η)) (by fun_prop) h0.2.2.1).and ?_
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a,b,c,d⟩ := h0.2.2.2 i
    exact (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (A i-u)) (by fun_prop) a).and
      ((ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (A i+η+u)) (by fun_prop) b).and
      ((ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (u+(A i+η))) (by fun_prop) c).and
      (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (u-A i)) (by fun_prop) d)))
  exact infinite_crossing hη hh

theorem candidate_identity (h : Regular η θ x v)
    (h0 : TransferSpectralParameterRegular η (halfShift η v) 0)
    {p : ℂ[X]} (hp : ∀ u, TransferSpectralParameterRegular η (halfShift η v) u →
      p.eval (crossingVariable η u) =
        siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u)
    (u : ℂ) (hz : sinh (2*u+η) ≠ 0) : p.eval (crossingVariable η u) * betheDenominator n x η u =
      betheNumerator n x η u := by
  let Q' := Candidate.rapidityPolynomial η (halfShift η v)
  let a := (2*sinh η^2)^(2*n)
  have ha : a ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero (pow_ne_zero _ h.eta))
  have pol : C a * (p * Q') = Candidate.numerator η θ (halfShift η v) := by
    apply eq_of_infinite_eval_eq
    apply (paired_infinite h.eta h0).mono
    rintro z ⟨t,ht,rfl⟩
    change (C a * (p * Q')).eval _ = _
    unfold Q'
    rw [eval_mul,eval_C,eval_mul,hp t ht,crossingVariable,Candidate.numerator_transfer _ _ _ _ ht]
    exact mul_div_cancel₀ _ ha
  have hr : Q'.eval (crossingVariable η u) = 2^n*betheDenominator n x η u := by
    unfold Q' crossingVariable
    rw [show 2*u+η=2*(u+η/2) by ring,h.paired_root_value,betheDenominator]
  have h₁ := congrArg (eval (crossingVariable η u)) pol
  rw [eval_mul,eval_C,eval_mul,hr,crossingVariable,h.paired_numerator _ hz] at h₁
  apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero n (two_ne_zero : (2:ℂ)≠0)))
  unfold a crossingVariable
  unfold a at h₁
  rw [← h₁]
  ring

theorem generic_separation (n : ℕ) (hh : sinh η ≠ 0) :
    imposed (fun x : Index n → ℂ => ∀ θ : Fin (2*n) → ℂ,
      mapCoeff n (cosh η) x = fcSiteCoordinates n θ → ∃ v, Regular η θ x v ∧
      SeparatedRapidities (shiftedForbiddenPowers (exp η) 8)
        (fun i => exp (2 * halfShift η v i))) := by
  obtain ⟨p,hp,ht⟩ := (impose_requirements hh).and
    (impose_separation n η (shiftedForbiddenPowers (exp η) 8))
  have hfin := rootCoord_finite n
  obtain ⟨b,hb,k⟩ := WeightedMap.avoid (rootCoord n) hp
  refine ⟨b,hb,fun x hx θ hs => ?_⟩
  obtain ⟨w,hw⟩ := WeightedMap.surjective (rootCoord n) x
  obtain ⟨r,s⟩ := ht w (k x w hx hw)
  obtain ⟨v,hv,hz⟩ := r.regular hh hw hs
  exact ⟨v,hv,s v hz hv.middle⟩

def Witness (η : ℂ) (θ : FcSite n) (x : Index n → ℂ) (ψ : Word n → ℂ) : Prop :=
  ∀ u, ∃ τ : ℂ, inhomogeneousSectorTransfer (2*n) n η θ u *ᵥ ψ = τ • ψ ∧
    (sinh (2*u+η) ≠ 0 → τ * betheDenominator n x η u = betheNumerator n x η u)

theorem generic (n : ℕ) (he : sinh η ≠ 0) (hc : cosh η ≠ 0)
    {r : ℝ} (hs : SwapRadius (2*n) n η r) :
    ∃ b : MvPolynomial (Index n) ℂ, b ≠ 0 ∧ ∀ (x : Index n → ℂ), MvPolynomial.eval x b ≠ 0 →
      ∀ (θ : FcSite n), SmallSites r θ → mapCoeff n (cosh η) x = fcSiteCoordinates n θ →
        ∃ ψ : Word n → ℂ, ‖ψ‖ = 1 ∧ Witness η θ x ψ := by
  classical
  obtain ⟨b,hb,hgen⟩ := generic_separation n he
  refine ⟨b,hb,?_⟩
  intro x hbx θ ht hx
  obtain ⟨v,h,sep⟩ := hgen x hbx θ hx
  let A := halfShift η v
  have h0 := (paired_geometry_of_separated η A he hc sep).2.2.2
  obtain ⟨p,_,hp⟩ := h.paired_candidate
  obtain ⟨T,hT,ht'⟩ := TransferPolynomial.sectorTransfer_polynomial (2*n) n he θ
  have heq (u : ℂ) : T.map (evalRingHom (crossingVariable η u)) =
      inhomogeneousSectorTransfer (2*n) n η θ u := Matrix.ext (ht' u)
  have com : ∀ y ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      Commute (T.map (evalRingHom y)) (T.map (evalRingHom z)) := by
    rintro _ ⟨u,_,rfl⟩ _ ⟨w,_,rfl⟩
    rw [heq,heq]
    exact inhomogeneousSectorTransfer_commute _ _ _ he _ _ _
  have spec : ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      p.eval z ∈ spectrum ℂ (T.map (evalRingHom z)) := by
    rintro _ ⟨u,hu,rfl⟩
    rw [heq,crossingVariable,hp u hu]
    exact paired_spectrum h hc sep hs ht u hu
  obtain ⟨ψ,hψ,hψ'⟩ := common_vector_of_polynomial_spectrum (2*n) T p hT
    (paired_infinite he h0) com spec
  refine ⟨‖ψ‖⁻¹ • ψ,?_,fun u => ⟨p.eval (crossingVariable η u),?_,candidate_identity h h0 hp u⟩⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]
  rw [←heq,mulVec_smul,hψ',smul_comm]

end XXZ.Step60.Free.Physical.Paired
end
end
section
-- PhaseThreeFreePairedLimit

/-! Step 60, free point §2. Pass from a principal open subset of
Q,T coordinates to all solutions near homogeneous sites. Neither
the chosen lifts of the site polynomial nor the normalized joint
eigenvectors need to be unique. -/
noncomputable section
open Complex Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical.Paired
open Step33 Step37 Bethe Step37.FcWronskian Fusion

variable {n : ℕ} {η : ℂ} {θ : FcSite n} {x : Index n → ℂ} {ψ : Word n → ℂ}

theorem site_eval (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) (u : ℂ) :
    (site n (cosh η) x).eval (s u) = sitePower θ u := by
  simp only [(fcSiteCoordinates_iff n θ _ _).mp hw,eval_prod,eval_sub,eval_X,eval_C,
    sitePower,s]

theorem scalar (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) (u τ : ℂ)
    (hs : sinh η ≠ 0) (hu : sinh (2*u+η) ≠ 0) :
    τ * betheDenominator n x η u = betheNumerator n x η u ↔
    τ * normDen n η u * (Q n x).eval (s (u+η/2)) =
      numeratorA θ η u * (Q n x).eval (s (u-η/2)) +
      numeratorD θ η u * (Q n x).eval (s (u+3*η/2)) := by
  have hd : normDen n η u ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hs)
  rw [betheDenominator,betheNumerator,betheD_eq,betheA,site_eval hw,site_eval hw]
  change τ * _ = numeratorA θ η u / normDen n η u * _ +
    numeratorD θ η u / normDen n η u * _ ↔ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff hd,mul_right_comm τ]

private theorem eval_input {σ : Type} {x' : ℕ → σ → ℂ} {x₀ : σ → ℂ}
    (hx : Tendsto x' atTop (𝓝 x₀)) (z : ℂ) (m : ℕ) (i : Fin m → σ) :
    Tendsto (fun k => (input m 1 (x' k ∘ i)).eval z) atTop
      (𝓝 ((input m 1 (x₀ ∘ i)).eval z)) := by
  induction m with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    simp only [input,eval_add,eval_mul,eval_X,eval_C]
    exact (tendsto_const_nhds.mul (ih (i ∘ Fin.succ))).add (tendsto_pi_nhds.mp hx (i 0))

theorem limit {x' : ℕ → Index n → ℂ} {δ : ℕ → FcSite n} {v : ℕ → Word n → ℂ}
    (hs : sinh η ≠ 0) (hx : Tendsto x' atTop (𝓝 x))
    (hδ : Tendsto δ atTop (𝓝 θ)) (hv : Tendsto v atTop (𝓝 ψ)) (hn : ψ ≠ 0)
    (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ)
    (hw' : ∀ k, mapCoeff n (cosh η) (x' k) = fcSiteCoordinates n (δ k))
    (h : ∀ k, Witness η (δ k) (x' k) (v k)) : Witness η θ x ψ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change ψ i ≠ 0 at hi
  intro u
  choose τ hτ he using fun k => h k u
  let m := inhomogeneousSectorTransfer (2*n) n η θ u *ᵥ ψ
  have hm := Compression.tendsto_vec
    (inhomogeneousSectorTransfer_tendsto_sites (2*n) n η (tendsto_pi_nhds.mp hδ)
      (tendsto_const_nhds (x := u))) hv
  have hi' := tendsto_pi_nhds.mp hv i
  have ht : Tendsto τ atTop (𝓝 (m i / ψ i)) := by
    apply ((tendsto_pi_nhds.mp hm i).div hi' hi).congr'
    filter_upwards [hi'.eventually_ne hi] with k hk
    simp only [Pi.div_apply,hτ,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hk]
  refine ⟨_,tendsto_nhds_unique hm ((ht.smul hv).congr'
    (Eventually.of_forall fun k => (hτ k).symm)),?_⟩
  intro hu
  have hsite (t : ℂ) : Tendsto (fun k => sitePower (δ k) t) atTop (𝓝 (sitePower θ t)) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    exact tendsto_const_nhds.sub
      (((continuous_sinh.tendsto _).comp (tendsto_pi_nhds.mp hδ j)).pow 2)
  have hA : Tendsto (fun k => numeratorA (δ k) η u) atTop (𝓝 (numeratorA θ η u)) :=
    tendsto_const_nhds.mul (hsite _)
  have hD : Tendsto (fun k => numeratorD (δ k) η u) atTop (𝓝 (numeratorD θ η u)) :=
    tendsto_const_nhds.mul (hsite _)
  apply (scalar hw u _ hs hu).mpr
  have hQ (t : ℂ) := eval_input hx (s t) n Sum.inl
  apply tendsto_nhds_unique ((ht.mul tendsto_const_nhds).mul (hQ (u+η/2)))
  apply ((hA.mul (hQ (u-η/2))).add (hD.mul (hQ (u+3*η/2)))).congr'
  exact Eventually.of_forall fun k => ((scalar (hw' k) u _ hs hu).mp (he k hu)).symm

end XXZ.Step60.Free.Physical.Paired
end
end
section
-- PhaseThreeFreePairedTransfer

/-! Follow FcSitesSpectrum.near_site_spectrum and
BetheCommonPolynomial.common_vector_of_polynomial_spectrum.
A convergent subsequence of shifts gives some ordering of
the prescribed polynomial. Each common eigenvalue function
is polynomial in the crossing variable by evaluation at a
nonzero component. Hence the same joint eigenvalue function
is present in the prescribed ordering. -/
noncomputable section
open Complex Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical.Paired
open Step33 Step37 Bethe Step37.FcWronskian

variable {n : ℕ} {η : ℂ} {θ δ : FcSite n} {x : Index n → ℂ} {ψ : Word n → ℂ}

private theorem lattice_eval (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) (u : ℂ) :
    (latticeSitePolynomial θ).eval (cosh (2*u)) =
      2^(2*n)*(site n (cosh η) x).eval (s u) := by
  simp only [latticeSitePolynomial,(fcSiteCoordinates_iff n θ _ _).mp hw,
    eval_prod,eval_sub,eval_C,eval_X,FcPairing.cosh_of_s,s]
  rw [show (2:ℂ)^(2*n) = ∏ _i : Fin (2*n), (2:ℂ) by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intros
  ring

theorem same_sites (he : sinh η ≠ 0)
    (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ)
    (hw' : mapCoeff n (cosh η) x = fcSiteCoordinates n δ) :
    latticeSitePolynomial δ = latticeSitePolynomial θ := by
  apply eq_of_infinite_eval_eq
  apply (infinite_crossing he (S := Set.univ) univ_mem).mono
  rintro _ ⟨u,_,rfl⟩
  change (latticeSitePolynomial δ).eval (crossingVariable η u) =
    (latticeSitePolynomial θ).eval (crossingVariable η u)
  rw [crossingVariable,show 2*u+η = 2*(u+η/2) by ring,lattice_eval hw',lattice_eval hw]

private theorem eigen_polynomial (he : sinh η ≠ 0) (hn : ψ ≠ 0)
    (h : Witness η δ x ψ) :
    ∃ p : ℂ[X], ∀ u, inhomogeneousSectorTransfer (2*n) n η δ u *ᵥ ψ =
      p.eval (crossingVariable η u) • ψ ∧ (sinh (2*u+η) ≠ 0 →
        p.eval (crossingVariable η u) * betheDenominator n x η u = betheNumerator n x η u) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change ψ i ≠ 0 at hi
  obtain ⟨T,_,ht⟩ := TransferPolynomial.sectorTransfer_polynomial (2*n) n he δ
  refine ⟨(∑ j, T i j * C (ψ j)) * C ((ψ i)⁻¹),fun u => ?_⟩
  obtain ⟨t,hm,hb⟩ := h u
  have hv : ∑ j, (T i j).eval (crossingVariable η u) * ψ j = t * ψ i := by
    simp_rw [crossingVariable,ht]
    exact congrFun hm i
  simp only [eval_mul,eval_finsetSum,eval_C,hv,mul_inv_cancel_right₀ hi]
  exact ⟨hm,hb⟩

theorem change_sites {r : ℝ} (he : sinh η ≠ 0)
    (hs : SwapRadius (2*n) n η r) (ht : SmallSites r θ)
    (hw : mapCoeff n (cosh η) x = fcSiteCoordinates n θ)
    (hw' : mapCoeff n (cosh η) x = fcSiteCoordinates n δ)
    (hn : ψ ≠ 0) (h : Witness η δ x ψ) :
    ∃ v : Word n → ℂ, v ≠ 0 ∧ Witness η θ x v := by
  obtain ⟨p,hp⟩ := eigen_polynomial he hn h
  obtain ⟨T,hT,ht'⟩ := TransferPolynomial.sectorTransfer_polynomial (2*n) n he θ
  have heq (u : ℂ) : T.map (evalRingHom (crossingVariable η u)) =
      inhomogeneousSectorTransfer (2*n) n η θ u := Matrix.ext (ht' u)
  have com : ∀ y ∈ crossingVariable η '' Set.univ, ∀ z ∈ crossingVariable η '' Set.univ,
      Commute (T.map (evalRingHom y)) (T.map (evalRingHom z)) := by
    rintro _ ⟨u,_,rfl⟩ _ ⟨w,_,rfl⟩
    rw [heq,heq]
    exact inhomogeneousSectorTransfer_commute _ _ _ he _ _ _
  have spec : ∀ z ∈ crossingVariable η '' Set.univ,
      p.eval z ∈ spectrum ℂ (T.map (evalRingHom z)) := by
    rintro _ ⟨u,_,rfl⟩
    rw [heq,←near_site_spectrum he hs u ht (same_sites he hw hw')]
    exact (WallExchange.spectrum_mulVec_iff _ _).mpr ⟨ψ,hn,(hp u).1⟩
  obtain ⟨v,hv,hv'⟩ := common_vector_of_polynomial_spectrum (2*n) T p hT
    (infinite_crossing he univ_mem) com spec
  refine ⟨v,hv,fun u => ⟨p.eval (crossingVariable η u),?_,(hp u).2⟩⟩
  rw [←heq,hv']

end XXZ.Step60.Free.Physical.Paired
end
end
section
-- PhaseThreeFreePairedAll

/-! Step 60, free point §2. No discriminant restriction on the
solution of (F). Approximate in the coefficients of Q,T and
extract a convergent subsequence of bounded shifts and unit
vectors. The near-site assumptions are uniform for η in a
neighbourhood of the chosen free point. Only the final passage
to the physical vector requires cosh η ≠ 0. -/
noncomputable section
open Complex Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical.Paired
open Step33 Step37 Bethe Step37.FcWronskian

variable {n : ℕ} {η : ℂ} {θ : FcSite n} {x : Index n → ℂ} {r : ℝ}

def BoundedLifts (r : ℝ) (θ : FcSite n) : Prop :=
  ∀ᶠ y in 𝓝 (fcSiteCoordinates n θ),
    ‖fcSiteShifts n y‖ < r ∧ SmallSites r (fcSiteShifts n y)

theorem at_solution (hs : sinh η ≠ 0) (hc : cosh η ≠ 0)
    (hr : SwapRadius (2*n) n η r) (ht : SmallSites r θ) (hb : BoundedLifts r θ)
    (hx : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) :
    ∃ v : Word n → ℂ, v ≠ 0 ∧ Witness η θ x v := by
  obtain ⟨b,hn,hg⟩ := generic n hs hc hr
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (fc_dense_nonzero hn x)
  have hy : Tendsto (mapCoeff n (cosh η) ∘ w) atTop (𝓝 (fcSiteCoordinates n θ)) := by
    rw [←hx]
    exact ((differentiable_mapCoeff n _).continuous.tendsto _).comp hw'
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hy.eventually hb)
  let t (k : ℕ) := w (k+a)
  let d (k : ℕ) := fcSiteShifts n (mapCoeff n (cosh η) (t k))
  have h (k) : ‖d k‖ < r ∧ SmallSites r (d k) := ha (k+a) (Nat.le_add_left _ _)
  have ht' (k) : mapCoeff n (cosh η) (t k) = fcSiteCoordinates n (d k) :=
    (fcSiteCoordinates_shifts _ _).symm
  choose v hv he using fun k => hg (t k) (hw _) (d k) (h k).2 (ht' k)
  have hi (k) : (d k,v k) ∈ Metric.closedBall (0 : FcSite n) r ×ˢ
      Metric.sphere (0 : Word n → ℂ) 1 := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact (h k).1.le
    · rw [Metric.mem_sphere,dist_zero_right]
      exact hv k
  obtain ⟨⟨δ,ψ⟩,hp,φ,hφ,hp'⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).tendsto_subseq hi
  have hψ : ψ ≠ 0 := by
    have hz : ψ ∈ Metric.sphere (0 : Word n → ℂ) 1 := hp.2
    exact fun h => by simp [h] at hz
  have hδ : Tendsto (d ∘ φ) atTop (𝓝 δ) := (continuous_fst.tendsto (δ,ψ)).comp hp'
  have hv' : Tendsto (v ∘ φ) atTop (𝓝 ψ) := (continuous_snd.tendsto (δ,ψ)).comp hp'
  have hw'' : Tendsto (t ∘ φ) atTop (𝓝 x) :=
    (hw'.comp (tendsto_add_atTop_nat a)).comp hφ.tendsto_atTop
  have hm : mapCoeff n (cosh η) x = fcSiteCoordinates n δ := by
    have hl := ((differentiable_mapCoeff n (cosh η)).continuous.tendsto _).comp hw''
    have hk := (fcSiteCoordinates_analyticAt n δ).continuousAt.tendsto.comp hδ
    exact tendsto_nhds_unique hl (hk.congr' (Eventually.of_forall fun k => (ht' (φ k)).symm))
  exact change_sites hs hr ht hx hm hψ
    (limit hs hw'' hδ hv' hψ hm (fun k => ht' (φ k)) (fun k => he (φ k)))

-- The two-variable version of FcPermuteAnalytic.matrix_analyticAt_of_entries.
private theorem matrix_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ × ℂ → Matrix ι ι ℂ} {z : ℂ × ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  have hf : F = ∑ i, ∑ j, fun t => F t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

-- Joint continuity in η and in the transposition parameter.
-- Adapt FcPermuteCycle.checkedR_analyticAt and FcSitesPermute.exists_swapRadius.
private theorem swap_analytic {L : ℕ} (M : ℕ) (i j : Fin L) (he : sinh η ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => checkedR M i j z.1 z.2) (η,0) := by
  have ha : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh (z.2+z.1)/sinh z.1) (η,0) :=
    (analyticAt_sinh.comp (analyticAt_snd.add analyticAt_fst)).div
      (analyticAt_sinh.comp analyticAt_fst) he
  have hb : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh z.2/sinh z.1) (η,0) :=
    (analyticAt_sinh.comp analyticAt_snd).div (analyticAt_sinh.comp analyticAt_fst) he
  have hn : sinh (0+η) / sinh η ≠ 0 := by simp [he]
  apply matrix_pair
  intro s t
  simp only [checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv hn).mul
  by_cases h : sectorBits s i = sectorBits s j
  · simp only [ite_eq_left h]
    exact ha.mul analyticAt_const
  · simp only [ite_eq_right h]
    exact (hb.mul analyticAt_const).add analyticAt_const

theorem uniform_radius (L M : ℕ) (he : sinh η ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ w in 𝓝 η, SwapRadius L M w r := by
  have h : ∀ᶠ z : ℂ × ℂ in 𝓝 (η,0), ∀ i j : Fin L, IsUnit (checkedR M i j z.1 z.2) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := (swap_analytic M i j he).continuousAt
    have hn : (checkedR M i j η 0).det ≠ 0 := by rw [checkedR_zero _ _ _ he,det_one];exact one_ne_zero
    have hc : Continuous (Matrix.det : Matrix (Sector L M) (Sector L M) ℂ → ℂ) :=
      continuous_id.matrix_det
    filter_upwards [(hc.continuousAt.comp ht).eventually_ne hn] with z hz
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds η hr] with w hw
  intro i j z hz
  refine @hb (w,z) ?_ i j
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
  exact ⟨hw,by linarith⟩

def Near (η : ℂ) (θ : FcSite n) : Prop :=
  ∃ r : ℝ, (∀ᶠ w in 𝓝 η, SwapRadius (2*n) n w r) ∧ SmallSites r θ ∧ BoundedLifts r θ

theorem near_zero (n : ℕ) (he : sinh η ≠ 0) : ∀ᶠ θ : FcSite n in 𝓝 0, Near η θ := by
  obtain ⟨r,hr,hs⟩ := uniform_radius (2*n) n he
  have hsmall : ∀ᶠ θ : FcSite n in 𝓝 0, SmallSites r θ := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const (by simpa using hr)
  have h : ∀ᶠ y in 𝓝 0, ‖fcSiteShifts n y‖ < r ∧ SmallSites r (fcSiteShifts n y) :=
    ((fcSiteShifts_tendsto n).norm.eventually_lt tendsto_const_nhds (by simpa using hr)).and
      ((fcSiteShifts_tendsto n).eventually hsmall)
  have hc := (fcSiteCoordinates_analyticAt n 0).continuousAt.tendsto
  rw [fcSiteCoordinates_zero] at hc
  filter_upwards [hsmall,hc.eventually (eventually_eventually_nhds.mpr h)] with θ hθ hδ
  exact ⟨r,hs,hθ,hδ⟩

end XXZ.Step60.Free.Physical.Paired
end
end
section
-- PhaseThreeFreePairedLift

/-! Step 60, free point §2. A lift of a limiting pair (P,R)
in the coordinates of (F) supplies the required physical
state. Only the Q coefficients need be differentiable at zero.
No condition is imposed on the T coefficients at zero, where
the paper allows a pole. The restriction cosh η ≠ 0 needed
for the paired-site theorem follows on the punctured
neighbourhood from 2 cosh η = X. -/
noncomputable section
open Complex Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical
open Step33 Step37 Bethe Step37.FcWronskian

variable {n : ℕ} {J : Finset (Fin n)} {θ : FcSite n} {D P : ℂ[X]}
  {paths : Fin n → Path} {probe : Path}

structure Lift (n : ℕ) (θ : FcSite n) (D P : ℂ[X]) where
  w : ℂ → Index n → ℂ
  equation : ∀ᶠ z in 𝓝[≠] (0 : ℂ), mapCoeff n (z/2) (w z) = fcSiteCoordinates n θ
  coeff : ∀ k, DifferentiableAt ℂ (fun z => w z (.inl k)) 0
  initial : transform n (Q n (w 0)) = D * P.comp (X^2)

namespace Lift

private theorem diff_input {σ : Type} (w : ℂ → σ → ℂ)
    (m : ℕ) (i : Fin m → σ) (f : ℂ[X])
    (hd : ∀ k, DifferentiableAt ℂ (fun z => w z (i k)) 0) (k : ℕ) :
    DifferentiableAt ℂ (fun z => ((input m 1 (w z ∘ i)).comp f).coeff k) 0 := by
  induction m generalizing k with
  | zero =>
    simp only [input,C_comp]
    exact differentiableAt_const ((C (1:ℂ)).coeff k)
  | succ m ih =>
    simp only [input,add_comp,mul_comp,C_comp,X_comp,coeff_add,coeff_mul,coeff_C]
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun j _ =>
      differentiableAt_const _ |>.mul (ih (i ∘ Fin.succ) (fun a => hd a.succ) j.2)) ?_
    by_cases h : k = 0
    · simpa [h] using hd 0
    simp [h]

variable (H : Lift n θ D P)

def q (z : ℂ) := transform n (Q n (H.w z))

theorem coeff_diff (k : ℕ) : DifferentiableAt ℂ (fun z => (H.q z).coeff k) 0 := by
  simp only [q,transform,coeff_C_mul]
  exact (diff_input H.w n Sum.inl _ H.coeff k).const_mul _

theorem qdegree (z : ℂ) : (H.q z).natDegree < n+1 := by
  have h : ((X-1)*C (2⁻¹) : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_mul_C_le _ _).trans (by simpa using natDegree_X_sub_C_le (1:ℂ))
  refine Nat.lt_succ_of_le ?_
  rw [q,transform,mul_comm]
  refine (natDegree_mul_C_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [(Q_leading n _).2]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le

theorem acts {p : Path} {η z : ℂ} {v : Word n → ℂ} (he : sinh η ≠ 0)
    (hw : mapCoeff n (cosh η) (H.w z) = fcSiteCoordinates n θ)
    (hv : Paired.Witness η θ (H.w z) v) (hη : p.η z = η)
    (hu : sinh (2*p.u z+p.η z) ≠ 0) : p.Acts θ H.q z v := by
  subst η
  obtain ⟨τ,ht,hb⟩ := hv (p.u z)
  exact ⟨τ,ht,p.of_original θ H.q rfl ((Paired.scalar hw (p.u z) τ he hu).mp (hb hu))⟩

private theorem den_near (p : Path) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), sinh (2*p.u z+p.η z) ≠ 0 :=
  ((Complex.analyticAt_sinh.comp (((analyticAt_const (v := (2:ℂ))).mul p.hu).add
    p.hη)).continuousAt.tendsto.eventually_ne p.nd).filter_mono nhdsWithin_le_nhds

def state (H : Lift n θ D P) (hnear : Paired.Near (probe.η 0) θ)
    (hη : ∀ j ∈ J, (paths j).η = probe.η)
    (hp : P.eval (probe.V 0 ^ 2) ≠ 0)
    (hn : ∀ j ∈ J, P.eval ((paths j).V 0 ^ 2) ≠ 0) :
    State J θ paths probe D P where
  q := H.q
  degree := Eventually.of_forall H.qdegree
  coeff := H.coeff_diff
  initial := H.initial
  probe_ne := hp
  nonzero := hn
  physical := by
    obtain ⟨r,hr,ht,hb⟩ := hnear
    have hs := (Complex.analyticAt_sinh.comp probe.hη).continuousAt.tendsto.eventually_ne probe.nz
    filter_upwards [H.equation,self_mem_nhdsWithin,
      probe.coord.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
      (probe.hη.continuousAt.tendsto.eventually hr).filter_mono nhdsWithin_le_nhds,
      den_near probe,J.eventually_all.mpr (fun j _ => den_near (paths j))]
      with z hz hz' hc hs' hr' hu hu'
    have hn' : cosh (probe.η z) ≠ 0 :=
      fun h => (show z ≠ 0 from hz') (hc.symm.trans (by rw [h,mul_zero]))
    have hw : mapCoeff n (cosh (probe.η z)) (H.w z) = fcSiteCoordinates n θ := by
      rwa [show cosh (probe.η z) = z/2 by linear_combination hc/2]
    obtain ⟨v,hv,hW⟩ := Paired.at_solution hs' hn' hr' ht hb hw
    exact ⟨v,hv,H.acts hs' hw hW rfl hu,
      fun j hj => H.acts hs' hw hW (congrFun (hη j hj) z) (hu' j hj)⟩

end Lift
end XXZ.Step60.Free.Physical
end
end
section
-- PhaseThreeFreePairedFinish

/-! Step 60, free point §§2–5. The remaining site hypotheses concern
solutions of (F), the choice of low coordinates and smoothness, and
the free group at X=0. The physical vector at nonzero X, its
limiting compression and the test products are consequences. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

namespace FreeFrame.PhysicalSites
variable {F : FreeFrame p} {i : Word n} (S : F.PhysicalSites i)

def Lifted (u : F.Params i) : Prop :=
  low (F.doublesCount i) (S.f u) = u ∧
  Physical.Group (F.freeSet i) (S.θ u) (S.path u) (S.probe u) (S.D u) (S.L u) (S.R u) ∧
  Physical.Paired.Near ((S.probe u).η 0) (S.θ u) ∧
  (∀ j ∈ F.freeSet i, (S.path u j).η = (S.probe u).η) ∧
  ∀ P R, ODE.Pair (S.f u) P R →
    P.eval ((S.probe u).V 0 ^ 2) ≠ 0 ∧
    (∀ j ∈ F.freeSet i, P.eval ((S.path u j).V 0 ^ 2) ≠ 0) ∧
    Nonempty (Physical.Lift n (S.θ u) (S.D u) P)

theorem good_of_lifted {u : F.Params i} (h : S.Lifted u) : S.Good u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨h₁,h₂,?_⟩
  intro P R hp
  obtain ⟨hn,hn',⟨H⟩⟩ := h₅ P R hp
  exact ⟨H.state h₃ h₄ hn hn'⟩

end FreeFrame.PhysicalSites

def LiftedAt (n : ℕ) : Prop :=
  ∃ (p : Pairing n) (F : FreeFrame p), ∀ i, ∃ S : F.PhysicalSites i,
    closure {u | S.Lifted u} ∈ 𝓝 (F.base i)

theorem LiftedAt.physical (h : LiftedAt n) : PhysicalAt n := by
  obtain ⟨p,F,h⟩ := h
  refine ⟨p,F,fun i => ?_⟩
  obtain ⟨S,hS⟩ := h i
  exact ⟨S,Filter.mem_of_superset hS (closure_mono fun _ => S.good_of_lifted)⟩

theorem lifted_testProducts (h : ∀ᶠ n in atTop, LiftedAt n) : TestProducts :=
  physical_testProducts (h.mono fun _ hn => hn.physical)

open Arithmetic Step22 in
theorem lifted_log (h : ∀ᶠ n in atTop, LiftedAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  physical_log (h.mono fun _ hn => hn.physical)

open Arithmetic Step22 in
theorem lifted_limits (h : ∀ᶠ n in atTop, LiftedAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  physical_limits (h.mono fun _ hn => hn.physical) hl

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreePairedAvoid

/-! Step 60, free point §2. For general low coefficients of f,
each P has simple roots and avoids a fixed evaluation point.
Project the exceptional set twice using FcGeneric.avoid, first
from ordered roots to P,R coordinates, then onto the coordinates
of f. A zero of P at a simple nonzero zero of f would be double,
by (6). No such condition is placed on the homogeneous fibre. -/
noncomputable section
open Polynomial Matrix Finset Lagrange Filter
open scoped Topology
namespace XXZ.Step60.Free.ODE
open Step37 Step37.FcPairing Step37.FcWronskian Step61.Auxiliary

variable {b : ℕ} {P R f : ℂ[X]}

def Admissible (c : ℂ) (P : ℂ[X]) :=
  P.eval c ≠ 0 ∧ ∀ z : ℂ, P.eval z = 0 → (derivative P).eval z ≠ 0

theorem generic_P (b : ℕ) (c : ℂ) :
    imposed (fun a : Index b → ℂ => Admissible c (Q b a)) := by
  have hh : imposed (fun w : Index b → ℂ => ∀ i : Fin b, c ≠ w (.inl i)) := by
    refine imposed_all fun i => ?_
    let q : MvPolynomial (Index b) ℂ := MvPolynomial.C c - MvPolynomial.X (.inl i)
    have he : MvPolynomial.eval (fun _ => c+1) q ≠ 0 := by simp [q]
    exact (imposed_of q _ he).imp (fun w hw h => hw (by simp [q,h]))
  obtain ⟨p,hp,hb⟩ := (impose_injective b).and hh
  have hfin := rootCoord_finite b
  obtain ⟨a,ha,hg⟩ := WeightedMap.avoid (rootCoord b) hp
  refine ⟨a,ha,fun x hx => ?_⟩
  obtain ⟨w,hw⟩ := WeightedMap.surjective (rootCoord b) x
  obtain ⟨hi,hne⟩ := hb w (hg x w hx hw)
  let v := fun i : Fin b => w (.inl i)
  have hq : Q b x = nodal univ v := by
    rw [←show (fun i => MvPolynomial.eval w (rootCoord b i)) = x from funext hw,rootCoord_Q]
    rfl
  rw [hq]
  refine ⟨eval_nodal_not_at_node (fun i _ => hne i),?_⟩
  intro z hz
  by_cases h : ∃ i, z = v i
  · obtain ⟨i,rfl⟩ := h
    exact simple hi (mem_univ i)
  exact (eval_nodal_not_at_node (s := univ) (v := v) (x := z)
    (fun i _ he => h ⟨i,he⟩) hz).elim

theorem Q_coord (h : Pair f P R) (hf : f.degree = ↑(2*b)) :
    Q b (coord b P R) = P := by
  ext k
  unfold Q
  rcases lt_trichotomy k b with hk | hk | hk
  · let i : Fin b := ⟨k,hk⟩
    rw [input_low _ _ _ i]
    rfl
  · subst k
    rw [input_top,← h.natDegree hf,coeff_natDegree,h.monic.leadingCoeff]
  rw [input_high _ _ _ k hk,coeff_eq_zero_of_natDegree_lt (by rwa [h.natDegree hf])]

theorem generic_nodes (b : ℕ) (c : ℂ) :
    imposed (fun u : Idx b b → ℂ => ∀ f P R : ℂ[X], f.degree = ↑(2*b) →
      low b f = u → Pair f P R → Admissible c P) := by
  obtain ⟨p,hp,hg⟩ := generic_P b c
  have hfin := (center_free (p := b) le_rfl).1
  obtain ⟨a,ha,h⟩ := WeightedMap.avoid (@center b b) hp
  refine ⟨a,ha,?_⟩
  intro u hu f P R hf he hpr
  subst u
  rw [←Q_coord hpr hf]
  exact hg _ (h _ (coord b P R) hu (hpr.eval_coord hf))

theorem Pair.node_ne {c : ℂ} (h : Pair f P R) (ha : Admissible c P)
    {z : ℂ} (hz : z ≠ 0) (hf : f.eval z = 0) (hs : (derivative f).eval z ≠ 0) :
    P.eval z ≠ 0 := by
  intro he
  have e := congrArg (eval z) h.solves.ode
  simp only [op,eval_add,eval_mul,eval_X,eval_sub,hf,eval_zero,he] at e
  apply ha.2 z he
  apply mul_left_cancel₀ (mul_ne_zero hz hs)
  linear_combination -e

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreePairedFinal

/-! Step 60, free point §§2–5. It suffices to lift (4) to (F)
on a dense set of nearby low coefficients of f and to control
the action of the transfers at X=0 in the moving frame. All
nonvanishing conditions on P and the cancellation in (5) are
deduced. The auxiliary spectral point for selecting a group
is kept fixed at X=0 as the sites vary. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

namespace FreeFrame.PhysicalSites
variable {F : FreeFrame p} {i : Word n} (S : F.PhysicalSites i)

structure Centre (c : ℂ) : Prop where
  probe : (S.D (F.base i)).eval c ≠ 0
  sites : ContinuousAt S.θ (F.base i)

structure Deformation (c : ℂ) (u : F.Params i) : Prop where
  coordinates : low (F.doublesCount i) (S.f u) = u
  auxiliary : (S.probe u).V 0 = c
  anisotropy : (S.probe u).η 0 = (S.probe (F.base i)).η 0
  common : ∀ j ∈ F.freeSet i, (S.path u j).η = (S.probe u).η
  kernel : ∀ v, (S.probe u).defect (S.θ u) (S.D u) *ᵥ v = 0 → S.R u *ᵥ (S.L u *ᵥ v) = v
  scalar : ∀ j ∈ F.freeSet i, S.L u * (S.path u j).transfer (S.θ u) 0 = 0
  lift : ∀ P R, ODE.Pair (S.f u) P R → Nonempty (Physical.Lift n (S.θ u) (S.D u) P)

theorem degree (u : F.Params i) : (S.f u).degree = ↑(2*F.doublesCount i) := by
  simp only [f,degree_nodal,freeSet,card_freePairs,doublesCount]

theorem nearby {c : ℂ} (h : S.Centre c) :
    ∀ᶠ u in 𝓝 (F.base i), S.variation.Regular u ∧ (S.D u).eval c ≠ 0 ∧
      Physical.Paired.Near ((S.probe (F.base i)).η 0) (S.θ u) := by
  have hd : DifferentiableAt ℂ (fun a => (S.D a).eval c) (F.base i) :=
    eval_diff (F.singleSet i) (x := S.y) (u := fun _ => c)
      S.variation.smooth.self_of_nhds.1 (differentiableAt_const _)
  have ht := h.sites.tendsto
  rw [S.centre] at ht
  exact S.variation.regular_near.and ((hd.continuousAt.tendsto.eventually_ne h.probe).and
    (ht.eventually (Physical.Paired.near_zero n (S.probe (F.base i)).nz)))

theorem lifted {c : ℂ} {u : F.Params i} (h : S.Deformation c u)
    (hr : S.variation.Regular u) (hd : (S.D u).eval c ≠ 0)
    (hs : Physical.Paired.Near ((S.probe (F.base i)).η 0) (S.θ u))
    (ha : ∀ P R, ODE.Pair (S.f u) P R → Admissible (c^2) P) : S.Lifted u := by
  rw [←h.anisotropy] at hs
  refine ⟨h.coordinates,⟨by rwa [h.auxiliary],h.kernel,?_,?_,h.scalar⟩,hs,h.common,?_⟩
  · exact fun j hj => (hr.units j hj).2.2.1
  · exact fun j hj => (hr.units j hj).2.2.2
  intro P R hpr
  refine ⟨by rw [h.auxiliary];exact (ha P R hpr).1,?_,h.lift P R hpr⟩
  intro j hj
  exact hpr.node_ne (ha P R hpr) (hr.nonzero j) (eval_nodal_at_node hj)
    (ODE.simple hr.distinct hj)

theorem dense_lifted {c : ℂ} (h : S.Centre c)
    (hd : closure {u | S.Deformation c u} ∈ 𝓝 (F.base i)) :
    closure {u | S.Lifted u} ∈ 𝓝 (F.base i) := by
  obtain ⟨q,hq,hg⟩ := generic_nodes (F.doublesCount i) (c^2)
  filter_upwards [Recovery.closure_inter hd hq,(S.nearby h).eventually_nhds] with u hu hs
  apply mem_closure_iff_frequently.mpr
  intro hn
  apply mem_closure_iff_frequently.mp hu
  refine (hn.and hs).mono ?_
  rintro v ⟨hn',h₁,h₂,h₃⟩ ⟨hv,hv'⟩
  have hh : S.Deformation c v := hv
  exact hn' (S.lifted hh h₁ h₂ h₃ (fun P R => hg v hv' (S.f v) P R (S.degree v) hh.coordinates))

end FreeFrame.PhysicalSites

def DeformedAt (n : ℕ) : Prop :=
  ∃ (p : Pairing n) (F : FreeFrame p), ∀ i, ∃ (S : F.PhysicalSites i) (c : ℂ),
    S.Centre c ∧ closure {u | S.Deformation c u} ∈ 𝓝 (F.base i)

theorem DeformedAt.lifted (h : DeformedAt n) : LiftedAt n := by
  obtain ⟨p,F,h⟩ := h
  refine ⟨p,F,fun i => ?_⟩
  obtain ⟨S,c,hc,hS⟩ := h i
  exact ⟨S,S.dense_lifted hc hS⟩

theorem deformed_testProducts (h : ∀ᶠ n in atTop, DeformedAt n) : TestProducts :=
  lifted_testProducts (h.mono fun _ hn => hn.lifted)

open Arithmetic Step22 in
theorem deformed_log (h : ∀ᶠ n in atTop, DeformedAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  lifted_log (h.mono fun _ hn => hn.lifted)

open Arithmetic Step22 in
theorem deformed_limits (h : ∀ᶠ n in atTop, DeformedAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  lifted_limits (h.mono fun _ hn => hn.lifted) hl

end XXZ.Step60.Free
end
end

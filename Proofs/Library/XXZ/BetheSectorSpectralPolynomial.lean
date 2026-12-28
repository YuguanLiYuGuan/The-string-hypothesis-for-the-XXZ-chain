import XXZ.BetheTransferCommute

/-! The sign symmetry and the polynomial spectral equation for the physical
inhomogeneous double row. Adapted from the earlier BetheSiteSign,
BetheSiteComponent, and BetheSectorSpectralPolynomial. Each local matrix is
multiplied by its site exponent, giving a common nonzero monomial in the
characteristic equation. -/

noncomputable section
open Complex
namespace XXZ.Bethe

section Sign

variable {I : Type*} [Fintype I] [DecidableEq I]

def siteSpinSign (σ : I → ℂ) (x : I → Bool) : ℂ :=
  ∏ j, if x j then σ j else 1

private theorem siteSpinSign_swap (σ : I → ℂ) (sign : ∀ i, σ i * σ i=1)
    (i : I) (x : Option I → Bool) (neq : x none ≠ x (some i)) :
    siteSpinSign σ ((x ∘ Equiv.swap none (some i)) ∘ some) =
      σ i * siteSpinSign σ (x ∘ some) := by
  classical
  let f := fun j : I => if x (some j) then σ j else 1
  let g := fun j : I => if x (Equiv.swap none (some i) (some j)) then σ j else 1
  change ∏ j, g j = σ i * ∏ j, f j
  rw [←Finset.mul_prod_erase _ g (Finset.mem_univ i),←Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  have other : (∏ j ∈ Finset.univ.erase i, g j) = ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    have nji := Finset.ne_of_mem_erase hj
    simp [g,f,Equiv.swap_apply_def,nji]
  rw [other,←mul_assoc]
  congr 1
  cases aux : x none <;> cases bit : x (some i) <;> simp_all [g,f,Equiv.swap_apply_def]

omit [DecidableEq I] in
theorem siteSpinSign_ne_zero (σ : I → ℂ) (sign : ∀ i, σ i*σ i=1) (x : I → Bool) :
    siteSpinSign σ x≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split
  · exact left_ne_zero_of_mul (ne_zero_of_eq_one (sign i))
  · exact one_ne_zero

private theorem sign_sinh_of_exp {k u v : ℂ} (sk : k*k=1) (h : exp v=k*exp u) :
    sinh v=k*sinh u := by
  have inv : k⁻¹=k := inv_eq_of_mul_eq_one_left sk
  simp [sinh,exp_neg,h,inv]
  ring

private def multiplySiteSign (σ : I → ℂ) (c : ℂ)
    (w : SpinAmplitudes (Option I)) : SpinAmplitudes (Option I) :=
  fun x => c * siteSpinSign σ (x ∘ some) * w x

private theorem localR_siteSign (σ : I → ℂ) (sign : ∀ i, σ i*σ i=1)
    (i : I) (η c u v : ℂ) (ex : exp v=σ i*exp u) (w : SpinAmplitudes (Option I)) :
    localR none (some i) η v (multiplySiteSign σ c w) =
      multiplySiteSign σ (c*σ i) (localR none (some i) η u w) := by
  funext x
  have sh := sign_sinh_of_exp (sign i) ex
  have add : exp (v+η)=σ i*exp (u+η) := by rw [exp_add,exp_add,ex,mul_assoc]
  have sha := sign_sinh_of_exp (sign i) add
  by_cases eq : x none=x (some i)
  · simp only [localR,multiplySiteSign,eq,ite_true,sha]
    ring
  · simp only [localR,multiplySiteSign,eq,ite_false,sh,swapSpin,
      siteSpinSign_swap σ sign i x eq]
    ring

private theorem inhomogeneousSpinRow_siteSign (σ : I → ℂ) (sign : ∀ i, σ i*σ i=1)
    {δ δ' : I → ℂ} (sites : ∀ i, exp (δ' i)=σ i*exp (δ i)) (η u : ℂ) (cs : List I)
    (c : ℂ) (w : SpinAmplitudes (Option I)) :
    inhomogeneousSpinRow none η (Option.elim' 0 δ') (cs.map some) u (multiplySiteSign σ c w) =
      multiplySiteSign σ c (inhomogeneousSpinRow none η (Option.elim' 0 δ) (cs.map some) u w) := by
  induction cs generalizing c w with
  | nil => rfl
  | cons i cs ih =>
    have inn : exp (u+δ' i)=σ i*exp (u+δ i) := by rw [exp_add,exp_add,sites]; ring
    have inv : (σ i)⁻¹=σ i := inv_eq_of_mul_eq_one_left (sign i)
    have out : exp (u-δ' i)=σ i*exp (u-δ i) := by simp [sub_eq_add_neg,exp_add,exp_neg,sites,inv]; ring
    simp only [List.map_cons,inhomogeneousSpinRow,Option.elim'_some]
    rw [localR_siteSign σ sign i _ _ _ _ inn,ih,localR_siteSign σ sign i _ _ _ _ out,
      mul_assoc,sign,mul_one]

/-- Every entry of the open XXZ double row is conjugated by the same
diagonal physical operator. -/
theorem rowEntry_siteSign (σ : I → ℂ) (sign : ∀ i, σ i*σ i=1)
    {δ δ' : I → ℂ} (sites : ∀ i, exp (δ' i)=σ i*exp (δ i)) (η u : ℂ) (cs : List I)
    (a b : Bool) (w : SpinAmplitudes I) (x : I → Bool) :
    rowEntry η δ' cs u a b (fun z => siteSpinSign σ z*w z) x =
      siteSpinSign σ x*rowEntry η δ cs u a b w x := by
  have ket : auxKet b (fun z => siteSpinSign σ z*w z) = multiplySiteSign σ 1 (auxKet b w) := by
    funext z
    by_cases hz : z none=b <;> simp [auxKet,multiplySiteSign,hz]
  rw [rowEntry_apply,rowEntry_apply,ket,inhomogeneousSpinRow_siteSign σ sign sites]
  simp [multiplySiteSign,addAux,Function.comp_def]

end Sign

section Clearing

variable {I J : Type*} [DecidableEq I]

private def clearedWeight (Y : MvPolynomial J ℂ) (η v : ℂ) (inward : Bool) :
    MvPolynomial J ℂ :=
  (if inward then MvPolynomial.C (exp v)*Y^2-MvPolynomial.C (exp (-v)) else
    MvPolynomial.C (exp v)-MvPolynomial.C (exp (-v))*Y^2) * MvPolynomial.C (2*sinh η)⁻¹

private theorem eval_clearedWeight (h : J → ℂ) (Y : MvPolynomial J ℂ) (η v d : ℂ)
    (rep : MvPolynomial.eval h Y=exp d) (inward : Bool) :
    MvPolynomial.eval h (clearedWeight Y η v inward) =
      exp d * (sinh (if inward then v+d else v-d)/sinh η) := by
  have nd := exp_ne_zero d
  have sh : exp d*sinh (if inward then v+d else v-d)=
      (if inward then exp v*(exp d)^2-exp (-v) else exp v-exp (-v)*(exp d)^2)/2 := by
    cases inward <;> simp only [Bool.false_eq_true,ite_false,ite_true,sinh,
      exp_sub,exp_add,exp_neg,neg_add_rev,neg_sub] <;> field_simp [nd,exp_ne_zero v]
  rw [←mul_div_assoc,sh]
  cases inward <;> simp [clearedWeight,rep,div_eq_mul_inv,mul_assoc,mul_comm]

private abbrev PolyAmplitudes (I J : Type*) := (I → Bool) → MvPolynomial J ℂ

private def clearedLocalR (Y : MvPolynomial J ℂ) (i : I) (η v : ℂ) (inward : Bool)
    (w : PolyAmplitudes (Option I) J) : PolyAmplitudes (Option I) J := fun x =>
  if x none=x (some i) then clearedWeight Y η (v+η) inward*w x else
    clearedWeight Y η v inward*w x + Y*w (x ∘ Equiv.swap none (some i))

private theorem eval_clearedLocalR (h : J → ℂ) (Y : MvPolynomial J ℂ) (i : I) (η v d c : ℂ)
    (rep : MvPolynomial.eval h Y=exp d) (inward : Bool)
    (P : PolyAmplitudes (Option I) J) (w : SpinAmplitudes (Option I))
    (incoming : ∀ x, MvPolynomial.eval h (P x)=c*w x) (x : Option I → Bool) :
    MvPolynomial.eval h (clearedLocalR Y i η v inward P x) =
      (exp d*c)*localR none (some i) η (if inward then v+d else v-d) w x := by
  by_cases eq : x none=x (some i) <;> cases inward <;>
    simp only [clearedLocalR,localR,swapSpin,eq,ite_true,ite_false,Bool.false_eq_true,map_mul,map_add,
      eval_clearedWeight h Y η _ d rep,rep,incoming]
  all_goals ring_nf

private def clearedSpinRow (Y : I → MvPolynomial J ℂ) (η v : ℂ) :
    List I → PolyAmplitudes (Option I) J → PolyAmplitudes (Option I) J
  | [], w => w
  | i::cs, w => clearedLocalR (Y i) i η v false
      (clearedSpinRow Y η v cs (clearedLocalR (Y i) i η v true w))

private def siteMonomial (y : I → ℂ) (cs : List I) : ℂ :=
  (cs.map (fun j => (y j)^2)).prod

private theorem eval_clearedSpinRow (h : J → ℂ) (Y : I → MvPolynomial J ℂ)
    (δ : I → ℂ) (rep : ∀ i, MvPolynomial.eval h (Y i)=exp (δ i)) (η v : ℂ) (cs : List I)
    (c : ℂ) (P : PolyAmplitudes (Option I) J) (w : SpinAmplitudes (Option I))
    (incoming : ∀ x, MvPolynomial.eval h (P x)=c*w x) (x : Option I → Bool) :
    MvPolynomial.eval h (clearedSpinRow Y η v cs P x) =
      (siteMonomial (fun i => exp (δ i)) cs*c)*
        inhomogeneousSpinRow none η (Option.elim' 0 δ) (cs.map some) v w x := by
  induction cs generalizing c P w x with
  | nil => simpa [clearedSpinRow,siteMonomial,inhomogeneousSpinRow] using incoming x
  | cons i cs ih =>
    have hi := eval_clearedLocalR h (Y i) i η v (δ i) c (rep i) true P w incoming
    have mid := ih _ _ _ hi
    have ho := eval_clearedLocalR h (Y i) i η v (δ i) _ (rep i) false _ _ mid x
    simp only [clearedSpinRow,siteMonomial,List.map_cons,List.prod_cons,inhomogeneousSpinRow]
    simpa only [siteMonomial,Bool.false_eq_true,ite_false,ite_true,Option.elim'_some,
      pow_two,mul_assoc,mul_left_comm,mul_comm] using ho

/-- Clearing the two local site exponents in every column also works for
the trace of the physical row, for every incoming and outgoing amplitude. -/
theorem exists_cleared_partialTrace (Y : I → MvPolynomial J ℂ) (η v : ℂ)
    (cs : List I) (w : SpinAmplitudes I) (x : I → Bool) :
    ∃ p : MvPolynomial J ℂ, ∀ (h : J → ℂ) (δ : I → ℂ),
      (∀ i, MvPolynomial.eval h (Y i)=exp (δ i)) →
      MvPolynomial.eval h p = (cs.map (fun i => exp (δ i)^2)).prod *
        partialTrace (inhomogeneousSpinRow none η (Option.elim' 0 δ) (cs.map some) v) w x := by
  let P : Bool → (Option I → Bool) → MvPolynomial J ℂ :=
    fun b z => MvPolynomial.C (auxKet b w z)
  refine ⟨clearedSpinRow Y η v cs (P false) (addAux false x) +
    clearedSpinRow Y η v cs (P true) (addAux true x), ?_⟩
  intro h δ hy
  have eval (b : Bool) := eval_clearedSpinRow h Y δ hy η v cs 1 (P b) (auxKet b w)
    (fun z => by simp [P]) (addAux b x)
  rw [map_add, eval false, eval true]
  simp [siteMonomial,partialTrace,mul_add]

end Clearing

open Polynomial

theorem exists_sector_spectral_polynomial {L M : ℕ} (η v : ℂ)
    (g : MvPolynomial (Fin (L+1)) ℂ) :
    ∃ W : MvPolynomial (Fin (L+1)) ℂ, ∀ (h : Fin (L+1) → ℂ) (δ : Fin L → ℂ),
      (∀ i : Fin L, h i.castSucc=exp (δ i)) →
      (MvPolynomial.eval h W=0 ↔ MvPolynomial.eval h g ∈
        spectrum ℂ (inhomogeneousSectorTransfer L M η δ v)) := by
  classical
  let Y : Fin L → MvPolynomial (Fin (L+1)) ℂ := fun i => MvPolynomial.X i.castSucc
  let cs := List.ofFn (id : Fin L → Fin L)
  let K := (cs.map (fun i => Y i ^ 2)).prod
  have entry (a b : Sector L M) := exists_cleared_partialTrace Y η v cs (basisAmplitude b)
    (sectorBits a)
  choose p rep using entry
  let T : Matrix (Sector L M) (Sector L M) (MvPolynomial (Fin (L+1)) ℂ) := p
  let W := ((K * g) • (1 : Matrix (Sector L M) (Sector L M) (MvPolynomial (Fin (L+1)) ℂ)) - T).det
  refine ⟨W, ?_⟩
  intro h δ hδ
  let k := (cs.map (fun i => exp (δ i)^2)).prod
  have hy (i : Fin L) : MvPolynomial.eval h (Y i)=exp (δ i) := by simpa [Y] using hδ i
  have hk : MvPolynomial.eval h K=k := by simp [K,k,Y,cs,List.prod_ofFn,List.map_ofFn,hδ]
  have nz : k ≠ 0 := by simp [k,cs,List.map_ofFn,List.prod_ofFn,Finset.prod_ne_zero_iff,exp_ne_zero]
  have evalT (a b : Sector L M) : MvPolynomial.eval h (T a b) =
      k * inhomogeneousSectorTransfer L M η δ v a b := rep a b h δ hy
  have mat : ((K*g) • (1 : Matrix (Sector L M) (Sector L M) (MvPolynomial (Fin (L+1)) ℂ)) - T).map (MvPolynomial.eval h) =
      k • (MvPolynomial.eval h g • 1 - inhomogeneousSectorTransfer L M η δ v) := by
    ext a b
    by_cases eq : a=b <;> simp [Matrix.map_apply,eq,smul_eq_mul,hk,evalT,mul_sub]
  change MvPolynomial.eval h (_ : Matrix _ _ _).det=0 ↔ _
  rw [RingHom.map_det]
  change (((K*g) • 1 - T).map (MvPolynomial.eval h)).det=0 ↔ _
  rw [mat,Matrix.det_smul]
  simp [nz,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det]

/-- A local change of sign in the site exponent conjugates the sector
transfer matrix by the diagonal product of spin signs. -/
theorem inhomogeneousSectorTransfer_spectrum_siteSign {L M : ℕ} (η v : ℂ)
    (σ : Fin L → ℂ) (hs : ∀ i, σ i*σ i=1) {δ δ' : Fin L → ℂ}
    (hδ : ∀ i, exp (δ' i)=σ i*exp (δ i)) :
    spectrum ℂ (inhomogeneousSectorTransfer L M η δ' v) =
      spectrum ℂ (inhomogeneousSectorTransfer L M η δ v) := by
  classical
  let cs := List.ofFn (id : Fin L → Fin L)
  let d : Sector L M → ℂ := fun s => siteSpinSign σ (sectorBits s)
  let D := Matrix.diagonal d
  have key (s t : Sector L M) (b : Bool) :
      d t * rowEntry η δ' cs v b b (basisAmplitude t) (sectorBits s) =
        d s * rowEntry η δ cs v b b (basisAmplitude t) (sectorBits s) := by
    have ket : (fun z => siteSpinSign σ z*basisAmplitude t z) = d t • basisAmplitude t := by
      funext z
      by_cases eq : z=sectorBits t <;> simp [basisAmplitude,d,eq,smul_eq_mul]
    have hr := rowEntry_siteSign σ hs hδ η v cs b b (basisAmplitude t) (sectorBits s)
    simpa only [ket,map_smul,Pi.smul_apply,smul_eq_mul,d] using hr
  have inter : inhomogeneousSectorTransfer L M η δ' v * D =
      D * inhomogeneousSectorTransfer L M η δ v := by
    ext s t
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    have e := congrArg₂ (·+·) (key s t false) (key s t true)
    simpa only [←mul_add,inhomogeneousSectorTransfer,partialTrace,rowEntry_apply,cs] using e
  have nd : D.det≠0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => siteSpinSign_ne_zero σ hs _
  ext a
  have mul : (a • 1-inhomogeneousSectorTransfer L M η δ' v)*D =
      D*(a • 1-inhomogeneousSectorTransfer L M η δ v) := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,inter]
  have dets := congrArg Matrix.det mul
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm D.det] at dets
  have equal := mul_right_cancel₀ nd dets
  simp only [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det,equal]

end XXZ.Bethe

import XXZ.PhaseFourSiteCircle

/-! Step65_station §2. Real sites and imaginary anisotropy.
Conjugation takes the Baxter relation at −conj u back to the
same equation at u. The three prefactors all acquire a minus sign. -/
noncomputable section
open Complex Polynomial Finset
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Station
open Step37 Step37.FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℂ} {θ : FcSite n} {x : Index n → ℂ} {τ : ℂ → ℂ}

def bar (θ : FcSite n) : FcSite n := fun i => conj (θ i)
def realSites (θ : FcSite n) := ∀ i, conj (θ i) = θ i

theorem bar_coordinates (θ : FcSite n) (j : Index n) :
    fcSiteCoordinates n (bar θ) j = conj (fcSiteCoordinates n θ j) := by
  rw [fcSiteCoordinates,fcSiteCoordinates,←coeff_map]
  simp [bar,sinh_conj,-coeff_map,Polynomial.map_prod]

theorem bar_reduce (z : ℂ) (k : ℕ) (a : ℂ) (v : Fin k → ℂ) :
    (reduce (conj z) k (conj a) (fun i => conj (v i))).1 =
      (reduce z k a v).1.map (conj : ℂ →+* ℂ) ∧
    (reduce (conj z) k (conj a) (fun i => conj (v i))).2 =
      (reduce z k a v).2.map (conj : ℂ →+* ℂ) := by
  induction k with
  | zero => simp [reduce]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i => v i.succ)
    simp [reduce,h₁,h₂,argSum,argProd,map_ofNat]

theorem bar_site (z : ℂ) (x : Index n → ℂ) :
    site n (conj z) (fun i => conj (x i)) = (site n z x).map (conj : ℂ →+* ℂ) := by
  obtain ⟨h₁,h₂⟩ := bar_reduce z n 1 (x ∘ Sum.inl)
  obtain ⟨g₁,g₂⟩ := bar_reduce z n 0 (x ∘ Sum.inr)
  simp only [map_one,map_zero,Function.comp_def] at h₁ h₂ g₁ g₂
  simp [site,product,divided,Function.comp_def,h₁,h₂,g₁,g₂,argSum,argProd,map_ofNat]

theorem bar_map (hi : conj η = -η) (hθ : realSites θ)
    (he : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) :
    mapCoeff n (cosh η) (fun i => conj (x i)) = fcSiteCoordinates n θ := by
  have hc : conj (cosh η) = cosh η := by rw [←cosh_conj,hi,cosh_neg]
  have ht : bar θ = θ := funext hθ
  funext j
  conv_lhs => rw [mapCoeff,←hc,bar_site,coeff_map]
  exact (congrArg conj (congrFun he j)).trans ((bar_coordinates θ j).symm.trans (by rw [ht]))

theorem bar_s (u : ℂ) : conj (s (-conj u)) = s u := by
  simp [s,←sinh_conj]

theorem bar_power (hθ : realSites θ) (u : ℂ) :
    conj (sitePower θ (-conj u)) = sitePower θ u := by
  simp only [sitePower,map_prod,map_sub,bar_s]
  unfold realSites at hθ
  simp [s,←sinh_conj,hθ]

theorem bar_Q (x : Index n → ℂ) (u : ℂ) :
    conj ((Q n x).eval (s (-conj u))) = (Q n (fun j => conj (x j))).eval (s u) := by
  have h (k : ℕ) (v : Fin k → ℂ) :
      conj ((input k 1 v).eval (s (-conj u))) =
        (input k 1 (fun i => conj (v i))).eval (s u) := by
    induction k with
    | zero => simp [input]
    | succ k ih =>
      simp only [input,eval_add,eval_C,eval_mul,eval_X,map_add,map_mul,bar_s,ih]
  exact h n (x ∘ Sum.inl)

theorem bar_equation (hi : conj η = -η) (hθ : realSites θ)
    (hτ : ∀ u, conj (τ (-conj u)) = τ u)
    (hx : ScalarEquation n η θ x τ) :
    ScalarEquation n η θ (fun j => conj (x j)) τ := by
  refine ⟨bar_map hi hθ hx.1,?_⟩
  intro u
  have hd : conj (normDen n η (-conj u)) = -normDen n η u := by
    have he : conj (2*(-conj u)+η) = -(2*u+η) := by simp [hi,map_ofNat];ring
    rw [normDen,normDen,map_mul,map_pow,←sinh_conj,he,sinh_neg,←sinh_conj η,hi,sinh_neg,
      pow_mul,neg_sq,←pow_mul,neg_mul]
  have ha : conj (numeratorA θ η (-conj u)) = -numeratorA θ η u := by
    have he : -conj u + η = -conj (u+η) := by rw [map_add,hi];ring
    rw [numeratorA,numeratorA,he,map_mul,map_mul,map_mul,map_ofNat,bar_power hθ,
      ←sinh_conj,←cosh_conj,map_neg,map_neg,starRingEnd_self_apply,starRingEnd_self_apply,
      sinh_neg,cosh_neg,mul_neg,neg_mul,neg_mul]
  have hb : conj (numeratorD θ η (-conj u)) = -numeratorD θ η u := by
    have he : -conj u + η = -conj (u+η) := by rw [map_add,hi];ring
    rw [numeratorD,numeratorD,he,map_mul,map_mul,map_mul,map_ofNat,bar_power hθ,
      ←sinh_conj,←cosh_conj,map_neg,map_neg,starRingEnd_self_apply,starRingEnd_self_apply,
      sinh_neg,cosh_neg,mul_neg,neg_mul,neg_mul]
  have he := congrArg conj (hx.2 (-conj u))
  rw [map_mul,map_mul,hτ,hd,map_add,map_mul,map_mul,ha,hb,
    show -conj u+η/2 = -conj (u+η/2) by simp [hi,map_ofNat];ring,
    show -conj u-η/2 = -conj (u-η/2) by simp [hi,map_ofNat];ring,
    show -conj u+3*η/2 = -conj (u+3*η/2) by simp [hi,map_ofNat];ring,
    bar_Q,bar_Q,bar_Q] at he
  linear_combination -he

end XXZ.Step61.Site.Station

end

/-! The joint eigenvector argument from BetheJointEigenvalue
for a possibly infinite indexing set. A minimal nonzero invariant
subspace consists of joint eigenvectors. For a skew-adjoint matrix
its range has zero intersection with its kernel. -/
noncomputable section
open Complex Matrix Module
open scoped ComplexConjugate ComplexOrder
namespace XXZ.Step61.Site.Station

variable {V κ ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype ι] [DecidableEq ι]

theorem simultaneous (A : κ → Module.End ℂ V) (com : ∀ i j, Commute (A i) (A j))
    (p : Submodule ℂ V) (hp : p ≠ ⊥) (pres : ∀ i, Set.MapsTo (A i) p p) :
    ∃ (v : V) (τ : κ → ℂ), v ∈ p ∧ v ≠ 0 ∧ ∀ i, A i v = τ i • v := by
  classical
  let good (q : Submodule ℂ V) := q ≤ p ∧ q ≠ ⊥ ∧ ∀ i, Set.MapsTo (A i) q q
  have h : ∃ k : ℕ, ∃ q, good q ∧ finrank ℂ q = k := ⟨_,p,⟨le_rfl,hp,pres⟩,rfl⟩
  obtain ⟨q,⟨hqp,hq,hq'⟩,hr⟩ := Nat.find_spec h
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  have hh (i : κ) : ∃ z : ℂ, A i v = z • v := by
    let D := (A i).restrict (hq' i)
    let _ : Nontrivial q := Submodule.nontrivial_iff_ne_bot.mpr hq
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue D
    obtain ⟨w,hw,hn⟩ := hz.exists_hasEigenvector
    let W := q ⊓ (A i).eigenspace z
    have seed : (w:V) ∈ W := ⟨w.2,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw))⟩
    have hW : good W := by
      refine ⟨inf_le_left.trans hqp,fun e => hn (Subtype.ext (by simpa [e] using seed)),?_⟩
      intro j u hu
      refine ⟨hq' j hu.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      calc
        A i (A j u) = A j (A i u) := DFunLike.congr_fun (com i j).eq u
        _ = z • A j u := by rw [Module.End.mem_eigenspace_iff.mp hu.2,map_smul]
    have e : W = q := Submodule.eq_of_le_of_finrank_le inf_le_left
      (hr.le.trans (Nat.find_min' h ⟨W,hW,rfl⟩))
    have hv' : v ∈ W := e.symm ▸ hv
    exact ⟨z,Module.End.mem_eigenspace_iff.mp hv'.2⟩
  choose τ hτ using hh
  exact ⟨v,τ,hqp hv,h0,hτ⟩

theorem conj_eigen {T : Matrix ι ι ℂ} {a : ℂ} {v : ι → ℂ}
    (h : T * Tᴴ = Tᴴ * T) (he : T *ᵥ v = a • v) : Tᴴ *ᵥ v = conj a • v := by
  let A := T - a • (1:Matrix ι ι ℂ)
  have ha : A * Aᴴ = Aᴴ * A := by
    simp only [A,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h,smul_sub]
    rw [smul_comm a (star a)]
    abel
  have hv : A *ᵥ v = 0 := by rw [show A = T - _ from rfl,sub_mulVec,smul_mulVec,one_mulVec,he,sub_self]
  have hz : Aᴴ *ᵥ v = 0 := by
    rw [←self_mul_conjTranspose_mulVec_eq_zero,ha,←mulVec_mulVec,hv,mulVec_zero]
  unfold A at hz
  rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,sub_mulVec,smul_mulVec,
    one_mulVec,sub_eq_zero] at hz
  exact hz

theorem by_characters (T : κ → Matrix ι ι ℂ) (hc : ∀ i j, Commute (T i) (T j))
    (D : Matrix ι ι ℂ) (hh : Dᴴ = -D) (hd : ∀ i, Commute (T i) D)
    (ht : ∀ (v : ι → ℂ) (τ : κ → ℂ), v ≠ 0 →
      (∀ i, T i *ᵥ v = τ i • v) → D *ᵥ v = 0) : D = 0 := by
  let A (i : κ) := (T i).toLin'
  let p := LinearMap.range D.toLin'
  have hA (i j) : Commute (A i) (A j) := by
    apply LinearMap.ext
    intro x
    change T i *ᵥ (T j *ᵥ x) = T j *ᵥ (T i *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,(hc i j).eq]
  have hI (i) : Set.MapsTo (A i) p p := by
    rintro _ ⟨x,rfl⟩
    refine ⟨T i *ᵥ x,?_⟩
    change D *ᵥ (T i *ᵥ x) = T i *ᵥ (D *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,(hd i).eq]
  by_contra hD
  have hp : p ≠ ⊥ := fun he => hD (Matrix.toLin'.injective
    ((LinearMap.range_eq_bot.mp he).trans (map_zero _).symm))
  obtain ⟨v,τ,⟨x,hx⟩,hv,he⟩ := simultaneous A hA p hp hI
  change D *ᵥ x = v at hx
  have hm := ht v τ hv he
  apply hv
  apply dotProduct_star_self_eq_zero.mp
  calc
    star v ⬝ᵥ v = star (D *ᵥ x) ⬝ᵥ v := by rw [hx]
    _ = 0 := by rw [star_mulVec,←dotProduct_mulVec,hh,neg_mulVec,hm,neg_zero,dotProduct_zero]

end XXZ.Step61.Site.Station

end

/-! Step65_station §2. The commutative transfer algebra is closed
under adjoints for real sites. The two scalar solutions then agree
by the same triangular recovery at the given nonzero pivots.
Continuation in a single variable gives the identity for complex
sites. -/
noncomputable section
open Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site.Station
open Bethe Step33 Step37 Step37.FcWronskian Step60.Free.Reflection

variable {n : ℕ} {η : ℂ} {P : Formula n} {θ : FcSite n}

theorem isHermitian (hP : UnscaledRead P) (he : Eligible P η θ)
    (hp : ∀ j : Fin n, pivot j η ≠ 0)
    (hi : conj η = -η) (hθ : realSites θ) (j : Index n) :
    (recovered P (η,θ) j)ᴴ = recovered P (η,θ) j := by
  let A (u) := inhomogeneousSectorTransfer (2*n) n η θ u
  let X := recovered P (η,θ) j
  have ha (u) : (A u)ᴴ = A (-conj u) := by
    unfold A;rw [transfer_adjoint,hi,neg_neg,funext hθ]
  have hc (u v) : Commute (A u) (A v) :=
    inhomogeneousSectorTransfer_commute _ _ _ he.1 _ _ _
  have hx (u) : Commute (A u) X := applied_commute (.var (.inr (.inr u))) (P j) he.1 θ
  have hy (u) : A u * Xᴴ = Xᴴ * A u := by
    have ht := congrArg Matrix.conjTranspose (hx (-conj u)).eq.symm
    rw [conjTranspose_mul,conjTranspose_mul,ha,map_neg,starRingEnd_self_apply,neg_neg] at ht
    exact ht
  have hn : X * Xᴴ = Xᴴ * X := by
    apply (P j).intertwine (A:=operators n (η,θ)) (B:=operators n (η,θ))
    rintro (f|k|u)
    · simp [operators]
    · simp [operators,inputs]
    exact hy u
  change Xᴴ = X
  apply sub_eq_zero.mp
  apply by_characters A hc
  · rw [conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  · intro u
    change _ * _ = _ * _
    rw [Matrix.mul_sub,Matrix.sub_mul,hy,(hx u).eq]
  intro v τ hv hτ
  have hq (u) : conj (τ (-conj u)) = τ u := by
    have h := conj_eigen (T:=A (-conj u))
      (by rw [ha];exact (hc _ _).eq) (hτ _)
    rw [ha,map_neg,starRingEnd_self_apply,neg_neg,hτ] at h
    exact (smul_left_injective ℂ hv h).symm
  have hj : JointCharacter n η θ τ := ⟨v,hv,hτ⟩
  have hh := bar_equation hi hθ hq (hP.solution he hj)
  have ht : scalarOutput P η θ τ = fun k => conj (scalarOutput P η θ τ k) :=
    hP η he.1 hp θ _ τ hj hh
  have ht' : X *ᵥ v = scalarOutput P η θ τ j • v := recovered_action P hτ j
  rw [Matrix.sub_mulVec,conj_eigen hn ht',ht',←congrFun ht j,sub_self]

theorem bar_bar (θ : FcSite n) : bar (bar θ) = θ := by
  funext j;simp [bar]

theorem bar_applied (p : FcExpr (Symbol n)) (η : ℂ) (hi : conj η = -η) :
    AnalyticOnNhd ℂ (fun θ => (applied p η (bar θ))ᴴ) Set.univ := by
  intro θ _
  induction p with
  | const c => exact analyticAt_const (v:=(c • (1:FcMat n))ᴴ)
  | var j =>
    rcases j with f|k|u
    · exact analyticAt_const (v:=(f.val η • (1:FcMat n))ᴴ)
    · have he (x : FcSite n) :
          (fcSiteCoordinates n (bar x) k • (1:FcMat n))ᴴ =
            fcSiteCoordinates n x k • (1:FcMat n) := by
        rw [bar_coordinates,conjTranspose_smul,conjTranspose_one,starRingEnd_apply,star_star]
      change AnalyticAt ℂ (fun x => (fcSiteCoordinates n (bar x) k • (1:FcMat n))ᴴ) θ
      simp only [he]
      exact (analyticAt_pi_iff.mp (fcSiteCoordinates_analyticAt n θ) k).smul analyticAt_const
    have he (x : FcSite n) :
        (inhomogeneousSectorTransfer (2*n) n η (bar x) u)ᴴ =
          inhomogeneousSectorTransfer (2*n) n η x (-conj u) := by
      rw [transfer_adjoint,hi,neg_neg]
      exact congrArg (fun d => inhomogeneousSectorTransfer (2*n) n η d (-conj u)) (bar_bar x)
    change AnalyticAt ℂ (fun x => (inhomogeneousSectorTransfer (2*n) n η (bar x) u)ᴴ) θ
    simp only [he]
    exact applied_sites (.var (.inr (.inr (-conj u)))) η θ trivial
  | add p q hp hq =>
    simp only [applied,FcExpr.matrix,conjTranspose_add]
    exact hp.add hq
  | mul p q hp hq =>
    simp only [applied,FcExpr.matrix,conjTranspose_mul]
    exact hq.mul hp

theorem adjoint (hP : UnscaledRead P) (he : ∀ θ, Eligible P η θ)
    (hp : ∀ j : Fin n, pivot j η ≠ 0) (hi : conj η = -η) (θ : FcSite n) (j : Index n) :
    (recovered P (η,bar θ) j)ᴴ = recovered P (η,θ) j := by
  let line (z : ℂ) : FcSite n := fun i => (θ i).re + (θ i).im*z
  have ha (z) : AnalyticAt ℂ line z := analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hr (t : ℝ) : realSites (line t) := by intro i;simp [line]
  have hθ : line I = θ := by funext i;exact re_add_im _
  have hl (z : ℂ) := (bar_applied (P j) η hi (line z) trivial).comp (ha z)
  have hg (z : ℂ) := (applied_sites (P j) η (line z) trivial).comp (ha z)
  ext a b
  let L := (Matrix.entryLinearMap ℂ ℂ a b : FcMat n →ₗ[ℂ] ℂ).toContinuousLinearMap
  have h := equal_positive (f:=fun z => L ((recovered P (η,bar (line z)) j)ᴴ))
    (g:=fun z => L (recovered P (η,line z) j))
    (fun z _ => (L.analyticAt _).comp (hl z))
    (fun z _ => (L.analyticAt _).comp (hg z))
    (fun u => by rw [show bar (line u.val) = line u.val from funext (hr _),
      isHermitian hP (he _) hp hi (hr _)])
  have ht := congrFun h I

  rw [hθ] at ht
  exact ht

end XXZ.Step61.Site.Station

end


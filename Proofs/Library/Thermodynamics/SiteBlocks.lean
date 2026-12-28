import XXZ.PhaseFourSiteIdentity
import XXZ.PhaseFourDetPivots

/-! At any regular anisotropy the ordered recovery matrices
commute and satisfy the original site equation for every θ.
No assumption on jointly simple spectrum is made there. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ} {z : ℂ} {θ : Shifts (2*n)} {P : Formula n}

theorem zero_matrix_at (q : FcExpr (Symbol n))
    (h : Vanishes n (fun z θ τ => q.eval (observed n z θ τ)))
    (ha : AnalyticAt ℂ (fun u => applied q u θ) z) :
    applied q z θ = 0 := by
  have hr (i j) : ∀ᶠ y in 𝓝[≠] z, applied q y θ i j = 0 :=
    ray (applied_entries q θ i j) (fun r hr => by change applied q r θ i j = 0; rw [zero_applied q h hr];rfl) z
  have hz : ∀ᶠ y in 𝓝[≠] z, applied q y θ = 0 := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hr i)] with y hy
    exact Matrix.ext hy
  exact tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono fun _ e => e.symm))

theorem UnscaledRead.site_equation (hr : UnscaledRead P) (he : Eligible P z θ) (j : Index n) :
    (Universal.fixed n (cosh z) j).matrix (recovered P (z,θ)) =
      fcSiteCoordinates n θ j • (1:FcMat n) := by
  let c : FcExpr (Symbol n) := .var (.inl ⟨cosh,fun _ => analyticAt_cosh.meromorphicAt⟩)
  let y : FcExpr (Symbol n) := .var (.inr (.inl j))
  let b : Option (Var n 0) → FcExpr (Symbol n) := fun i => i.elim c P
  let p := Universal.P n j
  let q := FcExpr.add (p.subst b) (.mul (.const (-1)) y)
  have hv : Vanishes n (fun z θ τ => q.eval (observed n z θ τ)) := by
    intro r h φ σ x hσ hx
    have hv' : (p.subst b).eval (observed n r φ σ) =
        mapCoeff n (cosh r) (scalarOutput P r φ σ) j := by
      rw [Universal.fixed_eval]
      unfold fcValues Universal.fixed
      rw [FcExpr.eval_subst,FcExpr.eval_subst]
      apply congrArg p.eval
      funext i
      cases i <;> rfl
    change (p.subst b).eval (observed n r φ σ) + (-1) * fcSiteCoordinates n φ j = _
    rw [hv',hr.positive h hσ hx,hx.1,neg_one_mul,add_neg_cancel]
  have ha (s : FcExpr (Option (Var n 0))) :
      AnalyticAt ℂ (fun u => applied (s.subst b) u θ) z := by
    induction s with
    | const => exact analyticAt_const
    | var i =>
      cases i with
      | none => exact analyticAt_cosh.smul (analyticAt_const (v:=(1:Sq n ℂ)))
      | some k => exact he.2 k
    | add _ _ h k => exact h.add k
    | mul _ _ h k => exact h.mul k
  have hq : applied q z θ = 0 := zero_matrix_at q hv ((ha p).add
    (analyticAt_const (v:=((-1:ℂ) • (1:FcMat n)) * (fcSiteCoordinates n θ j • 1))))
  change (p.subst b).matrix (operators n (z,θ)) +
    ((-1:ℂ) • (1:FcMat n)) * (fcSiteCoordinates n θ j • 1) = 0 at hq
  rw [Matrix.smul_mul,one_mul,neg_smul,one_smul,←sub_eq_add_neg,sub_eq_zero] at hq
  rw [←hq,matrix_subst,Universal.fixed,matrix_subst]
  apply congrArg p.matrix
  funext i
  cases i <;> rfl

theorem applied_commute (p q : FcExpr (Symbol n)) (hn : sinh z ≠ 0) (θ : Shifts (2*n)) :
    Commute (applied p z θ) (applied q z θ) := by
  have he (i j) : Commute (operators n (z,θ) i) (operators n (z,θ) j) := by
    rcases i with f|k|u
    · change _ * _ = _ * _
      simp [operators]
    · change _ * _ = _ * _
      simp [operators,inputs]
    rcases j with f|k|v
    · change _ * _ = _ * _
      simp [operators]
    · change _ * _ = _ * _
      simp [operators,inputs]
    exact inhomogeneousSectorTransfer_commute _ _ _ hn _ _ _
  change p.matrix (operators n (z,θ)) * q.matrix (operators n (z,θ)) =
    q.matrix (operators n (z,θ)) * p.matrix (operators n (z,θ))
  apply p.intertwine
  intro i
  symm
  exact q.intertwine (fun j => (he j i).eq)

theorem UnscaledRead.real (hr : UnscaledRead P) (j : Index n) :
    RealAction (fun p : Line n => p.w j) (fun z => applied (P j) z 0) := by
  refine ⟨applied_entries _ _,?_⟩
  intro p
  have hx : mapCoeff n (cosh p.η) p.w = fcSiteCoordinates n 0 :=
    (fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using p.site_eq)
  have ht (u : FcParameter) : p.τ u * betheDenominator n p.w p.η u.val =
      betheNumerator n p.w p.η u.val := by
    have e (y : ℂ) : (site n (cosh p.η) p.w).eval (s y) = sitePower (n:=n) 0 y := by
      simp only [(fcSiteCoordinates_iff n 0 _ _).mp hx,eval_prod,eval_sub,eval_X,eval_C,
        sitePower,s]
    rw [betheDenominator,betheNumerator,betheD_eq,betheA,e,e]
    change p.τ u * _ = numeratorA (n:=n) 0 p.η u.val / normDen n p.η u.val * _ +
      numeratorD (n:=n) 0 p.η u.val / normDen n p.η u.val * _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff (Step60.Fusion.den_ne n p.pos u)]
    rw [←p.solves u]
    ring
  obtain ⟨τ,ha,hb⟩ := physical_equation p.pos p.ne hx ht p.eigen
  have he := congrFun (hr.positive p.pos ⟨_,p.ne,hb⟩ ha) j
  rw [applied_action (P j) hb]
  exact congrArg (fun a : ℂ => a • p.v) he

end XXZ.Step61.Site

end

/-! First variation of the ordered matrix equations, before
passing to a scalar eigenvector. The sign of the upper-right
block compensates for the sign in the site curve. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian

variable {κ ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ℂ → κ → Matrix ι ι ℂ} {G : ℂ → Matrix ι ι ℂ}
  {B : κ → ℂ → Matrix ι ι ℂ} {d : ℕ}

def block (M D : κ → Matrix ι ι ℂ) (j : κ) :=
  Matrix.fromBlocks (M j) (D j) 0 (M j)

theorem block_coefficient (p : FcExpr κ)
    (hA : ∀ i, AnalyticAt ℂ (fun t => A t i) 0)
    (hB : ∀ i, AnalyticAt ℂ (B i) 0 ∧ ∀ t, A t i * G t - G t * A 0 i = t^d • B i t) :
    ∃ H : ℂ → Matrix ι ι ℂ, ContinuousAt H 0 ∧
      (∀ t, p.matrix (A t) * G t - G t * p.matrix (A 0) = t^d • H t) ∧
      p.matrix (block (A 0) (fun j => -B j 0)) =
        Matrix.fromBlocks (p.matrix (A 0)) (-H 0) 0 (p.matrix (A 0)) := by
  have hc (q : FcExpr κ) : ContinuousAt (fun t => q.matrix (A t)) 0 := by
    induction q with
    | const _ => exact continuousAt_const
    | var i => exact (hA i).continuousAt
    | add _ _ h k => exact h.add k
    | mul _ _ h k => exact h.mul k
  induction p with
  | const a =>
    refine ⟨fun _ => 0,continuousAt_const,fun t => by simp [FcExpr.matrix],?_⟩
    simp only [FcExpr.matrix,neg_zero]
    simpa only [Matrix.fromBlocks_one,smul_zero] using
      Matrix.fromBlocks_smul a (1:Matrix ι ι ℂ) (0:Matrix ι ι ℂ) (0:Matrix ι ι ℂ) (1:Matrix ι ι ℂ)
  | var i => exact ⟨_,(hB i).1.continuousAt,(hB i).2,rfl⟩
  | add p q hp hq =>
    obtain ⟨X,hX,eX,fX⟩ := hp
    obtain ⟨Y,hY,eY,fY⟩ := hq
    refine ⟨fun t => X t + Y t,hX.add hY,fun t => ?_,?_⟩
    · rw [FcExpr.matrix,FcExpr.matrix,Matrix.add_mul,Matrix.mul_add,smul_add,←eX,←eY]
      abel
    rw [FcExpr.matrix,fX,fY,Matrix.fromBlocks_add,FcExpr.matrix,add_zero,neg_add]
  | mul p q hp hq =>
    obtain ⟨X,hX,eX,fX⟩ := hp
    obtain ⟨Y,hY,eY,fY⟩ := hq
    refine ⟨fun t => p.matrix (A t) * Y t + X t * q.matrix (A 0),
      ((hc p).mul hY).add (hX.mul continuousAt_const),fun t => ?_,?_⟩
    · rw [FcExpr.matrix,FcExpr.matrix,smul_add,←mul_smul_comm,←smul_mul_assoc,←eX,←eY,
        mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]
      abel
    rw [FcExpr.matrix,fX,fY,Matrix.fromBlocks_multiply,FcExpr.matrix]
    simp only [mul_zero,zero_mul,add_zero,zero_add,mul_neg,neg_mul,neg_add,neg_zero]

theorem block_evaluation (p : FcExpr κ)
    (hd : 0 < d) (hG : AnalyticAt ℂ G 0) (hg : G 0 = 1)
    (hA : ∀ i, AnalyticAt ℂ (fun t => A t i) 0)
    (hB : ∀ i, AnalyticAt ℂ (B i) 0 ∧ ∀ t, A t i * G t - G t * A 0 i = t^d • B i t)
    (c : ℂ) (he : ∀ᶠ t : ℂ in 𝓝 0, p.matrix (A t) = (-(t^d)*c) • (1:Matrix ι ι ℂ)) :
    p.matrix (block (A 0) (fun j => -B j 0)) =
      Matrix.fromBlocks 0 (c • (1:Matrix ι ι ℂ)) 0 0 := by
  obtain ⟨X,hX,eX,fX⟩ := block_coefficient p hA hB
  have hz : p.matrix (A 0) = 0 := by
    rw [he.self_of_nhds]
    simp [zero_pow hd.ne']
  have hX0 : X 0 = (-c) • G 0 := by
    have hy : ContinuousAt (fun t => (-c) • G t) 0 := hG.continuousAt.const_smul (-c)
    apply tendsto_nhds_unique_of_eventuallyEq
      (hX.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hy.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    change t ≠ (0:ℂ) at ht'
    apply smul_right_injective _ (pow_ne_zero d ht')
    change t^d • X t = t^d • ((-c) • G t)
    rw [←eX,hz,mul_zero,sub_zero,ht,smul_mul_assoc,one_mul,←mul_smul,mul_neg,neg_mul]
  rw [fX,hz,hX0,hg,neg_smul,neg_neg]

variable [DecidableEq κ]

theorem block_direction (P : κ → FcExpr κ) (i : κ)
    (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) {U : ℂ → Matrix ι ι ℂ}
    (ha : AnalyticAt ℂ U 0) (hu : U 0 = 1)
    (hA : ∀ j, AnalyticAt ℂ (fun t => A t j) 0)
    (hc : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, A (ζ*t) j * U t = U t * A t j)
    (hm : ∀ t j k, Commute (A t j) (A t k))
    (he : ∀ t j, (P j).matrix (A t) = (Pi.single i (-(t^d)) : κ → ℂ) j • (1:Matrix ι ι ℂ)) :
    ∃ D : κ → Matrix ι ι ℂ, (∀ j k, Commute (block (A 0) D j) (block (A 0) D k)) ∧
      ∀ j, (P j).matrix (block (A 0) D) =
        Matrix.fromBlocks 0 ((if j=i then (1:ℂ) else 0) • (1:Matrix ι ι ℂ)) 0 0 := by
  obtain ⟨G,H,hG,hg,hH,hf⟩ := Cyclic.frame hζ ha hu d hd le_rfl
  choose B hB using fun j => Cyclic.descend hd hζ ha hu hG hg hH hf (hA j)
    (hc.mono fun _ ht => ht j)
  refine ⟨fun j => -B j 0,?_,fun j => block_evaluation (P j) hd hG hg hA hB _ ?_⟩
  · intro j k
    let p : FcExpr κ := .add (.mul (.var j) (.var k))
      (.mul (.const (-1)) (.mul (.var k) (.var j)))
    have hh := block_evaluation p hd hG hg hA hB 0 (by
      filter_upwards with t
      simp [p,FcExpr.matrix,(hm t j k).eq])
    change _ * _ = _ * _
    apply sub_eq_zero.mp
    simpa [p,FcExpr.matrix,←sub_eq_add_neg] using hh
  filter_upwards with t
  rw [he]
  by_cases hj : j=i <;> simp [hj]

end XXZ.Step61.Site

end

/-! A simultaneous first-order variation at every regular
anisotropy, with an arbitrary analytic representative on the
homogeneous chain. Neither diagonalization nor noncriticality
is required for this result. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe Step65.Det

variable {n : ℕ} {α : ℂ} {P : Formula n}

theorem pivot_all (h : Step65.Det.Pivots n α) (j : Fin n) : pivot j α ≠ 0 := by
  have hh : sinh (((n-j.val:ℕ):ℂ)*α) ≠ 0 := h.nonzero _ (by omega) (by omega)
  have he : (exp α ^ (n-j.val))⁻¹ - exp α ^ (n-j.val) = -(2*sinh (((n-j.val:ℕ):ℂ)*α)) := by
    rw [two_sinh,exp_neg,neg_sub,exp_nat_mul]
  rw [pivot,he,←exp_neg,←two_sinh]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hh))
    (mul_ne_zero two_ne_zero h.sinh_ne)

theorem UnscaledRead.atCenter (hr : UnscaledRead P) (he : Eligible P α 0) (j : Index n) :
    AtCenter α (fun p : Line n => p.w j) (fun z => applied (P j) z 0) := by
  refine ⟨hr.real j,?_⟩
  intro k l
  exact ((Matrix.entryLinearMap ℂ ℂ k l).toContinuousLinearMap.analyticAt _).comp (he.2 j)

theorem UnscaledRead.blocks (hr : UnscaledRead P) (he : ∀ θ, Eligible P α θ) (k : Index n) :
    ∃ D : Index n → FcMat n,
      (∀ i j, Commute (block (recovered P (α,0)) D i) (block (recovered P (α,0)) D j)) ∧
      ∀ i, (Universal.fixed n (cosh α) i).matrix (block (recovered P (α,0)) D) =
        Matrix.fromBlocks 0 ((if i=k then (1:ℂ) else 0) • (1:FcMat n)) 0 0 := by
  have hs := (he 0).1
  obtain ⟨hk,ζ,hζ,θ,hθ,h₀,hc,hcy⟩ := fcDirections (n:=n) k
  obtain ⟨U,ha,hu⟩ := cycle (L:=2*n) n (fcDirectionStart (n:=n) k) hs θ hθ h₀
  let A := fun t => recovered P (α,θ t)
  have hA (j) : AnalyticAt ℂ (fun t => A t j) 0 :=
    (applied_sites (P j) α _ trivial).comp (f:=θ) hθ
  have hU : AnalyticAt ℂ (fun t => U (α,t)) 0 :=
    ha.comp (f:=fun t => (α,t)) (analyticAt_const.prod analyticAt_id)
  have hcycle : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, A (ζ*t) j * U (α,t) = U (α,t) * A t j := by
    filter_upwards [hcy] with t ht j
    apply (P j).intertwine (A:=operators n (α,θ (ζ*t))) (B:=operators n (α,θ t))
    rintro (f|i|u)
    · simp [operators]
    · simp only [operators,inputs,Sum.elim_inr,Sum.elim_inl,hc,mul_pow,hζ.pow_eq_one,
        smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
    simp only [operators,inputs,Sum.elim_inr,ht]
    exact (hu α hs).2 _ _
  have h0 : A 0 = recovered P (α,0) := by rw [show A 0 = recovered P (α,θ 0) from rfl,h₀]
  rw [←h0]
  refine block_direction (Universal.fixed n (cosh α)) k hk hζ hU (hu α hs).1 hA hcycle
    (fun t i j => applied_commute (P i) (P j) hs (θ t)) ?_
  intro t i
  exact (hr.site_equation (he (θ t)) i).trans (by rw [hc])

theorem block_variations (h : Step65.Det.Pivots n α) {A : Index n → ℂ → FcMat n}
    (ha : ∀ j, AtCenter α (fun p : Line n => p.w j) (A j)) (k : Index n) :
    ∃ D : Index n → FcMat n,
      (∀ i j, Commute (block (fun l => A l α) D i) (block (fun l => A l α) D j)) ∧
      ∀ i, (Universal.fixed n (cosh α) i).matrix (block (fun l => A l α) D) =
        Matrix.fromBlocks 0 ((if i=k then (1:ℂ) else 0) • (1:FcMat n)) 0 0 := by
  obtain ⟨P,hP,hE⟩ := regular_read n
  have he := hE α h.sinh_ne (pivot_all h)
  have hx : (fun l => A l α) = recovered P (α,0) :=
    funext fun j => (ha j).eq (hP.atCenter (he 0) j)
  have hx' : (fun l : Var n 0 => A l α) = recovered P (α,0) := hx
  rw [hx,hx']
  exact hP.blocks he k

end XXZ.Step61.Site

end


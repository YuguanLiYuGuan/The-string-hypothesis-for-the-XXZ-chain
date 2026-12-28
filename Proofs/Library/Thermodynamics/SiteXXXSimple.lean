import XXZ.PhaseFourSiteXXXRead

/-! The spare variable at degree m in the second polynomial is
sent to the spare output of index zero. Its derivative is
independent of the true site coefficients. -/
noncomputable section
open Matrix Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {x : Point n m}

theorem eqIndex_inj (n m : ℕ) : Function.Injective (@eqIndex m (2*n-m+1)) :=
  fun _ _ h => finSumFinEquiv.injective (Fin.ext h)

theorem zero_output (hm : m ≤ n) :
    output (X^(2*n)) = (0:Point n m) := by
  funext j
  have hj : eqIndex j < m+(2*n-m+1) := (finSumFinEquiv j).isLt
  unfold output
  split
  · rfl
  next h => rw [coeff_X_pow,ite_eq_right (by omega)];rfl

theorem dummy (hm : m ≤ n) (x : Point n m) {k : Vars n m} (hk : eqIndex k = 0) :
    ∃ v, fderiv ℂ (scalarSystem n m) x v = Pi.single k (-1) := by
  let b : Vars n m := .inr ⟨m,by omega⟩
  let v : Point n m := Pi.single b (-1)
  let y (t : ℂ) := x+t • v
  have hQ (t : ℂ) : first (y t) = first x := by
    ext i
    rw [first_coeff,first_coeff]
    unfold Auxiliary.P
    split
    · simp [y,v,b]
    split <;> simp
  have hP (t : ℂ) : second (diag K) (y t) = second (diag K) x := by
    ext i
    rw [second_coeff,second_coeff]
    unfold Auxiliary.S
    split
    · simp
    next hi =>
      split
      · simp [y,v,b,Fin.ext_iff,hi]
      split <;> simp
  have he (t : ℂ) : full 0 K (y t) = full 0 K x := by
    ext i
    rw [coeff_full,coeff_full,hQ,hP]
  let w : Point n m := Pi.single k (-1)
  have hh : scalarSystem n m ∘ y = fun t => scalarSystem n m x+t • w := by
    funext t j
    by_cases hj : eqIndex j = 0
    · have hjk : j = k := eqIndex_inj n m (hj.trans hk.symm)
      subst j
      simp [scalarSystem,system,hk,Auxiliary.A,show m < 2*n-m+1 by omega,y,v,b,w]
    have h' := congrArg (fun p : ℂ[X] => p.coeff (eqIndex j)) (he t)
    have h0 (i l : ℕ) : ((0:Kernel) i l).natDegree ≤ i+l := by simp
    have he' := full_coeff (p:=m) (b:=2*n-m+1) 0 K h0 (fun i l => (head i l).1)
    have hne : j ≠ k := fun e => hj (e ▸ hk)
    simpa only [Function.comp_apply,scalarSystem,system,ite_eq_right hj,Auxiliary.site,
      Pi.add_apply,Pi.smul_apply,w,Pi.single_eq_of_ne hne,smul_zero,add_zero,he'] using h'
  have hd (a d : Point n m) : HasDerivAt (fun t : ℂ => a+t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const d).const_add a
  have hf : DifferentiableAt ℂ (scalarSystem n m) (y 0) :=
    WeightedMap.differentiable_eval _ _
  have hd' := hf.hasFDerivAt.comp_hasDerivAt 0 (show HasDerivAt y v 0 from hd x v)
  rw [hh,show y 0 = x by simp [y]] at hd'
  exact ⟨v,hd'.unique (hd _ w)⟩

end XXZ.Step61.Site.XXX

end

/-! On every line of a two-sided eigenbasis, the projected
identity gives (5) and a right inverse for its Jacobian. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {E : FcExpr Symbol} {P : Vars n m → FcExpr Symbol}
    {x : Point n m} {l r : Word n → ℂ}

structure Center (n m : ℕ) (x : Point n m) (E : FcExpr Symbol)
    (P : Vars n m → FcExpr Symbol) (l r : Word n → ℂ) : Prop where
  hn : 0 < n
  hm : m ≤ n
  hs : Selector n m E
  hp : Reader P
  hl : l ᵥ* matrix E (0:Fin (2*n) → ℂ) = l
  hr : matrix E (0:Fin (2*n) → ℂ) *ᵥ r = r
  pair : l ⬝ᵥ r = 1
  left : ∀ j, l ᵥ* values P 0 j = x j • l
  right : ∀ j, values P 0 j *ᵥ r = x j • r

theorem sites_zero (n : ℕ) : sites (0:Fin (2*n) → ℂ) = X^(2*n) := by simp [sites]

theorem Center.system (h : Center n m x E P l r) (ha : Lifts n) :
    scalarSystem n m x = 0 := by
  obtain ⟨F,hF⟩ := system_expression n m
  have ht := (projected h.hn ha h.hm h.hs h.hp hF).self_of_nhds
  rw [hF]
  apply center_system _ _ h.hr _ h.right
  · intro j
    rw [ht,sites_zero,show output (X^(2*n)) j = 0 from congrFun (zero_output h.hm) j,
      zero_smul]
  intro he
  have hh := h.pair
  simp [he] at hh

theorem Center.full (h : Center n m x E P l r) (ha : Lifts n) :
    scalar x = 0 ∧ full 0 K x = X*X^(2*n) :=
  (target h.hm ⟨natDegree_X_pow _,monic_X_pow _⟩).mp
    ((h.system ha).trans (zero_output h.hm).symm)

theorem pure_coordinate (hm : m ≤ n) (k : Vars n m) (hk : eqIndex k ≠ 0)
    (z : ℂ) (j : Vars n m) :
    output (X^(2*n)-C z*X^(eqIndex k-1)) j =
      z*(Pi.single k (-1) : Point n m) j := by
  have hj : eqIndex j < m+(2*n-m+1) := (finSumFinEquiv j).isLt
  rw [output,Pi.single_apply]
  by_cases h : j = k
  · subst j
    rw [ite_eq_right hk,ite_eq_left rfl,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,
      ite_eq_right (by omega),ite_eq_left rfl]
    ring
  rw [ite_eq_right h,mul_zero]
  split
  · rfl
  next h' =>
    have hne := (eqIndex_inj n m).ne h
    rw [coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,ite_eq_right (by omega),
      ite_eq_right (by omega),sub_zero]

theorem Center.direction (h : Center n m x E P l r) (ha : Lifts n) (k : Vars n m) :
    ∃ v, fderiv ℂ (scalarSystem n m) x v = Pi.single k (-1) := by
  by_cases hk : eqIndex k = 0
  · exact dummy h.hm x hk
  have hmk := h.hm
  have hi : eqIndex k < m+(2*n-m+1) := (finSumFinEquiv k).isLt
  let i : Fin (2*n) := ⟨eqIndex k-1,by omega⟩
  obtain ⟨d,hd,ζ,hζ,θ,hθ,h0,hs,U,hu,hU,hc⟩ := XXX.direction n i
  obtain ⟨F,hF⟩ := system_expression n m
  have ht : Tendsto θ (𝓝 0) (𝓝 0) := by
    have hh : AnalyticAt ℂ θ 0 := AnalyticAt.pi (f:=fun j t => θ t j)
      (fun j => (hθ j).analytic _)
    simpa only [h0] using hh.continuousAt.tendsto
  rw [hF]
  have hcy : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, values P (θ (ζ*t)) j * U t = U t * values P (θ t) j := by
    filter_upwards [hc] with t hv j
    apply (P j).intertwine (A:=inputs n (θ (ζ*t))) (B:=inputs n (θ t))
    rintro (b|u)
    · simp [inputs,hs,mul_pow,hζ.pow_eq_one]
    exact hv _
  apply derivative_system (A:=fun t => values P (θ t)) (E:=fun t => matrix E (θ t))
    hd hζ hU hu (fun j => along hθ (P j) 0) hcy (along hθ E 0).continuousAt
    (by rw [h0];exact h.hl) (by rw [h0];exact h.hr) h.pair
    (by rw [h0];exact h.left) (by rw [h0];exact h.right)
  filter_upwards [ht.eventually (projected h.hn ha h.hm h.hs h.hp hF)] with t hj j
  rw [hj j,hs]
  exact congrArg (fun c : ℂ => c • matrix E (θ t)) (pure_coordinate h.hm k hk _ j)

theorem Center.simple (h : Center n m x E P l r) (ha : Lifts n) : Simple x := by
  choose v hv using h.direction ha
  let L := fderiv ℂ (scalarSystem n m) x
  have hs : Function.Surjective L := by
    intro y
    refine ⟨∑ j, (-y j) • v j,?_⟩
    unfold L
    simp only [map_sum,map_smul,hv]
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr hs

end XXZ.Step61.Site.XXX

end


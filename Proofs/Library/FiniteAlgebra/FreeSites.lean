import XXZ.PhaseThreeFreeProbe
import XXZ.FcSitesShifts
section
-- PhaseThreeFreeSitesInterpolation

/-! Step 60, free point §2. The even part of c(t) can be
changed freely. Use Lagrange interpolation at the 2n arguments
s=(±t_j−1)/2 with equal prescribed corrections for the two signs.
The degree bound and equality at the two signs are all that we
need. The resulting site polynomial is monic, and FcSitesShifts
assigns the actual rapidities, continuously at the centre only. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting
variable {n : ℕ}

def atZero (n : ℕ) (t : ℂ) := hpart t (prescribed (0 : FcSite n) t) (prescribed (0 : FcSite n) (-t))

theorem centre_cancel (v : Physical.Path) {r : ℂ} (h : v.Fixed r)
    (hr : r^(2*(2*n+1)) = 1) (hm : r^2 ≠ 1) : atZero n (v.T 0) = 0 := by
  have hd := sub_ne_zero.mpr hm.symm
  rw [atZero,v.zero_total]
  obtain ⟨ha,hb⟩ := (h.values hd n).self_of_nhds
  rw [pow_mul,pow_succ] at hr
  rw [Physical.Path.total,ha,hb]
  field_simp
  linear_combination -2*hr

def points (t : Fin n → ℂ) (i : Fin n × Bool) :=
  ((if i.2 then -t i.1 else t i.1) - 1)/2

def values (t : Fin n → ℂ) (i : Fin n × Bool) := -atZero n (t i.1) / 2^(2*n)

def changePoly (t : Fin n → ℂ) :=
  Lagrange.interpolate univ (points t) (values t)

def coordinates (t : Fin n → ℂ) (i : Index n) :=
  (changePoly t).coeff (finSumFinEquiv i).val

def shifts (t : Fin n → ℂ) := fcSiteShifts n (coordinates t)

theorem change_degree (t : Fin n → ℂ) (hi : Function.Injective (points t)) :
    (changePoly t).degree < ↑(2*n) := by
  simpa only [changePoly,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm] using
    degree_interpolate_lt (values t) (s := univ) hi.injOn

theorem sites_eq (t : Fin n → ℂ) (hi : Function.Injective (points t)) :
    fcSitePolynomial n (coordinates t) = X^(2*n)+changePoly t := by
  have hd := change_degree t hi
  have hm := (monic_X_pow (2*n)).add_of_left (show (changePoly t).degree < (X^(2*n)).degree
    by rw [degree_X_pow]; exact hd)
  have hn : (X^(2*n)+changePoly t).natDegree = n+n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact hd),natDegree_X_pow,two_mul]
  convert head_coeff hm hn using 1
  unfold fcSitePolynomial head
  congr 1
  funext j
  have hh : j.val ≠ 2*n := by omega
  simp only [Function.comp_apply,coordinates,Equiv.apply_symm_apply,coeff_add,coeff_X_pow,
    ite_eq_right hh,zero_add]

theorem site_eval (t : Fin n → ℂ) (hi : Function.Injective (points t)) (z : ℂ) :
    prescribed (shifts t) z = prescribed (0 : FcSite n) z +
      2^(2*n) * (changePoly t).eval ((z-1)/2) := by
  unfold prescribed shifts s
  rw [fcSiteShifts_prod,sites_eq t hi,eval_add,mul_add]
  simp

theorem cancel (t : Fin n → ℂ) (hi : Function.Injective (points t)) (j : Fin n) (hj : t j ≠ 0) :
    hpart (t j) (prescribed (shifts t) (t j)) (prescribed (shifts t) (-t j)) = 0 := by
  have hp (b : Bool) : 2^(2*n) * (changePoly t).eval (points t (j,b)) = -atZero n (t j) := by
    rw [changePoly,eval_interpolate_at_node _ hi.injOn (mem_univ _),values]
    exact mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  have h₁ : 2^(2*n) * (changePoly t).eval ((t j-1)/2) = -atZero n (t j) := hp false
  have h₂ : 2^(2*n) * (changePoly t).eval ((-t j-1)/2) = -atZero n (t j) := hp true
  rw [site_eval t hi,site_eval t hi,h₁,h₂,atZero,hpart,hpart]
  field_simp
  ring

end XXZ.Step60.Free.Sites
end
end
section
-- PhaseThreeFreeSitesAnalytic

/-! Step 60, free point §2. Only the symmetric coefficients
of the choice of sites are analytic. Ordered shifts are obtained
by taking roots and are only used continuously at the centre. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : E} {t : E → Fin n → ℂ}

theorem prod_at {ι : Type} (s : Finset ι) {g : E → ι → ℂ}
    (h : ∀ j ∈ s, AnalyticAt ℂ (fun u => g u j) x) :
    AnalyticAt ℂ (fun u => ∏ j ∈ s, g u j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact analyticAt_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sum_at {ι : Type} (s : Finset ι) {g : E → ι → ℂ}
    (h : ∀ j ∈ s, AnalyticAt ℂ (fun u => g u j) x) :
    AnalyticAt ℂ (fun u => ∑ j ∈ s, g u j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact analyticAt_const
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem atZero_analytic (n : ℕ) {z : E → ℂ} (h : AnalyticAt ℂ z x) (hz : z x ≠ 0) :
    AnalyticAt ℂ (fun u => atZero n (z u)) x := by
  have hh {v : E → ℂ} (hv : AnalyticAt ℂ v x) :
      AnalyticAt ℂ (fun u => prescribed (0 : FcSite n) (v u)) x := by
    simp only [prescribed,eval_prod,eval_sub,eval_X,eval_C]
    refine analyticAt_const.mul ?_
    apply prod_at
    exact fun _ _ => ((hv.sub analyticAt_const).div_const).sub analyticAt_const
  exact (((analyticAt_const.add h).mul (hh h.neg)).sub
    ((analyticAt_const.sub h).mul (hh h))).div (analyticAt_const.mul h) (mul_ne_zero two_ne_zero hz)

theorem change_analytic (ht : ∀ i, AnalyticAt ℂ (fun u => t u i) x)
    (hn : ∀ i, t x i ≠ 0) (hi : Function.Injective (points (t x)))
    {z : E → ℂ} (hz : AnalyticAt ℂ z x) :
    AnalyticAt ℂ (fun u => (changePoly (t u)).eval (z u)) x := by
  have ha (j) : AnalyticAt ℂ (fun u => points (t u) j) x := by
    rw [show (fun u => points (t u) j) =
      (fun u => ((if j.2 then -t u j.1 else t u j.1) - 1)/2) by rfl]
    by_cases h : j.2
    · simp only [h,ite_true]
      exact ((ht _).neg.sub analyticAt_const).div_const
    simp only [h]
    exact ((ht _).sub analyticAt_const).div_const
  simp only [changePoly,interpolate_apply,eval_finsetSum,eval_mul,eval_C,Lagrange.basis,
    basisDivisor,eval_prod,eval_sub,eval_X]
  apply sum_at
  intro i _
  refine (show AnalyticAt ℂ (fun u => values (t u) i) x from
    (atZero_analytic n (ht _) (hn _)).neg.div_const).mul ?_
  apply prod_at
  intro j hj
  exact (((ha i).sub (ha j)).inv (sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm))).mul
    (hz.sub (ha j))

theorem change_bound (t : Fin n → ℂ) : (changePoly t).natDegree ≤ 2*n := by
  unfold changePoly
  rw [interpolate_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Lagrange.basis]
  have hb : ∀ i j, (basisDivisor (points t i) (points t j)).natDegree ≤ 1 := by
    intro i j
    rw [basisDivisor]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  apply (natDegree_prod_le _ _).trans
  exact (sum_le_sum fun j _ => hb i j).trans (by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,Nat.mul_comm] using
      (card_le_card (erase_subset i univ)))

theorem coordinates_analytic (ht : ∀ i, AnalyticAt ℂ (fun u => t u i) x)
    (hn : ∀ i, t x i ≠ 0) (hi : Function.Injective (points (t x))) (i : Index n) :
    AnalyticAt ℂ (fun u => coordinates (t u) i) x := by
  let a (j : Fin (2*n+1)) := (j.val : ℂ)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)
  have hp (u) : changePoly (t u) =
      Lagrange.interpolate univ a (fun j => (changePoly (t u)).eval (a j)) := by
    apply Lagrange.eq_interpolate ha.injOn
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (change_bound (t u))
  have hs (u) : coordinates (t u) i = ∑ j, (changePoly (t u)).eval (a j) *
      (Lagrange.basis univ a j).coeff (finSumFinEquiv i).val := by
    rw [coordinates]
    conv_lhs => rw [hp u]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [hs]
  apply sum_at
  exact fun _ _ => (change_analytic ht hn hi analyticAt_const).mul analyticAt_const

theorem shifts_zero {w : Fin n → ℂ} (h : ∀ j, atZero n (w j) = 0) : shifts w = 0 := by
  have he : values w = 0 := by ext i; simp [values,h]
  have hc : coordinates w = 0 := by ext i; simp [coordinates,changePoly,he]
  rw [shifts,hc,fcSiteShifts_zero]

theorem shifts_continuous (ht : ∀ i, AnalyticAt ℂ (fun u => t u i) x)
    (hn : ∀ i, t x i ≠ 0) (hi : Function.Injective (points (t x)))
    (h : ∀ j, atZero n (t x j) = 0) :
    ContinuousAt (fun u => shifts (t u)) x := by
  have he : values (t x) = 0 := by ext i; simp [values,h]
  have hc : coordinates (t x) = 0 := by ext i; simp [coordinates,changePoly,he]
  have hh : ContinuousAt (fun u => coordinates (t u)) x :=
    (AnalyticAt.pi (coordinates_analytic ht hn hi)).continuousAt
  have hh' : Tendsto (fun u => coordinates (t u)) (𝓝 x) (𝓝 0) := hc ▸ hh.tendsto
  change Tendsto _ (𝓝 x) (𝓝 (shifts (t x)))
  rw [shifts_zero h]
  exact (fcSiteShifts_tendsto n).comp hh'

end XXZ.Step60.Free.Sites
end
end
section
-- PhaseThreeFreeSitesScalar

/-! Step 60, free point §§2–3. Analyticity of the scalar
numerators and their X derivatives follows from the
coefficients of the site polynomial alone. -/
noncomputable section
open Polynomial Filter Complex
open scoped Topology
namespace XXZ.Step60.Free.Sites
open Step37 Step37.FcWronskian Lifting Fusion Physical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : E} {t : E → Fin n → ℂ}

theorem analytic_site {v : E → ℂ} (hv : AnalyticAt ℂ v x)
    (hc : ∀ i, AnalyticAt ℂ (fun u => coordinates (t u) i) x) :
    AnalyticAt ℂ (fun u => sitePower (shifts (t u)) (v u)) x := by
  have he (u) : sitePower (shifts (t u)) (v u) =
      (fcSitePolynomial n (coordinates (t u))).eval (s (v u)) := by
    rw [←fcSiteShifts_prod]
    simp only [sitePower,shifts,s,eval_prod,eval_sub,eval_X,eval_C]
  simp only [he]
  exact analytic_input _ _ (d := fun u => coordinates (t u) ∘ finSumFinEquiv.symm)
    (fun i => hc _) ((analyticAt_sinh.comp hv).pow 2)

theorem analytic_partial {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (x,0)) :
    AnalyticAt ℂ (fun u => deriv (fun z : ℂ => f (u,z)) 0) x := by
  have ha : AnalyticAt ℂ (fun u : E => (u,(0:ℂ))) x := analyticAt_id.prod analyticAt_const
  have hD : AnalyticAt ℂ (fun u => fderiv ℂ f (u,0) ((0:E),(1:ℂ))) x :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0:E),(1:ℂ))).analyticAt _).comp
      (hf.fderiv.comp (f := fun u : E => (u,(0:ℂ))) ha)
  apply hD.congr
  filter_upwards [ha.continuousAt.tendsto.eventually hf.eventually_analyticAt] with u hu
  have hp : HasDerivAt (fun z : ℂ => (u,z)) ((0:E),(1:ℂ)) 0 :=
    (hasDerivAt_const (0:ℂ) u).prodMk (hasDerivAt_id' 0)
  exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun z : ℂ => (u,z)) 0 hp).deriv.symm


theorem analytic_pair_site {v : E × ℂ → ℂ} (hv : AnalyticAt ℂ v (x,0))
    (hc : ∀ i, AnalyticAt ℂ (fun r : E × ℂ => coordinates (t r.1) i) (x,0)) :
    AnalyticAt ℂ (fun r : E × ℂ => sitePower (shifts (t r.1)) (v r)) (x,0) := by
  have he (r : E × ℂ) : sitePower (shifts (t r.1)) (v r) =
      (fcSitePolynomial n (coordinates (t r.1))).eval (s (v r)) := by
    rw [←fcSiteShifts_prod]
    simp only [sitePower,shifts,s,eval_prod,eval_sub,eval_X,eval_C]
  simp only [he]
  unfold fcSitePolynomial s
  refine analytic_input (n+n) 1 (d := fun r : E × ℂ => coordinates (t r.1) ∘ finSumFinEquiv.symm)
    (v := fun r => sinh (v r)^2) ?_ ((analyticAt_sinh.comp hv).pow 2)
  intro i
  simp only [Function.comp_apply]
  exact hc _

theorem factor_at (n : ℕ) {v : E → Physical.Path}
    (hη : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).η r.2) (x,0))
    (hu : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).u r.2) (x,0)) :
    AnalyticAt ℂ (fun r : E × ℂ => (v r.1).factor n r.2) (x,0) := by
  have hs : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).scale n r.2) (x,0) :=
    ((analyticAt_sinh.comp hη).div (analyticAt_sinh.comp (hu.add hη)) (v x).nu).pow (2*(2*n))
  have hn : AnalyticAt ℂ (fun r : E × ℂ =>
      normDen n ((v r.1).η r.2) ((v r.1).u r.2)) (x,0) :=
    (analyticAt_sinh.comp (((analyticAt_const (v := (2:ℂ))).mul hu).add hη)).mul
      ((analyticAt_sinh.comp hη).pow (2*(2*n)))
  have hf : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).factor n r.2) (x,0) := hs.div hn ((v x).den_ne n)
  exact hf

theorem analytic_fst {f : E → ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun r : E × ℂ => f r.1) (x,0) :=
  AnalyticAt.fun_comp_of_eq (g := f) (f := Prod.fst) hf analyticAt_fst rfl

theorem coordinates_fst (hc : ∀ i, AnalyticAt ℂ (fun u => coordinates (t u) i) x)
    (i : Index n) : AnalyticAt ℂ (fun r : E × ℂ => coordinates (t r.1) i) (x,0) :=
  analytic_fst (f := fun u => coordinates (t u) i) (hc i)

private theorem first_at {v : E → Physical.Path}
    (hη : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).η r.2) (x,0))
    (hu : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).u r.2) (x,0))
    (hc : ∀ i, AnalyticAt ℂ (fun r : E × ℂ => coordinates (t r.1) i) (x,0)) :
    AnalyticAt ℂ (fun r : E × ℂ => (v r.1).A (shifts (t r.1)) r.2) (x,0) := by
  unfold Physical.Path.A numeratorA
  have hs := analytic_pair_site (t := t) (hu.add hη) hc
  exact (factor_at n hη hu).mul ((((analyticAt_const (v := (2:ℂ))).mul
    (analyticAt_sinh.comp (hu.add hη))).mul (analyticAt_cosh.comp hu)).mul hs)

private theorem second_at {v : E → Physical.Path}
    (hη : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).η r.2) (x,0))
    (hu : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).u r.2) (x,0))
    (hc : ∀ i, AnalyticAt ℂ (fun r : E × ℂ => coordinates (t r.1) i) (x,0)) :
    AnalyticAt ℂ (fun r : E × ℂ => (v r.1).D (shifts (t r.1)) r.2) (x,0) := by
  unfold Physical.Path.D numeratorD
  have hs := analytic_pair_site (t := t) hu hc
  exact (factor_at n hη hu).mul ((((analyticAt_const (v := (2:ℂ))).mul
    (analyticAt_sinh.comp hu)).mul (analyticAt_cosh.comp (hu.add hη))).mul hs)

theorem parts_at {v : E → Physical.Path}
    (hη : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).η r.2) (x,0))
    (hu : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).u r.2) (x,0))
    (hc : ∀ i, AnalyticAt ℂ (fun u => coordinates (t u) i) x) :
    AnalyticAt ℂ (fun r : E × ℂ => (v r.1).A (shifts (t r.1)) r.2) (x,0) ∧
    AnalyticAt ℂ (fun r : E × ℂ => (v r.1).D (shifts (t r.1)) r.2) (x,0) := by
  exact ⟨first_at hη hu (coordinates_fst hc),second_at hη hu (coordinates_fst hc)⟩

theorem scalar_analytic {v : E → Physical.Path}
    (hη : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).η r.2) (x,0))
    (hu : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).u r.2) (x,0))
    (hc : ∀ i, AnalyticAt ℂ (fun u => coordinates (t u) i) x) :
    AnalyticAt ℂ (fun u => (v u).T 0) x ∧
    AnalyticAt ℂ (fun u => (v u).V 0) x ∧
    AnalyticAt ℂ (fun u => (v u).A (shifts (t u)) 0) x ∧
    AnalyticAt ℂ (fun u => deriv ((v u).total (shifts (t u))) 0) x := by
  have ha : AnalyticAt ℂ (fun u : E => (u,(0:ℂ))) x := analyticAt_id.prod analyticAt_const
  have hT : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).T r.2) (x,0) :=
    analyticAt_cosh.comp ((analyticAt_const (v := (2:ℂ))).mul hu)
  have hV : AnalyticAt ℂ (fun r : E × ℂ => (v r.1).V r.2) (x,0) :=
    analyticAt_cosh.comp (((analyticAt_const (v := (2:ℂ))).mul hu).add hη)
  obtain ⟨hA,hD⟩ := parts_at hη hu hc
  have comp0 {f : E × ℂ → ℂ} (h : AnalyticAt ℂ f (x,0)) :
      AnalyticAt ℂ (fun u => f (u,0)) x := h.comp (f := fun u : E => (u,(0:ℂ))) ha
  refine ⟨comp0 hT,comp0 hV,comp0 hA,?_⟩
  exact analytic_partial (f := fun r => (v r.1).total (shifts (t r.1)) r.2) (hA.add hD)

end XXZ.Step60.Free.Sites
end
end

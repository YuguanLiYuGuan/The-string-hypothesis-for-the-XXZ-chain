import StringsIX.ImpThermal

/-! All mixed coefficients of the scalar trace at dimension one.
Each variable occurs in one factor only. At β = 0 the mixed
derivative in all n variables is the nth power of the first
derivative of that factor. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {W : Q.Weights} {n : ℕ} {z : ℝ} {y : ℂ}

theorem single_factor (W : Q.Weights) (y : ℂ) (t : ℂ) :
    pair W y t / gFactor W 1 y = B₁ W y (2*W.s W.η*t) := by
  simp only [pair,gFactor,B₁,phi,Nat.cast_one,one_mul]
  rw [show (W.η+W.s W.η*t-y)/2 = (-y-W.η)/2+W.η+2*W.s W.η*t/4 by ring,
    show (-(W.η+W.s W.η*t)-y)/2 = (-y-W.η)/2-2*W.s W.η*t/4 by ring]

theorem pair_analytic (W : Q.Weights) (y t : ℂ) : AnalyticAt ℂ (pair W y) t := by
  have h : AnalyticAt ℂ (fun x => W.η+W.s W.η*x) t :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact ((phi_analytic W _).comp (f:=fun x => (W.η+W.s W.η*x)-y)
    (h.sub analyticAt_const)).mul
    ((phi_analytic W _).comp (f:=fun x => -(W.η+W.s W.η*x)-y) (h.neg.sub analyticAt_const))

theorem pair_derivative (hy : Good W 1 y) :
    deriv (pair W y) 0 / gFactor W 1 y = site (phi W) W.η (W.s W.η) y := by
  have hl := (pair_analytic W y 0).differentiableAt.hasDerivAt.div_const (gFactor W 1 y)
  have hs : HasDerivAt (fun t : ℂ => 2*W.s W.η*t) (2*W.s W.η) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul (2*W.s W.η)
  have h₁ : DifferentiableAt ℂ (B₁ W y) (2*W.s W.η*0) := by
    simpa using Perturb.differentiable W y
  have hr := h₁.hasDerivAt.comp (0:ℂ) hs
  have he := hl.unique (hr.congr_of_eventuallyEq
    (Eventually.of_forall fun t => single_factor W y t))
  rw [he,mul_zero,mul_comm,B₁_derivative hy]

namespace Jets
variable {f : ℂ → ℂ}

def term (f : ℂ → ℂ) (S : Finset (Fin n)) (i : Fin n) (x : Variables n) :=
  if i ∈ S then deriv f (x i) else f (x i)

theorem step (hf : ∀ y, AnalyticAt ℂ f y) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∉ S) (x : Variables n)
    (hd : DifferentiableAt ℂ (fun b => ∏ j, term f S j b) x) :
    partialAt (direction i) (fun b => ∏ j, term f S j b) x =
      ∏ j, term f (insert i S) j x := by
  let K := ∏ j ∈ univ.erase i, term f S j x
  let g := fun t : ℂ => x + t • direction i
  have hg : HasDerivAt g (direction i) 0 := by
    simpa [g] using ((hasDerivAt_id' (0:ℂ)).smul_const (direction i)).const_add x
  have hg₀ : g 0 = x := by simp [g]
  have he (t : ℂ) : (∏ j, term f S j (g t)) = f (x i+t) * K := by
    rw [←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [term,hi,g,direction]
    apply prod_congr rfl
    intro j hj
    simp [term,g,direction,(mem_erase.mp hj).1]
  have h₁ : HasDerivAt (fun t : ℂ => f (x i+t)*K) (deriv f (x i)*K) 0 := by
    have h₀ : HasDerivAt (fun t : ℂ => x i+t) 1 0 := (hasDerivAt_id' _).const_add _
    simpa using (((hf (x i+0)).differentiableAt.hasDerivAt.comp (0:ℂ) h₀).mul_const K)
  have hd' : DifferentiableAt ℂ (fun b => ∏ j, term f S j b) (g 0) := by rwa [hg₀]
  have h₂ := hd'.hasFDerivAt.comp_hasDerivAt (0:ℂ) hg
  have r := h₂.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall he))
  rw [hg₀] at r
  rw [partialAt,r,←mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [term]
  apply prod_congr rfl
  intro j hj
  simp [term,(mem_erase.mp hj).1]

theorem separated_product (hf : ∀ y, AnalyticAt ℂ f y) (S : Finset (Fin n)) :
    mixed direction S (fun b => ∏ j, f (b j)) = fun x => ∏ j, term f S j x := by
  induction S using Finset.induction_on_min with
  | empty => simp [empty,term]
  | insert i S hi ih =>
    rw [insert_min direction hi,ih]
    funext x
    apply step hf S (fun hm => (hi i hm).false) x
    rw [←ih]
    apply (analytic _ _ _).differentiableAt
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    exact (hf (x j)).comp (f:=fun b : Variables n => b j) (x:=x)
      ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) j).analyticAt _)

theorem full_product (hf : ∀ y, AnalyticAt ℂ f y) :
    mixed direction (univ : Finset (Fin n)) (fun b => ∏ j, f (b j)) 0 = deriv f 0 ^ n := by
  rw [separated_product hf]
  simp [term]
end Jets

theorem Branch.full_one (A : Branch W z n) (hy : Good W 1 y) :
    A.coeff 1 y univ / (gFactor W 1 y)^n = site (phi W) W.η (W.s W.η) y ^ n := by
  have he := (Jets.congr direction (A.one y) univ).self_of_nhds
  rw [Branch.coeff,he,Jets.full_product (pair_analytic W y),←div_pow,pair_derivative hy]

theorem exp_iterated (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ => exp (u*c)) = fun u : ℝ => c^k * exp (u*c) := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext u
    rw [((real_exp_deriv c u).const_mul (c^k)).deriv,pow_succ]
    ring

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.single_factor
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.pair_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.pair_derivative
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.step
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.separated_product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.full_product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.full_one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.exp_iterated
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end

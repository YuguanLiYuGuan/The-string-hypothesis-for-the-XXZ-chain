import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-! Differentiation in the thermal shifts. Each variable indexed by a
subset is differentiated once, in a fixed order. The product rule
agrees with multiplication modulo the squares of the variables.
This works for analytic germs at zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
namespace Jets
variable {ι E : Type} [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : ι → E) {f g : E → ℂ} {x : E}

def partialAt (v : E) (f : E → ℂ) (x : E) := fderiv ℂ f x v

def mixed (S : Finset ι) (f : E → ℂ) :=
  (S.sort (· ≤ ·)).foldr (fun i => partialAt (e i)) f

theorem empty (f : E → ℂ) : mixed e ∅ f = f := by simp [mixed]

theorem insert_min {i : ι} {S : Finset ι} (hi : ∀ j ∈ S, i < j) (f : E → ℂ) :
    mixed e (insert i S) f = partialAt (e i) (mixed e S f) := by
  unfold mixed
  rw [sort_insert (· ≤ ·) (fun j hj => (hi j hj).le) (fun hm => (hi i hm).false)]
  rfl

omit [LinearOrder ι] in
theorem partial_analytic (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (partialAt v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

theorem analytic (hf : AnalyticAt ℂ f x) (S : Finset ι) :
    AnalyticAt ℂ (mixed e S f) x := by
  induction S using Finset.induction_on_min with
  | empty => rwa [empty]
  | insert i S hi ih => rw [insert_min e hi];exact partial_analytic ih _

theorem congr (he : f =ᶠ[𝓝 x] g) (S : Finset ι) :
    mixed e S f =ᶠ[𝓝 x] mixed e S g := by
  induction S using Finset.induction_on_min with
  | empty => rwa [empty,empty]
  | insert i S hi ih =>
    rw [insert_min e hi,insert_min e hi]
    exact ih.fderiv (𝕜:=ℂ) |>.mono fun _ h => congrArg (fun L : E →L[ℂ] ℂ => L (e i)) h

theorem add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (S : Finset ι) :
    mixed e S (f+g) x = mixed e S f x + mixed e S g x := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => simp [empty]
  | insert i S hi ih =>
    have he : mixed e S (f+g) =ᶠ[𝓝 x] (mixed e S f + mixed e S g) := by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y hy hy'
      exact ih hy hy'
    rw [insert_min e hi,insert_min e hi,insert_min e hi,partialAt,partialAt,partialAt,
      he.fderiv_eq (𝕜:=ℂ),fderiv_add (analytic e hf S).differentiableAt
        (analytic e hg S).differentiableAt]
    rfl

theorem mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (S : Finset ι) :
    mixed e S (f*g) x =
      ∑ U ∈ S.powerset, mixed e U f x * mixed e (S \ U) g x := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => simp [empty]
  | insert i S hi ih =>
    have hn : i ∉ S := fun hm => (hi i hm).false
    have he : mixed e S (f*g) =ᶠ[𝓝 x]
        ∑ U ∈ S.powerset, mixed e U f * mixed e (S \ U) g := by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y hy hy'
      simpa only [Finset.sum_apply,Pi.mul_apply] using ih hy hy'
    have hd (U : Finset ι) (_ : U ∈ S.powerset) :
        DifferentiableAt ℂ (mixed e U f * mixed e (S \ U) g) x :=
      ((analytic e hf U).mul (analytic e hg _)).differentiableAt
    rw [insert_min e hi,partialAt,he.fderiv_eq (𝕜:=ℂ),fderiv_sum hd,
      _root_.sum_apply,sum_powerset_insert hn,←sum_add_distrib]
    apply sum_congr rfl
    intro U hU
    have hu := mem_powerset.mp hU
    have h₁ : insert i S \ U = insert i (S \ U) := by
      ext j
      by_cases h : j=i
      · subst j;simp [show i ∉ U from fun hh => hn (hu hh)]
      simp [h]
    have h₂ : insert i S \ insert i U = S \ U := by
      ext j
      by_cases h : j=i
      · subst j;simp [hn]
      simp [h]
    rw [h₁,h₂,insert_min e (S:=U) (i:=i) (fun j hj => hi j (hu hj)),
      insert_min e (S:=S \ U) (i:=i) (fun j hj => hi j (mem_sdiff.mp hj).1),
      fderiv_mul (analytic e hf U).differentiableAt (analytic e hg _).differentiableAt]
    simp only [partialAt,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring

theorem three {a b c d : E → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (hc : AnalyticAt ℂ c x)
    (hd : AnalyticAt ℂ d x) (he : f*g =ᶠ[𝓝 x] a*b+c*d) (S : Finset ι) :
    (∑ U ∈ S.powerset, mixed e U f x * mixed e (S \ U) g x) =
    (∑ U ∈ S.powerset, mixed e U a x * mixed e (S \ U) b x) +
    (∑ U ∈ S.powerset, mixed e U c x * mixed e (S \ U) d x) := by
  rw [←mul e hf hg,←mul e ha hb,←mul e hc hd,←add e (ha.mul hb) (hc.mul hd)]
  exact (congr e he S).self_of_nhds

theorem restrict (F : E × ℂ → ℂ) (y : ℂ) (h : AnalyticAt ℂ F (x,y)) (S : Finset ι) :
    mixed e S (fun u => F (u,y)) x =
      mixed (fun i => (e i,(0:ℂ))) S F (x,y) := by
  let p := fun i => (e i,(0:ℂ))
  have hd (u : E) : HasFDerivAt (fun w => (w,y)) ((ContinuousLinearMap.id ℂ E).prod
      (0:E →L[ℂ] ℂ)) u :=
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const y u)
  induction S using Finset.induction_on_min generalizing x with
  | empty => rw [empty,empty]
  | insert i S hi ih =>
    have he : mixed e S (fun u => F (u,y)) =ᶠ[𝓝 x] mixed p S F ∘ (fun w => (w,y)) := by
      filter_upwards [(hd x).continuousAt.tendsto.eventually h.eventually_analyticAt] with z hz
      exact ih hz
    rw [insert_min e hi,insert_min p hi,partialAt,partialAt,he.fderiv_eq (𝕜:=ℂ),
      fderiv_comp x (analytic p h S).differentiableAt (hd _).differentiableAt,(hd _).fderiv]
    rfl

theorem continuous (F : E × ℂ → ℂ) (h : ∀ y, AnalyticAt ℂ F (x,y)) (S : Finset ι) :
    Continuous fun y => mixed e S (fun u => F (u,y)) x := by
  simp_rw [fun y => restrict e F y (h y) S]
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (analytic _ (h y) S).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
end Jets

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.congr
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.add
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.three
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.restrict
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Jets.continuous
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end

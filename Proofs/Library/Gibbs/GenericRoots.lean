import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! Lemma 2.1. Use coordinates zᵢ = vᵢ - θᵢ.  A and D contain all
factors other than sinh(zᵢ ± η/2).  This separates the Jacobian at
η = 0 from the pairwise scattering factors.
The implicit function theorem is Mathlib's ImplicitContDiff,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0).
Compare XXZ.PhaseThreeChartIFT and XXZ.Paper93BSAImplicit. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace XXZ.AnnalsGibbs.Q.Generic

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [Fintype I]

structure System (X I : Type) where
  η : X → ℂ
  A : I → X × (I → ℂ) → ℂ
  D : I → X × (I → ℂ) → ℂ

def System.res (F : System X I) (p : X × (I → ℂ)) (i : I) : ℂ :=
  F.A i p * Complex.sinh (p.2 i + F.η p.1 / 2) -
  F.D i p * Complex.sinh (p.2 i - F.η p.1 / 2)

structure Regular (F : System X I) (x : X) : Prop where
  zero : F.η x = 0
  analytic : AnalyticAt ℂ F.η x
  left : ∀ i, AnalyticAt ℂ (F.A i) (x,0)
  right : ∀ i, AnalyticAt ℂ (F.D i) (x,0)
  first : ∀ i, F.A i (x,0) ≠ 0
  second : ∀ i, F.D i (x,0) ≠ 0
  distinct : ∀ i, F.A i (x,0) ≠ F.D i (x,0)

variable {F : System X I} {x : X}

theorem Regular.analytic_res (h : Regular F x) : AnalyticAt ℂ F.res (x,0) := by
  apply analyticAt_pi_iff.mpr
  intro i
  have hz : AnalyticAt ℂ (fun p : X × (I → ℂ) => p.2 i) (x,0) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).analyticAt _ |>.comp analyticAt_snd
  have he : AnalyticAt ℂ (fun p : X × (I → ℂ) => F.η p.1 / 2) (x,0) :=
    (h.analytic.comp analyticAt_fst).div analyticAt_const two_ne_zero
  exact ((h.left i).mul (Complex.analyticAt_sinh.comp (hz.add he))).sub
    ((h.right i).mul (Complex.analyticAt_sinh.comp (hz.sub he)))

theorem Regular.jacobian (h : Regular F x) (v : I → ℂ) (i : I) :
    fderiv ℂ F.res (x,0) (0,v) i = (F.A i (x,0) - F.D i (x,0)) * v i := by
  let p := fun t : ℂ => (x,t • v)
  have hp : HasDerivAt p (0,v) 0 :=
    (hasDerivAt_const (0:ℂ) x).prodMk (by simpa using (hasDerivAt_id' (0:ℂ)).smul_const v)
  have hz : p 0 = (x,0) := by simp [p]
  have hd := h.analytic_res.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz.symm
  have hd' := (hasDerivAt_pi.mp hd) i
  have ha := (h.left i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz.symm
  have hb := (h.right i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz.symm
  have hs : HasDerivAt (fun t : ℂ => Complex.sinh (t * v i)) (v i) 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_sinh (0 * v i)).comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).mul_const (v i))
  apply hd'.unique
  simpa [Function.comp_def,System.res,p,h.zero,sub_mul] using! (ha.mul hs).sub (hb.mul hs)

theorem Regular.invertible (h : Regular F x) :
    (fderiv ℂ F.res (x,0) ∘L ContinuousLinearMap.inr ℂ X (I → ℂ)).IsInvertible := by
  let D := fderiv ℂ F.res (x,0) ∘L ContinuousLinearMap.inr ℂ X (I → ℂ)
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    funext i
    apply (mul_eq_zero.mp ((h.jacobian v i).symm.trans (congrFun hv i))).resolve_left
    exact sub_ne_zero.mpr (h.distinct i)
  have hb : Function.Bijective D.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

def Allowed (F : System X I) (p : X × (I → ℂ)) : Prop :=
  F.res p = 0 ∧ ∀ i, p.2 i ≠ F.η p.1 / 2 ∧ p.2 i ≠ -(F.η p.1 / 2)

variable [CompleteSpace X]

theorem Regular.branch (h : Regular F x) :
    ∃ z : X → I → ℂ, z x = 0 ∧ AnalyticAt ℂ z x ∧
      ∀ᶠ t in 𝓝 x, F.res (t,z t) = 0 ∧
        (Complex.sinh (F.η t) ≠ 0 → Allowed F (t,z t)) := by
  have hd : ContDiffAt ℂ ω F.res (x,0) := h.analytic_res.contDiffAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  let z := hd.implicitFunction hw h.invertible
  have hz : z x = 0 := hd.implicitFunction_apply_self hw h.invertible
  have ha : AnalyticAt ℂ z x := (hd.contDiffAt_implicitFunction hw h.invertible).analyticAt
  have ht : Tendsto (fun t => (t,z t)) (𝓝 x) (𝓝 (x,0)) := by
    simpa only [hz,id_eq] using (continuousAt_id.prodMk ha.continuousAt).tendsto
  have hc : ∀ᶠ p in 𝓝 (x,(0 : I → ℂ)), ∀ i, F.A i p ≠ 0 ∧ F.D i p ≠ 0 :=
    eventually_all.mpr fun i => ((h.left i).continuousAt.eventually_ne (h.first i)).and
      ((h.right i).continuousAt.eventually_ne (h.second i))
  refine ⟨z,hz,ha,?_⟩
  filter_upwards [hd.eventually_apply_implicitFunction hw h.invertible,ht.eventually hc]
    with t he hc'
  have heq : F.res (t,z t) = 0 := he.trans (by ext i; simp [System.res,h.zero])
  refine ⟨heq,fun hn => ⟨heq,fun i => ?_⟩⟩
  have hh := congrFun heq i
  change F.A i (t,z t) * Complex.sinh (z t i + F.η t / 2) -
    F.D i (t,z t) * Complex.sinh (z t i - F.η t / 2) = 0 at hh
  constructor
  · intro hi
    dsimp only at hi
    rw [hi,sub_self,Complex.sinh_zero,mul_zero,sub_zero,add_halves] at hh
    exact mul_ne_zero (hc' i).1 hn hh
  · intro hi
    dsimp only at hi
    rw [hi,neg_add_cancel,Complex.sinh_zero,mul_zero,zero_sub,neg_eq_zero,
      show -(F.η t / 2) - F.η t / 2 = -(F.η t) by ring,Complex.sinh_neg] at hh
    exact mul_ne_zero (hc' i).2 (neg_ne_zero.mpr hn) hh

#print axioms Regular.analytic_res
#print axioms Regular.jacobian
#print axioms Regular.invertible
#print axioms Regular.branch
end XXZ.AnnalsGibbs.Q.Generic

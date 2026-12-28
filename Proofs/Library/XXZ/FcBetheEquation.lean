import XXZ.FcWronskianArguments
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Analytic.Constructions

/-! Free-end Bethe equations, finite transfer algebra section of v3.
The site polynomial is the output of (F). No transfer eigenvalue is assumed. -/

noncomputable section
open Polynomial Complex
open scoped Topology
namespace XXZ.Step37.FcWronskian

def betheA (n : ℕ) (x : Index n → ℂ) (η u : ℂ) : ℂ :=
  2 * sinh (u+η) * cosh u * (site n (cosh η) x).eval (s (u+η)) /
    (sinh (2*u+η) * sinh η ^ (2*(2*n)))

def betheD (n : ℕ) (x : Index n → ℂ) (η u : ℂ) : ℂ :=
  betheA n x η (-u-η)

def betheNumerator (n : ℕ) (x : Index n → ℂ) (η u : ℂ) : ℂ :=
  betheA n x η u * (Q n x).eval (s (u-η/2)) +
    betheD n x η u * (Q n x).eval (s (u+3*η/2))

def betheDenominator (n : ℕ) (x : Index n → ℂ) (η u : ℂ) : ℂ :=
  (Q n x).eval (s (u+η/2))

theorem betheD_eq (n : ℕ) (x : Index n → ℂ) (η u : ℂ) :
    betheD n x η u = 2 * sinh u * cosh (u+η) * (site n (cosh η) x).eval (s u) /
    (sinh (2*u+η) * sinh η ^ (2*(2*n))) := by
  rw [betheD, betheA, show -u-η+η = -u by ring,
    show 2*(-u-η)+η = -(2*u+η) by ring, show -u-η = -(u+η) by ring]
  simp only [s, sinh_neg, cosh_neg, neg_sq, mul_neg, neg_mul, neg_div_neg_eq]

theorem s_sub (v w : ℂ) : s v - s w = sinh (v-w) * sinh (v+w) := by
  rw [s, s, sinh_sub, sinh_add]
  linear_combination
    sinh w^2 * (cosh_sq_sub_sinh_sq v) - sinh v^2 * (cosh_sq_sub_sinh_sq w)

private theorem cancel_coeff (a b c d H Z P M r t w : ℂ)
    (hH : H ≠ 0) (hZ : Z ≠ 0) (hP : P ≠ 0) (hM : M ≠ 0)
    (hp : P = 2*a*b) (hm : M = 2*c*d) :
    2*a*d * (-(b^2*w*r)/(H*P)) / Z * t + 2*c*b * ((d^2*w*t)/(H*M)) / Z * r = 0 := by
  field_simp
  rw [hp, hm]
  ring

/-- The two shifted evaluations of (F) cancel in the numerator at any
regular root. No assumption on the derivative of Q is needed yet. -/
theorem betheEquation (n : ℕ) (x : Index n → ℂ) (v η : ℂ)
    (hQ : (Q n x).eval (s v) = 0) (hη : sinh η ≠ 0) (hv : sinh (2*v) ≠ 0)
    (hp : sinh (2*v+η) ≠ 0) (hm : sinh (2*v-η) ≠ 0) :
    betheNumerator n x η (v-η/2) = 0 := by
  have sp : s (v+η) - s v = sinh η * sinh (2*v+η) := by
    rw [s_sub, show v+η-v = η by ring, show v+η+v = 2*v+η by ring]
  have sm : s v - s (v-η) = sinh η * sinh (2*v-η) := by
    rw [s_sub, show v-(v-η) = η by ring, show v+(v-η) = 2*v-η by ring]
  have np : s (v+η) ≠ s v := sub_ne_zero.mp (sp ▸ mul_ne_zero hη hp)
  have nm : s v ≠ s (v-η) := sub_ne_zero.mp (sm ▸ mul_ne_zero hη hm)
  have hc (w : ℂ) : 1 + s w = cosh w ^ 2 := by rw [s, cosh_sq, add_comm]
  rw [betheNumerator, betheA, betheD_eq, show v-η/2+η = v+η/2 by ring,
    show 2*(v-η/2)+η = 2*v by ring, show v-η/2-η/2 = v-η by ring,
    show v-η/2+3*η/2 = v+η by ring, site_plus n x v η hQ np,
    site_minus n x v η hQ nm, sp, sm, hc, hc]
  apply cancel_coeff _ _ _ _ _ _ _ _ _ _ _ hη (mul_ne_zero hv (pow_ne_zero _ hη)) hp hm
  · rw [show 2*v+η = 2*(v+η/2) by ring, sinh_two_mul]
  · rw [show 2*v-η = 2*(v-η/2) by ring, sinh_two_mul]

private theorem poly_analytic (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using! hp.add hq
  | monomial m a => simp only [eval_monomial]; fun_prop

private theorem numerator_analytic (n : ℕ) (x : Index n → ℂ) (u η : ℂ)
    (hη : sinh η ≠ 0) (hu : sinh (2*u+η) ≠ 0) :
    AnalyticAt ℂ (betheNumerator n x η) u := by
  have hn : sinh (2*u+η) * sinh η ^ (2*(2*n)) ≠ 0 :=
    mul_ne_zero hu (pow_ne_zero _ hη)
  have ht (p : ℂ[X]) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f u) :
      AnalyticAt ℂ (fun w => p.eval (s (f w))) u :=
    (poly_analytic p _).comp ((analyticAt_sinh.comp hf).pow 2)
  have ha : AnalyticAt ℂ (betheA n x η) u := by
    unfold betheA
    apply AnalyticAt.div (f := fun w => 2 * sinh (w+η) * cosh w *
      (site n (cosh η) x).eval (s (w+η))) (g := fun w =>
      sinh (2*w+η) * sinh η ^ (2*(2*n))) _ _ hn
    · exact AnalyticAt.mul (by fun_prop) (ht _ (fun w => w+η) (by fun_prop))
    · fun_prop
  have hd : AnalyticAt ℂ (betheD n x η) u := by
    simp only [show betheD n x η = _ from funext (betheD_eq n x η)]
    apply AnalyticAt.div (f := fun w => 2 * sinh w * cosh (w+η) *
      (site n (cosh η) x).eval (s w)) (g := fun w =>
      sinh (2*w+η) * sinh η ^ (2*(2*n))) _ _ hn
    · exact AnalyticAt.mul (by fun_prop) (ht _ id (by fun_prop))
    · fun_prop
  exact (ha.mul (ht _ (fun w => w-η/2) (by fun_prop))).add
    (hd.mul (ht _ (fun w => w+3*η/2) (by fun_prop)))

private theorem removable {a : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hf0 : f a = 0) (hg0 : g a = 0)
    (hd : deriv g a ≠ 0) : ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ a ∧
      ∀ᶠ u in 𝓝 a, τ u * g u = f u := by
  have hn : dslope g a a ≠ 0 := by rw [dslope_same]; exact hd
  refine ⟨_, (hf.dslope a).div (hg.dslope a) hn, ?_⟩
  filter_upwards [(hg.dslope a).continuousAt.eventually_ne hn] with u hu
  have h1 := sub_smul_dslope f a u
  have h2 := sub_smul_dslope g a u
  rw [smul_eq_mul, hf0, sub_zero] at h1
  rw [smul_eq_mul, hg0, sub_zero] at h2
  rw [Pi.div_apply, ← h1, ← h2]
  field_simp

set_option maxHeartbeats 600000 in
/-- At a simple root the scalar quotient has a holomorphic extension.
The conclusion is the local scalar identity, without claiming an eigenvector. -/
theorem bethe_removable (n : ℕ) (x : Index n → ℂ) (v η : ℂ)
    (hQ : (Q n x).eval (s v) = 0) (hη : sinh η ≠ 0) (hv : sinh (2*v) ≠ 0)
    (hp : sinh (2*v+η) ≠ 0) (hm : sinh (2*v-η) ≠ 0)
    (hsimple : (Q n x).derivative.eval (s v) ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ (v-η/2) ∧
      ∀ᶠ u in 𝓝 (v-η/2), τ u * betheDenominator n x η u = betheNumerator n x η u := by
  have he : v-η/2+η/2 = v := by ring
  refine removable (numerator_analytic n x _ _ hη ?_) ?_
    (betheEquation n x v η hQ hη hv hp hm) ?_ ?_
  · rw [show 2*(v-η/2)+η = 2*v by ring]
    exact hv
  · exact (poly_analytic (Q n x) _).comp
      (f := fun u => sinh (u+η/2)^2) (by fun_prop)
  · rw [betheDenominator, he, hQ]
  · have hd := ((hasDerivAt_sinh _).comp (v-η/2)
        ((hasDerivAt_id' (v-η/2)).add_const (η/2))).pow 2
    have h := ((Q n x).hasDerivAt _).comp (v-η/2) hd
    have hfun : betheDenominator n x η = ((fun w : ℂ => (Q n x).eval w) ∘
        ((sinh ∘ fun u : ℂ => u + η / 2) ^ 2)) := by
      funext u
      simp only [betheDenominator, s, Function.comp_apply, Pi.pow_apply]
    rw [hfun, h.deriv]
    simp only [Pi.pow_apply, Function.comp_apply, he, Nat.cast_ofNat, show 2-1 = (1:ℕ) by rfl,
      pow_one, mul_one]
    rw [sinh_two_mul] at hv
    exact mul_ne_zero hsimple hv

end XXZ.Step37.FcWronskian


import StringsIX.PressureCompose
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Pressure, §4. A column with N temperature parameters gives only a
finite list of Taylor coefficients through order N. There is no assumption
of uniform analyticity of the full list as N grows. -/
noncomputable section
namespace XXZ.StringsIX.Column
open Complex
set_option maxHeartbeats 1500000
variable {ι : Type*} {N n : ℕ} {X Y : ι → ℝ → ℂ}

def h (z : ℂ) := log (1 + exp z)
def q (z : ℂ) := exp z / (1 + exp z)

theorem scalar (z : ℂ) (hz : 1 + exp z ∈ slitPlane) :
    AnalyticAt ℂ h z ∧ deriv h z = q z := by
  have h₀ : AnalyticAt ℂ (fun x => 1 + exp x) z := analyticAt_const.add analyticAt_cexp
  refine ⟨h₀.clog hz,?_⟩
  have hg := (Complex.hasDerivAt_log hz).comp z ((Complex.hasDerivAt_exp z).const_add 1)
  exact hg.deriv.trans (by rw [q,div_eq_mul_inv,mul_comm])

def order (X : ι → ℝ → ℂ) (n : ℕ) (i : ι) := iteratedDeriv n (X i) 0
def logOrder (X : ι → ℝ → ℂ) (n : ℕ) (i : ι) := iteratedDeriv n (h ∘ X i) 0

def Bounded (u : ι → ℂ) : Prop := ∃ M : ℝ, ∀ i, ‖u i‖ ≤ M

theorem linearize (hx : ∀ i, AnalyticAt ℝ (X i) 0) (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hz : ∀ i, 1 + exp (X i 0) ∈ slitPlane) (hn : 0 < n)
    (he : ∀ m < n, order X m = order Y m) :
    logOrder X n - logOrder Y n =
      fun i => q (X i 0) * (order X n - order Y n) i := by
  funext i
  obtain ⟨ha,hd⟩ := scalar _ (hz i)
  have h' := compose (hx i) (hy i) ha n hn (fun m hm => congrFun (he m hm) i)
  rw [hd,mul_comm] at h'
  exact h'

theorem agreement (K : (ι → ℂ) → (ι → ℂ))
    (hx : ∀ i, AnalyticAt ℝ (X i) 0) (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hz : ∀ i, 1 + exp (X i 0) ∈ slitPlane) (h0 : ∀ i, X i 0 = Y i 0)
    (hb : ∀ m, 0 < m → m ≤ N → Bounded (order X m - order Y m))
    (he : ∀ m, 0 < m → m ≤ N →
      order X m - order Y m = K (logOrder X m - logOrder Y m))
    (hu : ∀ u, Bounded u → u = K (fun i => q (X i 0)*u i) → u = 0)
    (n : ℕ) (hn : n ≤ N) : order X n = order Y n ∧ logOrder X n = logOrder Y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hp
    · constructor <;> funext i <;> simp only [order,logOrder,iteratedDeriv_zero,Function.comp_apply,h0]
    have hl := linearize hx hy hz hp (fun m hm => (ih m hm (hm.le.trans hn)).1)
    have ha := he n hp hn
    rw [hl] at ha
    have hb' := hu _ (hb n hp hn) ha
    rw [hb'] at hl
    simp only [Pi.zero_apply,mul_zero] at hl
    exact ⟨sub_eq_zero.mp hb',sub_eq_zero.mp hl⟩

#print axioms scalar
#print axioms linearize
#print axioms agreement
end XXZ.StringsIX.Column
end

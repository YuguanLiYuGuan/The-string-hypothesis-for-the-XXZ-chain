import AnnalsGibbs.OpEqPeriodic
import AnnalsGibbs.OpBasisPhysical
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Lemma 2.1. The scale z is complex. At zero, use the derivative of
sinh(z u) in z. All arguments below are at finite chain length. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

/-- Normalized local weight. -/
def s (z u : ℂ) := dslope (fun x : ℂ => sinh (x*u)) 0 z

def c (z u : ℂ) := cosh (z*u)

theorem s_ne {z : ℂ} (hz : z ≠ 0) (u : ℂ) : s z u = z⁻¹ * sinh (z*u) := by
  simp [s,dslope_of_ne _ hz,slope_def_field,div_eq_mul_inv,mul_comm]

theorem s_zero : s 0 = id := by
  funext u
  simp [s]

theorem c_zero : c 0 = fun _ => 1 := by funext u; simp [c]

theorem s_I : s I = sin := by
  funext u
  rw [s_ne I_ne_zero,mul_comm I,sinh_mul_I,mul_comm, mul_assoc,mul_inv_cancel₀ I_ne_zero,mul_one]

theorem c_I : c I = cos := by funext u; rw [c,mul_comm I,cosh_mul_I]

theorem s_even (z : ℂ) : s (-z) = s z := by
  by_cases hz : z = 0
  · simp [hz]
  funext u
  simp [s_ne hz,s_ne (neg_ne_zero.mpr hz)]

theorem c_even (z : ℂ) : c (-z) = c z := by funext u; simp [c]

theorem s_analytic (z u : ℂ) : AnalyticAt ℂ (fun x => s x u) z :=
  (analyticAt_sinh.comp (analyticAt_id.mul analyticAt_const)).dslope 0

theorem c_analytic (z u : ℂ) : AnalyticAt ℂ (fun x => c x u) z :=
  analyticAt_cosh.comp (analyticAt_id.mul analyticAt_const)

theorem spectral_s (z u : ℂ) : AnalyticAt ℂ (s z) u := by
  by_cases hz : z = 0
  · rw [hz,s_zero]; exact analyticAt_id
  rw [show s z = fun v => z⁻¹ * sinh (z*v) from funext (s_ne hz)]
  exact analyticAt_const.mul (analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id))

theorem spectral_c (z u : ℂ) : AnalyticAt ℂ (c z) u :=
  analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)

/-- The two spectral entries agree also for complex scales if the
adjoint is evaluated at the conjugate scale. -/
theorem continue_adjoint {f g : ℂ → ℂ}
    (hf : ∀ x, AnalyticAt ℂ f x) (hg : ∀ x, AnalyticAt ℂ g x)
    (hr : ∀ r : ℝ, r ≠ 0 → conj (f r) = g r) (z : ℂ) :
    conj (f (conj z)) = g z := by
  have hc : Differentiable ℂ (conj ∘ f ∘ conj) :=
    fun x => differentiableAt_conj_conj_iff.mpr (hf (conj x)).differentiableAt
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,?_⟩
    · simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto
    · exact eventually_nhdsWithin_iff.mpr (.of_forall fun t h => ofReal_ne_zero.mpr h)
  have he : conj ∘ f ∘ conj = g := by
    refine AnalyticOnNhd.eq_of_frequently_eq (fun x _ => hc.analyticAt x) (fun x _ => hg x)
      (ht.frequently (Eventually.frequently ?_))
    filter_upwards [self_mem_nhdsWithin] with r hr'
    simpa using hr r hr'
  exact congrFun he z

theorem length_sites (hl : l.Nodup) (hall : ∀ i, i ∈ l) : l.length = L := by
  have h : l.toFinset = Finset.univ := by ext i; simp [hall]
  rw [← List.toFinset_card_of_nodup hl,h,Finset.card_univ,Fintype.card_fin]

#print axioms s_ne
#print axioms s_zero
#print axioms c_zero
#print axioms s_I
#print axioms c_I
#print axioms s_even
#print axioms c_even
#print axioms s_analytic
#print axioms c_analytic
#print axioms spectral_s
#print axioms spectral_c
#print axioms continue_adjoint
#print axioms length_sites
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end

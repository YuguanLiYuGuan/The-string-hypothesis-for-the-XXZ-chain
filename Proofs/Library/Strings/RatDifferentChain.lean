import StringsIX.RatDifferentCompare
import StringsIX.RatDifferentContinuation

/-! Descent in dimension. Use the numerators F_{-1,d}, F_{1,d} as
A and B, so the common factor 1/F_{-1,1} drops out of the ratio. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Form
variable {p q : Form} {s : ℂ} {d v : ℕ}

def residual (p : Form) (z : ℂ) := p.U z * p.B z - p.V z * p.A z

/-- The first-row identity evaluated at one real point, translated to
the complex variable. The scale includes the two nonzero denominators. -/
structure Initial (p : Form) where
  domain : Set ℂ
  connected : IsPreconnected domain
  puncture : domain ∈ 𝓝[≠] (0:ℂ)
  analytic : AnalyticOnNhd ℂ p.residual domain
  point : ℂ
  mem : point ∈ domain
  density : ℝ
  positive : 0 < density
  scale : ℂ
  nonzero : scale ≠ 0
  equation : p.residual point = scale * density

theorem Initial.not_stationary (h : Initial p) : ¬ p.Stationary := by
  intro he
  have hz := from_puncture h.puncture h.connected h.analytic
    (he.mono fun _ hw => sub_eq_zero.mpr hw) h.point h.mem
  rw [h.equation] at hz
  exact mul_ne_zero h.nonzero (ofReal_ne_zero.mpr h.positive.ne') hz

/-- At the translated argument s+z, the first term has two nonzero
indices. The second term is the previous F_{0,d}, with common factor
C = exp(b f₋)/F_{-1,1} and logarithmic derivative H of C. -/
structure Shift (p q : Form) (E : ℂ → ℂ) (s : ℂ) where
  domain : Set ℂ
  connected : IsPreconnected domain
  puncture : domain ∈ 𝓝[≠] (0:ℂ)
  atShift : ∀ᶠ z in 𝓝[≠] (0:ℂ), z+s ∈ domain
  analytic : AnalyticOnNhd ℂ q.residual domain
  mA : MeromorphicAt (fun z => q.A (z+s)) 0
  mU : MeromorphicAt (fun z => q.U (z+s)) 0
  nzA : ∀ᶠ z in 𝓝[≠] (0:ℂ), q.A (z+s) ≠ 0
  C : ℂ → ℂ
  H : ℂ → ℂ
  mH : MeromorphicAt H 0
  nzC : ∀ᶠ z in 𝓝[≠] (0:ℂ), C z ≠ 0
  previous : ∀ᶠ z in 𝓝[≠] (0:ℂ), q.B (z+s) = C z * p.eval E z
  previous_dot : ∀ᶠ z in 𝓝[≠] (0:ℂ), q.V (z+s) = C z * (p.dot E z + H z * p.eval E z)

theorem Shift.descend (h : Shift p q E s) (he : q.Stationary) : p.Regular E := by
  have hz := from_puncture h.puncture h.connected h.analytic
    (he.mono fun _ hw => sub_eq_zero.mpr hw)
  refine ⟨_,(h.mU.div h.mA).sub h.mH,?_⟩
  filter_upwards [h.atShift,h.nzA,h.nzC,h.previous,h.previous_dot] with z hu hA hC hB hV
  have h₀ := hz _ hu
  rw [residual,hB,hV] at h₀
  simp only [Pi.sub_apply,Pi.div_apply]
  field_simp
  apply mul_right_cancel₀ hC
  linear_combination -h₀

theorem descent (P : ℕ → Form) (h : PowerIndependent E) (h₂ : Initial (P 2))
    (hs : ∀ k, 2 ≤ k → Shift (P k) (P (k+1)) E s) (hd : 2 ≤ d) :
    ¬ (P d).Stationary := by
  induction d,hd using Nat.le_induction with
  | base => exact h₂.not_stationary
  | succ k hk ih =>
    intro he
    exact ih (((hs k hk).descend he).stationary h)

theorem different (P : ℕ → Form) (h : PowerIndependent E) (h₂ : Initial (P 2))
    (hs : ∀ k, 2 ≤ k → Shift (P k) (P (k+1)) E s) (hv : 0 < v) (hd : v < d)
    (W F : ℂ → ℂ) (hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), W z ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z ≠ 0)
    (plucker : ∀ᶠ z in 𝓝[≠] (0:ℂ), (P d).A z * (P v).B z - (P v).A z * (P d).B z =
      -F z * W z) : ¬ (P d).RegularRatio (P v) E := by
  intro hr
  apply descent P h h₂ hs (show 2 ≤ d by omega)
  apply hr.stationary h
  filter_upwards [hw,hf,plucker] with z hw' hf' hp
  rw [hp]
  exact mul_ne_zero (neg_ne_zero.mpr hf') hw'
end Form

#print axioms XXZ.AnnalsGibbs.Distinct.Form.Initial.not_stationary
#print axioms XXZ.AnnalsGibbs.Distinct.Form.Shift.descend
#print axioms XXZ.AnnalsGibbs.Distinct.Form.descent
#print axioms XXZ.AnnalsGibbs.Distinct.Form.different
end XXZ.AnnalsGibbs.Distinct
end

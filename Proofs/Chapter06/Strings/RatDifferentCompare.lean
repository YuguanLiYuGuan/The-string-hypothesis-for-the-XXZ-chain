import StringsIX.RatDifferentPower

/-! Coefficient comparison without dividing by a function with zeros
accumulating at the singularity. All local identities are cross multiplied. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {A B C : ℂ → ℂ}

theorem PowerIndependent.quadratic (h : PowerIndependent E)
    (ha : MeromorphicAt A 0) (hb : MeromorphicAt B 0) (hc : MeromorphicAt C 0)
    (hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), A z * E z ^ 2 + B z * E z + C z = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), A z = 0 ∧ B z = 0 ∧ C z = 0 := by
  let K := fun i : ℕ => if i=0 then C else if i=1 then B else A
  have hk (i : ℕ) (_ : i<3) : MeromorphicAt (K i) 0 := by
    unfold K
    split_ifs <;> assumption
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∑ i ∈ range 3, K i z * E z ^ i = 0 := by
    filter_upwards [hp] with z hz
    simp [sum_range_succ,K]
    linear_combination hz
  have ht := h 3 K hk he
  filter_upwards [ht 2 (by decide),ht 1 (by decide),ht 0 (by decide)] with z h₂ h₁ h₀
  exact ⟨h₂,h₁,h₀⟩

theorem PowerIndependent.linear (h : PowerIndependent E)
    (ha : MeromorphicAt A 0) (hb : MeromorphicAt B 0)
    (hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), A z * E z + B z = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), A z = 0 ∧ B z = 0 := by
  have he := h.quadratic (MeromorphicAt.const 0 0) ha hb (by simpa using hp)
  exact he.mono fun _ hz => hz.2

/-- P(X) = AX+B, and its derivative with respect to b, including the
variation of E, has coefficients U and V. -/
structure Form where
  A : ℂ → ℂ
  B : ℂ → ℂ
  U : ℂ → ℂ
  V : ℂ → ℂ
  mA : MeromorphicAt A 0
  mB : MeromorphicAt B 0
  mU : MeromorphicAt U 0
  mV : MeromorphicAt V 0
  nz : ∀ᶠ z in 𝓝[≠] (0:ℂ), A z ≠ 0

namespace Form

def eval (p : Form) (E : ℂ → ℂ) (z : ℂ) := p.A z * E z + p.B z
def dot (p : Form) (E : ℂ → ℂ) (z : ℂ) := p.U z * E z + p.V z

def Regular (p : Form) (E : ℂ → ℂ) :=
  ∃ H, MeromorphicAt H 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), p.dot E z = H z * p.eval E z

def Stationary (p : Form) :=
  ∀ᶠ z in 𝓝[≠] (0:ℂ), p.U z * p.B z = p.V z * p.A z

variable {p q : Form}

theorem Regular.stationary (hr : p.Regular E) (h : PowerIndependent E) : p.Stationary := by
  obtain ⟨H,hm,he⟩ := hr
  have hc := h.linear (p.mU.sub (hm.mul p.mA)) (p.mV.sub (hm.mul p.mB)) (by
    filter_upwards [he] with z hz
    simp only [dot,eval,Pi.sub_apply,Pi.mul_apply] at hz ⊢
    linear_combination hz)
  filter_upwards [hc] with z hz
  simp only [Pi.sub_apply,Pi.mul_apply] at hz
  linear_combination p.B z * hz.1 - p.A z * hz.2

theorem Stationary.regular (hs : p.Stationary) (E : ℂ → ℂ) : p.Regular E := by
  refine ⟨_,p.mU.div p.mA,?_⟩
  filter_upwards [hs,p.nz] with z hz hA
  rw [dot,eval,Pi.div_apply]
  field_simp
  linear_combination -hz

def RegularRatio (p q : Form) (E : ℂ → ℂ) :=
  ∃ H, MeromorphicAt H 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
    p.dot E z * q.eval E z - p.eval E z * q.dot E z = H z * (p.eval E z * q.eval E z)

/-- Substitution at the root of P, with the square of A cleared. -/
theorem RegularRatio.stationary (hr : p.RegularRatio q E) (h : PowerIndependent E)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), p.A z * q.B z - q.A z * p.B z ≠ 0) : p.Stationary := by
  obtain ⟨H,hm,he⟩ := hr
  have hc := h.quadratic
    (((p.mU.mul q.mA).sub (p.mA.mul q.mU)).sub (hm.mul (p.mA.mul q.mA)))
    ((((p.mU.mul q.mB).add (p.mV.mul q.mA)).sub ((p.mA.mul q.mV).add (p.mB.mul q.mU))).sub
      (hm.mul ((p.mA.mul q.mB).add (p.mB.mul q.mA))))
    (((p.mV.mul q.mB).sub (p.mB.mul q.mV)).sub (hm.mul (p.mB.mul q.mB))) (by
      filter_upwards [he] with z hz
      simp only [dot,eval,Pi.sub_apply,Pi.mul_apply,Pi.add_apply] at hz ⊢
      linear_combination hz)
  filter_upwards [hc,hd] with z hz hD
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply] at hz
  apply mul_right_cancel₀ hD
  linear_combination -(p.B z)^2 * hz.1 + p.A z * p.B z * hz.2.1 - (p.A z)^2 * hz.2.2

theorem not_regular_ratio (h : PowerIndependent E) (hp : ¬ p.Regular E)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), p.A z * q.B z - q.A z * p.B z ≠ 0) :
    ¬ p.RegularRatio q E := fun hr => hp ((hr.stationary h hd).regular E)

end Form

#print axioms XXZ.AnnalsGibbs.Distinct.PowerIndependent.quadratic
#print axioms XXZ.AnnalsGibbs.Distinct.PowerIndependent.linear
#print axioms XXZ.AnnalsGibbs.Distinct.Form.Regular.stationary
#print axioms XXZ.AnnalsGibbs.Distinct.Form.Stationary.regular
#print axioms XXZ.AnnalsGibbs.Distinct.Form.RegularRatio.stationary
#print axioms XXZ.AnnalsGibbs.Distinct.Form.not_regular_ratio
end XXZ.AnnalsGibbs.Distinct
end

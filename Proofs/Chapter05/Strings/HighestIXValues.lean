import StringsIX.HighestIXTerminal

/-! Read the component fixed to one by the choice of analytic
branch. The scalar multiplying the endpoint terms is then independent
of both the branch and the source parameter. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


variable {z : ℝ}
def topValue (a : Branch c z n) (r : ℂ) (u : Sites n → ℂ) (b : Fin n → ℂ)
    (e : ℂ) := upper c r u (a.line (e,b)) (distinguished c n) z e

def lowValue (a : Branch c z n) (r : ℂ) (u : Sites n → ℂ) (b : Fin n → ℂ)
    (e : ℂ) := innerTrace c r u (a.line (e,b)) (distinguished c n) z e

theorem values (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    (a : Branch c z n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ u : Sites n → ℂ,
    topValue c a r u b =ᶠ[𝓝 0] Terminal.rhs c.s (c.eta 0) r ((c.s:ℂ)*z/2)
        ((-1:ℂ)^(c.p*n)) (freeValue u) (quotient c r) (lowValue c a r u b) := by
  have h := ((branch_closure c hp r hr a).and a.selected).eventually_nhds
  have f : Tendsto (fun b : Fin n → ℂ => ((0:ℂ),b)) (𝓝 0) (𝓝 (0:Param n)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [f.eventually h] with b hb u
  have f' : Tendsto (fun e : ℂ => (e,b)) (𝓝 0) (𝓝 ((0:ℂ),b)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [f'.eventually hb] with e he
  have h₁ := he.1 u (distinguished c n)
  rw [he.2.normalized,mul_one,Terminal.rhs] at h₁
  rw [topValue,Terminal.rhs,lowValue]
  exact h₁

theorem primitive_eta (hp : c.p.Coprime c.s) :
    IsPrimitiveRoot (exp (2*c.eta 0)) c.s := by
  have hs : (c.s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.hs.ne'
  have ha : 2*c.eta 0 = 2*(Real.pi:ℂ)*I*(c.p/c.s) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hs).mpr
    linear_combination 2*c.orbit
  rw [ha]
  exact isPrimitiveRoot_exp_of_coprime c.p c.s c.hs.ne' hp

theorem quotient_reg (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0) :
    quotient c r 0 = 1 ∧ DifferentiableAt ℂ (quotient c r) 0 := by
  rw [two_ends] at hr
  constructor
  · rw [quotient,sub_zero,div_self (right_ne_zero_of_mul hr)]
  unfold quotient arg0
  fun_prop

#print axioms values
#print axioms primitive_eta
#print axioms quotient_reg
end XXZ.StringsIX.Highest.Ends
end

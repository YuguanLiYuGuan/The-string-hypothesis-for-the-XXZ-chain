import StringsIX.SourceIXEnds
import StringsIX.HighestIXOddThermal

/-! Odd source derivative for actual eigenvalues on nonzero simultaneous eigenvectors. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


def simultaneous {z : ℝ} (a : Branch c z n) (y : ℂ) (b : Variables n) (e : ℂ) : Prop :=
  let p : Param n := (e,b)
  let u := sitesAt c y b
  let r := c.w-y
  a.line p ≠ 0 ∧
  (∀ m t, fusedVector c z p m t (a.line p) =
      fusedVector c z p m t (a.line p) (distinguished c n) • a.line p) ∧
  (∀ i, upper c r u (a.line p) i z e = topValue c a r u b e * a.line p i ∧
    innerTrace c r u (a.line p) i z e = lowValue c a r u b e * a.line p i)

theorem simultaneous_near {z : ℝ} (a : Branch c z n) :
    ∀ᶠ b in 𝓝 (0 : Variables n), ∀ᶠ e in 𝓝 (0:ℂ), ∀ y, simultaneous c a y b e := by
  have h := ((all_heights a).and ((terminal_line a).and a.selected)).eventually_nhds
  have f : Tendsto (fun b : Variables n => ((0:ℂ),b)) (𝓝 0) (𝓝 (0:Param n)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [f.eventually h] with b hb
  have f' : Tendsto (fun e : ℂ => (e,b)) (𝓝 0) (𝓝 ((0:ℂ),b)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [f'.eventually hb] with e he y
  refine ⟨?_,he.1,he.2.1 y⟩
  intro h0
  have hn : a.line (e,b) (distinguished c n) = 1 := he.2.2.normalized
  rw [h0] at hn
  exact zero_ne_one hn

theorem eigenvalue_response (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi)
    (z : ℝ) (n : ℕ) :
    ∃ (a : Branch c z n) (d : Branch c (-z) n), ∀ y : ℂ,
      let r := c.w-y
      orbit c.s (c.eta 0) r ≠ 0 →
      ∀ᶠ b in 𝓝 (0 : Variables n),
      let u := sitesAt c y b
      (∀ᶠ e in 𝓝 (0:ℂ), simultaneous c a y b e ∧ simultaneous c d y b e) ∧
      HasDerivAt (topValue c a r u b - topValue c d r u b)
       (deriv (lowValue c a r u b) 0 - deriv (lowValue c d r u b) 0 -
         2*(-1:ℂ)^(c.p*n)*sinh ((c.s:ℂ)*z/2)*
          (c.s/2 * (cosh (c.s * arg0 c.s (c.eta 0) r) /
             sinh (c.s * arg0 c.s (c.eta 0) r))) * freeValue u) 0 := by
  obtain ⟨a⟩ := branch_exists c z hp hw n
  obtain ⟨d⟩ := branch_exists c (-z) hp hw n
  refine ⟨a,d,?_⟩
  intro y r hr
  filter_upwards [simultaneous_near c a,simultaneous_near c d,thermal_odd c hp r hr a d]
    with b ha hd ht
  refine ⟨?_,ht y⟩
  filter_upwards [ha,hd] with e h₁ h₂
  exact ⟨h₁ y,h₂ y⟩

#print axioms simultaneous_near
#print axioms eigenvalue_response
end XXZ.StringsIX.Highest.Join
end

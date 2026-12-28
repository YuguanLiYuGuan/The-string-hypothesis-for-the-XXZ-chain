import StringsIX.OppStrictP
import StringsIX.OppIXGeneralStrip

/-! Locally uniform convergence in fixed-sector probability of the
undifferentiated product on the entire open strip. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}



variable {a g δ : ℝ}

theorem domain_open (phaseBit : Bool) (δ : ℝ) : IsOpen (Twisted.domain phaseBit δ) :=
  (isOpen_ne_fun Complex.continuous_re continuous_const).inter
    (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const)

theorem product_local (b : ℝ)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    TendstoLocallyUniformlyOn (fun j : Sigma (fun L => Sector L (m L)) =>
      stripProduct periodic M j.1 t a g (f j.1 j.2)) (fun _ => 1)
      (large (law periodic t a g V b)) (Twisted.domain phaseBit δ) := by
  let w := law periodic t a g V b
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (domain_open _ _)]
  intro K hk hK
  obtain ⟨U,_,hv,_,γ,hγ⟩ := product_control b hn ht' h hm hi hp hd K hK hk
  have ht := Prob.compact w _ _ (hγ.2.2 K hv hK)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (half_pos hγ.1))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht,(he.comp (Prob.length w)).eventually (gt_mem_nhds hε)] with j hj hd'
  intro v h
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (hj v h) ?_
  simpa only [Function.comp_apply,neg_mul] using hd'

#print axioms product_local
end XXZ.StringsIX.Resonance.Opp.General
end

import StringsIX.SplitIXDerLaw
import StringsIX.OppStrictConvergence

/-! The absolute mean conclusion of eq:split for the Gibbs law. Its
inputs are those of OppStrictConvergence. The product estimate is
localized separately at each compact set. The opposite derivative is
locally bounded uniformly over all eigenstates, so its convergence in
probability implies convergence in absolute mean there. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)} {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {M : ℕ} {phaseBit periodic : Bool} {b z ν t a g δ : ℝ}

theorem interior_of_strip
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t)) :
    Product.ScalarQuotient.Interior (M+1) (anisotropy t) := by
  apply Product.Recovery.interior_nonzero (b := phaseBit)
  intro j hj
  have e := hp (j+1) (Nat.succ_pos _) hj
  rw [Nat.cast_succ,show M+2-(j+1) = M+1-j by omega] at e
  have hs : Real.cos (Line.phase phaseBit) = parity phaseBit := by
    cases phaseBit <;> simp [Line.phase,parity]
  exact hs ▸ e

theorem thermal_product (b : ℝ) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    InMean (law periodic t a g V b) (Twisted.domain phaseBit δ)
      (fun j v => stripProduct periodic M j.1 t a g (f j.1 j.2) v - 1) := by
  have hn : Complex.sinh (Complex.I*t) ≠ 0 := Twisted.sinh_ne hp
  refine InMean.of_controls (Eventually.of_forall fun L i => ?_)
    (product_control b hn ht' h hm hi hp hd)
  exact (strip_factors (U := Twisted.domain phaseBit δ) (fun _ hv => hv.1)
    ((h L).analytic i) periodic M L t a g).differentiable.sub (differentiableOn_const 1)

/-- The two signs for the same physical Gibbs measure and the same
strict strip. The density, pressure, bulk and basis hypotheses are
precisely the inputs to weighted_limit and product_control. -/
theorem thermal (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) :
    Conclusion (law periodic t a g V b) (Twisted.domain phaseBit δ) (scale periodic)
      (fun j => stripFactor periodic M j.1 t a g (f j.1 j.2) 0)
      (fun j => stripFactor periodic M j.1 t a g (f j.1 j.2) 1)
      (fun L => stripDen periodic M L t a g)
      (fun j => stripProduct periodic M j.1 t a g (f j.1 j.2))
      (logDeriv (stripBulk M t)) (dLimit M (interior_of_strip hp) b z) := by
  have hn : Complex.sinh (Complex.I*t) ≠ 0 := Twisted.sinh_ne hp
  have ho := domain_open phaseBit δ
  have hv : ∀ v ∈ Twisted.domain phaseBit δ, v.re ≠ 0 := fun _ h => h.1
  have hP := thermal_product b ht' h hm (interior_of_limit hν hν' ht) hp hd
  obtain ⟨hw,hh⟩ := weighted_limit hn ht' h hm hp hd hu hν hν' ht hz (interior_of_strip hp)
  refine conclusion_of_large ho
    ((eventually_gt_atTop 0).mono fun L hL => scale_one_le periodic hL)
    (Eventually.of_forall fun L i => strip_factors hv ((h L).analytic i) periodic M L t a g)
    hP (strip_bulk_continuous hv M t) (strip_den_limit ho hv periodic M t a g)
    hh.continuousOn hw (fun _ hz' => weighted_near hn h hz' hp hd) ?_
  intro j v hv'
  rw [strip_difference hv'.1 ((h j.1).analytic j.2),scale_cast]
  rfl


#print axioms XXZ.StringsIX.SplitIX.interior_of_strip
#print axioms XXZ.StringsIX.SplitIX.thermal_product
#print axioms XXZ.StringsIX.SplitIX.thermal
end XXZ.StringsIX.SplitIX
end

import StringsIX.OppStrictProduct
import StringsIX.OppStrictLocal

/-! The actual thermal numerator of the logarithmic difference.
We apply Schwarz on deterministic discs and use pointwise absolute
mean only at a fixed point within each disc. -/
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


open Product.ScalarQuotient
variable {a g δ : ℝ}

def dLimit (M : ℕ) {t : ℝ} (h : Product.ScalarQuotient.Interior (M+1) (anisotropy t))
    (b z : ℝ) (v : ℂ) : ℂ :=
  centre h (Twisted.start M t v) b (Real.cos t) z

theorem weighted_limit
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    (hi : Product.ScalarQuotient.Interior (M+1) (anisotropy t)) :
    TendstoLocallyUniformlyOn (fun j : Sigma (fun L => Sector L (m L)) =>
      weightDer periodic M j.1 t a g (f j.1 j.2)) (dLimit M hi b z)
      (large (law periodic t a g V b)) (Twisted.domain phaseBit δ) ∧
    DifferentiableOn ℂ (dLimit M hi b z) (Twisted.domain phaseBit δ) := by
  apply locally_of_pointwise (domain_open _ _)
  · exact fun j w hw =>
      (weight_analytic hw.1 ((h j.1).analytic j.2) _ _ _ _ _ _).differentiableAt.differentiableWithinAt
  · exact fun w hw => weighted_near hn h hw hp hd
  intro v hv
  have hh := (opposite_tends hn ht' h hm hp hd hu hν hν' ht hz hv).prob
  have he : dLimit M hi b z v =
      density (admissible_width (Nat.succ_pos M) hp hd hv.2) v.re b z := by
    rw [dLimit, start_eq M phaseBit]
    rfl
  have ht' := hh.add_const (dLimit M hi b z v)
  rw [he]
  simpa only [weightDer,he,sub_add_cancel,zero_add] using ht'

theorem difference_limit
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    (hi : Product.ScalarQuotient.Interior (M+1) (anisotropy t)) :
    let P (j : Sigma (fun L => Sector L (m L))) := stripProduct periodic M j.1 t a g (f j.1 j.2)
    let A (j : Sigma (fun L => Sector L (m L))) := stripFactor periodic M j.1 t a g (f j.1 j.2)
    let D := dLimit M hi b z
    TendstoLocallyUniformlyOn (fun j v =>
      SplitIX.difference (scale periodic j.1) (A j 0) (A j 1) (stripDen periodic M j.1 t a g) v -
        P j v * D v) (fun _ => 0) (large (law periodic t a g V b)) (Twisted.domain phaseBit δ) := by
  intro P A D
  obtain ⟨hw,hh⟩ := weighted_limit hn ht' h hm hp hd hu hν hν' ht hz hi
  have he := product_local b hn ht' h hm (interior_of_limit hν hν' ht) hp hd
  have hd' : TendstoLocallyUniformlyOn (fun _ => D) D (large (law periodic t a g V b))
      (Twisted.domain phaseBit δ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    exact fun ε hε _ _ => ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ =>
      by simpa only [dist_self] using hε⟩
  have hv := hw.sub (he.mul₀ hd' continuousOn_const hh.continuousOn)
  refine (hv.congr_right ?_).congr ?_
  · intro w _
    change D w - (1:ℂ) * D w = 0
    ring
  intro j w hw'
  dsimp only [A,P,Pi.sub_apply,Pi.mul_apply,weightDer]
  rw [strip_difference hw'.1 ((h j.1).analytic j.2), scale_cast]

#print axioms weighted_limit
#print axioms difference_limit
end XXZ.StringsIX.Resonance.Opp.General
end

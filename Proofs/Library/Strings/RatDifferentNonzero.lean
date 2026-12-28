import StringsIX.RatDifferentChain

/-! At b ≠ 0, the two possible singular factors do not cancel. The
remaining terms contribute a meromorphic summand. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {P Q : Form} {N D H : ℂ → ℂ}

/-- Logarithmic derivative of the row identity after clearing factors.
The common factor C may vanish at the origin. No nonvanishing of the
two exponential sums in a punctured disk is assumed. -/
structure Comparison (P Q : Form) (E N D : ℂ → ℂ) where
  scale : ℂ
  C : ℂ → ℂ
  offset : ℂ → ℂ
  nzC : ∀ᶠ z in 𝓝[≠] (0:ℂ), C z ≠ 0
  meromorphic : MeromorphicAt offset 0
  denominator : ∀ᶠ z in 𝓝[≠] (0:ℂ), D z = C z * (P.eval E z * Q.eval E z)
  numerator : ∀ᶠ z in 𝓝[≠] (0:ℂ), scale * N z = C z *
    (P.dot E z * Q.eval E z - P.eval E z * Q.dot E z + offset z * (P.eval E z * Q.eval E z))

theorem Comparison.regular_of_represents (h : Comparison P Q E N D)
    (hm : MeromorphicAt H 0) (hr : Represents N D H) : P.RegularRatio Q E := by
  refine ⟨_,((MeromorphicAt.const h.scale 0).mul hm).sub h.meromorphic,?_⟩
  filter_upwards [h.nzC,h.denominator,h.numerator,hr] with z hC hD hN he
  rw [he,hD] at hN
  simp only [Pi.sub_apply,Pi.mul_apply]
  apply mul_left_cancel₀ hC
  linear_combination -hN

variable {U : Set ℂ} {p s : ℂ} {l r : ℝ} {T S : ℝ → ℝ} {d v : ℕ}

theorem distinct_nonzero (hu : l < r) (hc : IsPreconnected U) (h₀ : U ∈ 𝓝[≠] (0:ℂ))
    (hU : ∀ x ∈ Set.Ioo l r, (x:ℂ)+p ∈ U)
    (R : Row T p l r U) (B : Row S p l r U)
    (hn : MeromorphicAt B.N 0) (hq : MeromorphicAt B.D 0)
    (hnz : ∀ᶠ z in 𝓝[≠] (0:ℂ), B.D z ≠ 0)
    (P : ℕ → Form) (h : PowerIndependent E) (h₂ : Form.Initial (P 2))
    (hs : ∀ k, 2 ≤ k → Form.Shift (P k) (P (k+1)) E s) (hv : 0 < v) (hd : v < d)
    (W F : ℂ → ℂ) (hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), W z ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z ≠ 0)
    (plucker : ∀ᶠ z in 𝓝[≠] (0:ℂ), (P d).A z * (P v).B z - (P v).A z * (P d).B z =
      -F z * W z) (heq : Comparison (P d) (P v) E R.N R.D)
    (k : ℝ) : ¬ ∀ x ∈ Set.Ioo l r, T x = k * S x := by
  intro he
  apply Form.different P h h₂ hs hv hd W F hw hf plucker
  exact heq.regular_of_represents (((MeromorphicAt.const (k:ℂ) 0).mul hn).div hq)
    (proportional hu hc h₀ hU R B k hnz he)

#print axioms XXZ.AnnalsGibbs.Distinct.Comparison.regular_of_represents
#print axioms XXZ.AnnalsGibbs.Distinct.distinct_nonzero
end XXZ.AnnalsGibbs.Distinct
end

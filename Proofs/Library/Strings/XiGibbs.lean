import StringsIX.Large
import StringsIX.XiTree
import AnnalsGibbs.Inversion

/-! The filter for the conditional probability in Proposition 3.2
specializes to the one in the strict-comparison induction. r=1 or 2. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter AnnalsGibbs.Inversion Segment
open scoped Topology
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] (w : Weights ι)

theorem scale {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : Sigma ι => r*(x.1:ℝ)) (large w) atTop :=
  (tendsto_natCast_atTop_atTop.comp (length w)).const_mul_atTop hr

theorem point {U : Set ℂ} {v : ℂ} (hv : v ∈ U)
    {F : ∀ L, ι L → ℂ → ℂ} {γ c r : ℝ} (h : Control w.p F U γ)
    (hc : c*r ≤ γ/2) :
    ∀ᶠ x in large w, ‖F x.1 x.2 v‖ ≤ Real.exp (-c*(r*x.1)) := by
  have H := h.2.2 {v} (Set.singleton_subset_iff.mpr hv) isCompact_singleton
  filter_upwards [compact w F _ H] with x h'
  apply (h' v (Set.mem_singleton _)).trans
  rw [← mul_assoc, neg_mul c]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _))

theorem pair_close {U : Set ℂ} {v : ℂ} (hv : v ∈ U)
    {F : ∀ L, ι L → ℂ → ℂ} {γ c r : ℝ} (h : Control w.p F U γ)
    (hc : c*r ≤ γ/2) {q h₀ : Sigma ι → ℕ → ℂ} {i j : ℕ}
    (he : ∀ᶠ x in large w, F x.1 x.2 v = p (q x) (h₀ x) i j - 1) :
    ∀ᶠ x in large w, ‖p (q x) (h₀ x) i j - 1‖ ≤ Real.exp (-c*(r*x.1)) := by
  filter_upwards [point w hv h hc,he] with x hx h'
  rwa [← h']

#print axioms scale
#print axioms point
#print axioms pair_close
end XXZ.StringsIX.Prob
end

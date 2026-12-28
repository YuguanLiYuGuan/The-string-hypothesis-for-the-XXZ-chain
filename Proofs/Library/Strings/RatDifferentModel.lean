import StringsIX.RatDifferentSpecialize
import StringsIX.RatDifferentWeight

/-! The two alternatives of Lemma 6.4 with the actual one-site
weights, Plücker identities and row formula. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Impurity
variable {W : Q.Weights} {I : Impurity W.η} {d v D : ℕ} {U : Set ℂ}
variable {p : ℂ} {l r : ℝ} {T S : ℝ → ℝ}

theorem at_zero (hw : W.s W.η ≠ 0)
    (hu : l < r) (hc : IsPreconnected U) (h₀ : U ∈ 𝓝[≠] (0:ℂ))
    (hU : ∀ x ∈ Set.Ioo l r, (x:ℂ)+p ∈ U)
    (R : Row T p l r U) (B : Row S p l r U)
    (hn : AnalyticAt ℂ B.N 0) (hq : AnalyticAt ℂ B.D 0) (hnz : B.D 0 ≠ 0)
    (hv : 0 < v) (hD : v < D) (hd : D < d)
    (h : I.Plucker (plus W) (minus W) 0)
    (rF : I.RowFormula v D d R.N R.D) (z : ℝ) (hχ : I.Constant (|z|/2))
    (k : ℝ) : ¬ ∀ x ∈ Set.Ioo l r, T x = k * S x := by
  have ht : 0 ≤ |z|/2 := by positivity
  obtain ⟨hdn,he⟩ := rF.constant hv hD hd hχ ht
  obtain ⟨hp,hm⟩ := opposite_residues W hw
  exact distinct_zero hu hc h₀ hU R B hn hq hnz hdn ht hv (hD.trans hd)
    (neg_ne_zero.mpr hw) hp (by rw [neg_neg];exact hm)
    (h.first_variation hχ ht (show 0 < d by omega)) (h.first_variation hχ ht hv)
    (hχ.offset_continuous ht hv hD hd) he k

theorem away_from_zero (hw : W.s W.η ≠ 0) (hb : b ≠ 0)
    (hu : l < r) (hc : IsPreconnected U) (h₀ : U ∈ 𝓝[≠] (0:ℂ))
    (hU : ∀ x ∈ Set.Ioo l r, (x:ℂ)+p ∈ U)
    (R : Row T p l r U) (B : Row S p l r U)
    (hn : MeromorphicAt B.N 0) (hq : MeromorphicAt B.D 0)
    (hnz : ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), B.D z = 0)
    (hv : 0 < v) (hD : v < D) (hd : D < d)
    (h : I.Plucker (plus W) (minus W) b)
    (rF : I.RowFormula v D d R.N R.D)
    (first : I.FirstRow (plus W) (minus W) (difference_meromorphic W))
    (regions : ∀ j : ℕ, 2 ≤ j →
      Region (I.form (plus W - minus W) (difference_meromorphic W) (j+1)) W.η)
    (hdet : ∀ᶠ z in 𝓝[≠] (0:ℂ), I.F (-1) d z * I.F 1 v z - I.F (-1) v z * I.F 1 d z =
      -I.F v d z * I.F (-1) 1 z)
    (k : ℝ) : ¬ ∀ x ∈ Set.Ioo l r, T x = k * S x := by
  have hn' := hq.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnz
  have hp : PowerIndependent (exponential (plus W) (minus W) b) := gap_independent W hw hb
  refine distinct_nonzero hu hc h₀ hU R B hn hq hn'
    (I.form (plus W - minus W) (difference_meromorphic W)) hp first.initial
    (fun j hj => h.shift _ (minus_meromorphic W) (translated_difference W _) hj (regions j hj))
    hv (hD.trans hd) (I.F (-1) 1) (I.F v d)
    (I.nonzero (by decide) (by decide) (by decide))
    (I.nonzero (by omega) (by omega) (by omega)) ?_
    (rF.comparison hv hD hd h (difference_meromorphic W)) k
  simpa only [form,max_eq_left (show 1 ≤ d by omega),max_eq_left (show 1 ≤ v by omega)] using hdet

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.at_zero
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.away_from_zero
end XXZ.AnnalsGibbs.Distinct
end

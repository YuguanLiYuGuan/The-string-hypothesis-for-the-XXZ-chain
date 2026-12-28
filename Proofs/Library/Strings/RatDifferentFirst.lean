import StringsIX.RatDifferentInterval
import StringsIX.RatDifferentEndpoint
import StringsIX.RatDifferentRow

/-! Positivity of the first total density. The real point at which
to use the first row can be chosen to avoid zeros of both minors
and all exceptional points of the continuation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Impurity
variable {W : Q.Weights} {J : Impurity W.η}

def FirstRegular (W : Q.Weights) (z : ℂ) :=
  clean W (-1) z ∧ clean W 0 z ∧ clean W 1 z ∧ clean W 2 z

theorem first_often (hw : W.s W.η ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, FirstRegular W z := by
  have h (k : ℤ) : ∀ᶠ z in codiscrete ℂ, clean W k z :=
    (endpoint_away hw (-(2*k*W.η))).mono fun z hz => by rwa [clean,sub_eq_add_neg]
  exact (h (-1)).and ((h 0).and ((h 1).and (h 2)))

theorem first_of_positive (h : J.Endpoints) (hw : W.s W.η ≠ 0)
    {scale : ℂ} (hn : scale ≠ 0) {T : ℝ → ℝ} (ht : ∀ x, 0 < T x)
    (he : ∀ x : ℝ, let z := (x:ℂ)-W.η;
      FirstRegular W z → J.F (-1) 2 z ≠ 0 → J.F 1 2 z ≠ 0 →
        J.Fb (-1) 2 z / J.F (-1) 2 z + plus W z -
          (J.Fb 1 2 z / J.F 1 2 z + minus W z) = scale * T x) :
    Nonempty (J.FirstRow (plus W) (minus W) (difference_meromorphic W)) := by
  let A := (J.form (plus W - minus W) (difference_meromorphic W) 2).residual
  let U := {z | FirstRegular W z ∧ AnalyticAt ℂ A z}
  let f := fun z => J.F (-1) 2 z * J.F 1 2 z
  have hu : U ∈ codiscrete ℂ := (first_often hw).and
    ((h.global hw).residual (difference_meromorphic W) (Away.difference W) 2)
  have ha : AnalyticOnNhd ℂ f U := by
    intro z hz
    exact ((h.pair (show (-1:ℤ) ≤ 2 by decide) hz.1.1 hz.1.2.2.2).1).mul
      (h.pair (show (1:ℤ) ≤ 2 by decide) hz.1.2.2.1 hz.1.2.2.2).1
  have hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 := by
    filter_upwards [J.nonzero (show (-1:ℤ) < 2 by decide) (by decide) (by decide),
      J.nonzero (show (1:ℤ) < 2 by decide) (by decide) (by decide)] with z h₁ h₂
    exact mul_ne_zero h₁ h₂
  obtain ⟨x,hx,hf⟩ := point_on_line hu ha hne (-W.η)
  rw [← sub_eq_add_neg] at hx hf
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hf
  exact ⟨⟨U,connected hu,nhdsNE_le_codiscrete 0 hu,fun _ hz => hz.2,x,T,ht x,scale,hn,
    hx,hl,hr,he x hx.1 hl hr⟩⟩
end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.first_often
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.first_of_positive
end XXZ.AnnalsGibbs.Distinct
end

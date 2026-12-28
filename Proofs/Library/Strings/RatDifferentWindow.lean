import StringsIX.RatDifferentModel
import StringsIX.RatDifferentDerivative
import StringsIX.RatDifferentInterval
import StringsIX.RatDifferentShape

/-! Continue two actual rows to the same coordinate. The new
candidate singularity is at δ = 0 and is regular for the earlier
row. The common domain is constructed from the endpoint factors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Shape
open Impurity
variable {W : Q.Weights} {J : Impurity W.η} {s q : Shape}
variable {T S : ℝ → ℝ} {l r t : ℝ}

def Determinant (s : Shape) {η : ℂ} (J : Impurity η) :=
  ∀ᶠ z in 𝓝[≠] (0:ℂ), J.F (-1) s.d z * J.F 1 s.v z - J.F (-1) s.v z * J.F 1 s.d z =
    -J.F s.v s.d z * J.F (-1) 1 z

theorem translate_analytic (h : J.Endpoints) {z c : ℂ} (hs : q.regular W (z+c)) :
    AnalyticAt ℂ (fun w => q.N J (w+c)) z ∧ AnalyticAt ℂ (fun w => q.R J (w+c)) z := by
  have hf : AnalyticAt ℂ (fun w => w+c) z := analyticAt_id.add analyticAt_const
  exact ⟨(analytic h hs).1.comp (f:=fun w => w+c) (x:=z) hf,
    (analytic h hs).2.comp (f:=fun w => w+c) (x:=z) hf⟩

theorem not_proportional (hw : W.s W.η ≠ 0) (h : J.Endpoints)
    (hs : s.Realizes J T) (hq : q.Realizes J S)
    (hearlier : q.regular W (q.center W.η - s.center W.η))
    (hfamily : J.Family t (plus W) (minus W))
    (hχ : t = 0 → ∃ z : ℝ, J.Constant (|z|/2))
    (first : t ≠ 0 → Nonempty (J.FirstRow (plus W) (minus W) (difference_meromorphic W)))
    (hdet : t ≠ 0 → s.Determinant J)
    (hlr : l < r) (k : ℝ) : ¬ ∀ x ∈ Set.Ioo l r, T x = k * S x := by
  let p := s.center W.η
  let c := q.center W.η - p
  let U := {z | s.regular W z ∧ q.regular W (z+c)}
  have hu : U ∈ codiscrete ℂ :=
    inter_mem (s.regular_often hw) (shifted_domain (q.regular_often hw) c)
  obtain ⟨a,b,hab,hsub,hU⟩ := interval hu p hlr
  let R₁ : Row T p a b U :=
    { N := s.N J
      D := s.R J
      hN := fun z hz => (analytic h hz.1).1
      hD := fun z hz => (analytic h hz.1).2
      line := fun x hx => hs x (hU x hx).1 }
  let R₂ : Row S p a b U :=
    { N := fun z => q.N J (z+c)
      D := fun z => q.R J (z+c)
      hN := fun z hz => (translate_analytic h hz.2).1
      hD := fun z hz => (translate_analytic h hz.2).2
      line := by
        intro x hx
        have hv := (hU x hx).2
        have he : (x:ℂ) + p + c = x + q.center W.η := by unfold c; ring
        rw [he] at hv ⊢
        exact hq x hv }
  have h₀ : U ∈ 𝓝[≠] (0:ℂ) := nhdsNE_le_codiscrete 0 hu
  have hq₀ : q.regular W (0+c) := by rw [zero_add];exact hearlier
  have hn : AnalyticAt ℂ R₂.N 0 := (translate_analytic h hq₀).1
  have hd : AnalyticAt ℂ R₂.D 0 := (translate_analytic h hq₀).2
  intro he
  have he' : ∀ x ∈ Set.Ioo a b, T x = k * S x := fun x hx => he x (hsub hx)
  have hp := hfamily.plucker
  by_cases ht : t = 0
  · obtain ⟨w,hc⟩ := hχ ht
    rw [ht,ofReal_zero] at hp
    exact at_zero hw hab (connected hu) h₀ hU R₁ R₂ hn hd
      (q.constant_nonzero hc (by positivity) _) s.hv s.v_lt s.D_lt hp (s.formula J) w hc k he'
  obtain ⟨hf⟩ := first ht
  have hnz : ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), R₂.D z = 0 := by
    intro hz
    obtain ⟨z,h₁,h₂⟩ := ((shifted_nonzero h hw hearlier).and hz).exists
    exact h₁ h₂
  exact away_from_zero hw (ofReal_ne_zero.mpr ht) hab (connected hu) h₀ hU R₁ R₂
    hn.meromorphicAt hd.meromorphicAt hnz s.hv s.v_lt s.D_lt hp (s.formula J) hf
    (fun j _ => (h.global hw).region (difference_meromorphic W) (Away.difference W) (j+1))
    (hdet ht) k he'

end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.Shape.translate_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.not_proportional
end XXZ.AnnalsGibbs.Distinct
end

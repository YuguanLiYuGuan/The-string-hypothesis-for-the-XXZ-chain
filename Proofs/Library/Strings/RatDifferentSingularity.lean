import StringsIX.RatDifferentThermal

/-! At b ≠ 0 the continued quotient of the four factors is not
meromorphic at the newest endpoint. Zeros of its denominator may
accumulate there. On the punctured disk use continuity separately
at each point to recover the cross product after division. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
namespace Shape
variable {W : Q.Weights} {t : ℝ} {P : Source W t} {J : Impurity W.η} (s : Shape)

private theorem recover {n d : ℂ → ℂ} {z : ℂ} (hn : ContinuousAt n z)
    (hd : ContinuousAt d z) (hq : ContinuousAt (fun x => n x / d x) z)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), d (w+z) ≠ 0) :
    n z = n z / d z * d z := by
  have hl : Tendsto (fun w => w+z) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
    simpa using ((shift_ne 0 z).mono_right nhdsWithin_le_nhds)
  have he : ((fun x => n x / d x * d x) ∘ (fun w => w+z)) =ᶠ[𝓝[≠] (0:ℂ)]
      n ∘ (fun w => w+z) := h.mono fun w hw => div_mul_cancel₀ _ hw
  exact tendsto_nhds_unique (hn.tendsto.comp hl) (((hq.mul hd).tendsto.comp hl).congr' he)

theorem represents_quotient (h : J.Endpoints) (hw : W.s W.η ≠ 0)
    (hm : MeromorphicAt (fun z => s.N J z / s.R J z) 0) :
    Represents (s.N J) (s.R J) (fun z => s.N J z / s.R J z) := by
  filter_upwards [(s.regular_often hw).filter_mono (nhdsNE_le_codiscrete 0),
    hm.eventually_analyticAt] with z hz hh
  obtain ⟨h₁,h₂⟩ := analytic h hz
  exact recover (n:=s.N J) (d:=s.R J) h₁.continuousAt h₂.continuousAt hh.continuousAt
    (shifted_nonzero h hw hz)

theorem not_meromorphic (hw : Separated W 0) (h : P.Identities) (ht : t ≠ 0)
    {scale : ℂ} (hn : scale ≠ 0) {T : ℝ → ℝ} (ht₁ : ∀ x, 0 < T x)
    (he : (firstShape hn).Equation P T) :
    ¬ MeromorphicAt (fun z => s.N (P.impurity hw) z / s.R (P.impurity hw) z) 0 := by
  intro hm
  let J := P.impurity hw
  have hP := (h.family hw).plucker
  have hE := P.endpoints hw
  obtain ⟨first⟩ := h.first hw hn ht₁ (he.realizes hw)
  have hi : PowerIndependent (exponential (plus W) (minus W) t) :=
    gap_independent W hw.nonzero (ofReal_ne_zero.mpr ht)
  have hv := s.hv
  have hd := s.v_lt.trans s.D_lt
  have hh := ((s.formula J).comparison hv s.v_lt s.D_lt hP (difference_meromorphic W)).regular_of_represents
    hm (s.represents_quotient hE hw.nonzero hm)
  refine Form.different (J.form (plus W - minus W) (difference_meromorphic W)) hi first.initial
    (fun j hj => hP.shift _ (minus_meromorphic W) (translated_difference W _) hj
      ((hE.global hw.nonzero).region (difference_meromorphic W) (Away.difference W) (j+1)))
    hv hd (J.F (-1) 1) (J.F s.v s.d) (J.nonzero (by decide) (by decide) (by decide))
    (J.nonzero (by omega) (by omega) (by omega)) ?_ hh
  simpa only [Determinant,J,form,max_eq_left (show 1 ≤ s.d by omega),max_eq_left (show 1 ≤ s.v by omega)] using
    h.determinant hw s

end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.Shape.represents_quotient
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.not_meromorphic
end XXZ.AnnalsGibbs.Distinct
end

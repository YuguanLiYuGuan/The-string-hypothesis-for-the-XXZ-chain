import StringsIX.OppBulk
import StringsIX.CompactIXCited

/-! Opposite shifts in an arbitrary admissible easy-plane strip. At
the last node no nonsingularity of the last quantum integer is used.
All norms in the estimate use the field used for the centring. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion XXZ.StringsIX.Returns
variable {phaseBit : Bool} {t x y : ℝ}

theorem strict_caps (b z Δ : ℝ) (ha : PassNorm.Admissible (M+1) phaseBit t y)
    (hx : x ≠ 0) (hp : Interior (M+1) (anisotropy t)) :
    ∃ B K δ : ℝ, ∀ᶠ w in 𝓝 z, Caps hp (point (M+1) phaseBit t x y) b w Δ B K δ := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C,hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y:=b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y:=Δ))
  obtain ⟨W,g,hW,hg,hw⟩ := ScalarQuotient.compact_free_decay (M:=M)
    (show Continuous (fun _ : Unit => t) from continuous_const)
    (show Continuous (fun _ : Unit => x) from continuous_const)
    (show Continuous (fun _ : Unit => y) from continuous_const)
    (fun _ => ha) (fun _ => hx) hρ
  obtain ⟨R,hR,hn⟩ := admissible_pair ha hx
  refine caps_of_decay hp hR ?_ hW hg ?_
  · intro n σ i j
    rw [pass0_eq]
    exact hn n σ i j
  · have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hz] with w hw'
    exact hw () ⟨w,hw'⟩

def strictMean (ha : PassNorm.Admissible (M+1) phaseBit t y)
    (x b Δ z : ℝ) : ℂ :=
  centre (Product.Recovery.interior_nonzero ha.positive)
    (point (M+1) phaseBit t x y) b Δ z

theorem strict_estimate (hu : uniformBulk b z Δ)
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0) :
    let v := point (M+1) phaseBit t x y
    let η := anisotropy t
    let G := Spin.scalar (M+1) η v
    ContinuousAt (strictMean ha x b Δ) z ∧
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → ∀ (r : Bool) i j,
      Both (rootAt b w Δ)
        (Opp.error (M+1) n η v G (strictMean ha x b Δ w) (Product.order r n) i j)
        (C * Real.sqrt (n+1)) := by
  let hp : Interior (M+1) (anisotropy t) := Product.Recovery.interior_nonzero ha.positive
  obtain ⟨B,K,δ,hc⟩ := strict_caps b z Δ ha hx hp
  let v := point (M+1) phaseBit t x y
  have hv : v.re ≠ 0 := by simp [v,point,anisotropy,hx]
  have hg : Spin.scalar (M+1) (anisotropy t) v ≠ 0 :=
    by
      have he := Spin.factor_pos (M+1) (η:=anisotropy t) (v:=v)
        (by simp [anisotropy]) hv
      intro hz
      simp [Spin.factor,hz] at he
  obtain ⟨hc₁,C,hc₂⟩ := uniform_centre hu hc hg
  refine ⟨hc₁,C,?_⟩
  filter_upwards [hc₂] with w hw n hn r i j
  have h := hw n hn i j
  cases r
  · exact h
  have he := error_reflection (M+1) n (anisotropy t) v
    (Spin.scalar (M+1) (anisotropy t) v) (strictMean ha x b Δ w) i j b w Δ
  exact ⟨he.2.1.le.trans h.fwd,he.2.2.le.trans h.adj⟩

#print axioms strict_caps
#print axioms strict_estimate
end XXZ.StringsIX.Resonance.Opp
end

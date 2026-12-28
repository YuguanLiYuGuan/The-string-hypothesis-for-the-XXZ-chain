/-
The Fubini and Haar measure argument adapts Mathlib's
Analysis/Calculus/LineDeriv/IntegrationByParts.lean (4.36.0).
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license.
Changes: real scalar products on the complex plane, excluding countably
many singular points in the first factor. Entire vertical lines hitting
one of the exceptional points are discarded in the outer integral.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import StringsIX.SelectDerivative

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open MeasureTheory Measure Set Complex Topology
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000

section Vertical
variable {f f' g g' : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}

theorem vertical_parts
    (h₁ : Integrable (fun x => f' x * g x) ((volume : Measure ℝ).prod volume))
    (h₂ : Integrable (fun x => f x * g' x) ((volume : Measure ℝ).prod volume))
    (h₃ : Integrable (fun x => f x * g x) ((volume : Measure ℝ).prod volume))
    (hs : s.Countable)
    (hf : ∀ x ∉ s, HasLineDerivAt ℝ f (f' x) x (0,1))
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x (0,1)) :
    (∫ x, f x * g' x ∂((volume : Measure ℝ).prod volume)) =
      -(∫ x, f' x * g x ∂((volume : Measure ℝ).prod volume)) := by
  have ha : ∀ᵐ r : ℝ ∂volume, r ∉ Prod.fst '' s := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hx => not_not.mp hx)
      ((hs.image Prod.fst).measure_zero (volume : Measure ℝ))
  rw [integral_prod _ h₂,integral_prod _ h₁,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha,h₁.prod_right_ae,h₂.prod_right_ae,h₃.prod_right_ae]
    with r hr h₁r h₂r h₃r
  have hfr (t : ℝ) : HasDerivAt (fun u => f (r,u)) (f' (r,t)) t := by
    have hx : (r,t) ∉ s := fun h => hr ⟨(r,t),h,rfl⟩
    convert! (hf (r,t) hx).scomp_of_eq t ((hasDerivAt_id t).add (hasDerivAt_const t (-t)))
      (by simp) <;> simp
  have hgr (t : ℝ) : HasDerivAt (fun u => g (r,u)) (g' (r,t)) t := by
    convert! (hg (r,t)).scomp_of_eq t ((hasDerivAt_id t).add (hasDerivAt_const t (-t)))
      (by simp) <;> simp
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=fun t => f (r,t)) (v:=fun t => g (r,t)) (u':=fun t => f' (r,t))
    (v':=fun t => g' (r,t)) (fun t _ => hfr t) (fun t _ => hgr t) h₂r h₁r h₃r

theorem haar_parts {ν : Measure (ℝ × ℝ)} [IsAddHaarMeasure ν]
    (h₁ : Integrable (fun x => f' x * g x) ν)
    (h₂ : Integrable (fun x => f x * g' x) ν)
    (h₃ : Integrable (fun x => f x * g x) ν)
    (hs : s.Countable)
    (hf : ∀ x ∉ s, HasLineDerivAt ℝ f (f' x) x (0,1))
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x (0,1)) :
    (∫ x, f x * g' x ∂ν) = -(∫ x, f' x * g x ∂ν) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have H : μ = addHaarScalarFactor μ ν • ν := isAddLeftInvariant_eq_smul _ _
  have ha : Integrable (fun x => f' x * g x) μ := by rw [H]; exact h₁.smul_measure_nnreal
  have hb : Integrable (fun x => f x * g' x) μ := by rw [H]; exact h₂.smul_measure_nnreal
  have hc : Integrable (fun x => f x * g x) μ := by rw [H]; exact h₃.smul_measure_nnreal
  have he : (∫ x, f x * g' x ∂μ) = -(∫ x, f' x * g x ∂μ) :=
    vertical_parts ha hb hc hs hf hg
  rw [isAddLeftInvariant_eq_smul ν μ]
  simp [he]

end Vertical

/-- Integration by parts with at most countably many exceptional points
in the first factor. An area-null exceptional set alone would not suffice. -/
theorem parts {f f' g g' : ℂ → ℝ} {s : Set ℂ} {v : ℂ}
    (h₁ : Integrable (fun x => f' x * g x))
    (h₂ : Integrable (fun x => f x * g' x))
    (h₃ : Integrable (fun x => f x * g x))
    (hs : s.Countable) (hf : ∀ x ∉ s, HasLineDerivAt ℝ f (f' x) x v)
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v) :
    (∫ x, f x * g' x) = -(∫ x, f' x * g x) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have ha : ∀ᵐ z : ℂ ∂volume, z ∉ s := by
      rw [ae_iff]
      simpa using hs.measure_zero (volume : Measure ℂ)
    have hf' : (fun x => f' x * g x) =ᵐ[volume] fun _ => (0:ℝ) := by
      filter_upwards [ha] with x hx
      rw [(hf x hx).lineDeriv.symm,(hasLineDerivAt_zero (f:=f) (x:=x)).lineDeriv,zero_mul]
    have hg' (x : ℂ) : g' x = 0 := by
      rw [(hg x).lineDeriv.symm,(hasLineDerivAt_zero (f:=g) (x:=x)).lineDeriv]
    rw [integral_congr_ae hf']
    simp [hg']
  let A := equivRealProdCLM
  obtain ⟨M,hM⟩ : ∃ M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), M (A v) = (0,1) := by
    apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
    · simpa using hv
    · simp
  let L := A.trans M
  have hL : L v = (0,1) := hM
  let ν : Measure (ℝ × ℝ) := Measure.map L volume
  have ht (x : ℝ × ℝ) (t : ℝ) : L.symm (x + t • ((0,1) : ℝ × ℝ)) =
      L.symm x + t • v := by rw [← hL]; simp
  suffices h : (∫ x, f (L.symm x) * g' (L.symm x) ∂ν) =
      -(∫ x, f' (L.symm x) * g (L.symm x) ∂ν) by
    have hv' : (volume : Measure ℂ) = Measure.map L.symm ν := by
      simp [ν,Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
    have he : IsClosedEmbedding L.symm := L.symm.toHomeomorph.isClosedEmbedding
    simpa [hv',he.integral_map] using h
  have he : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  apply haar_parts (f:=fun x => f (L.symm x)) (g:=fun x => g (L.symm x))
    (f':=fun x => f' (L.symm x)) (g':=fun x => g' (L.symm x)) _ _ _ (hs.image L)
  · intro x hx
    have hn : L.symm x ∉ s := fun h => hx ⟨_,h,L.apply_symm_apply x⟩
    simpa only [HasLineDerivAt,ht] using hf (L.symm x) hn
  · intro x
    simpa only [HasLineDerivAt,ht] using hg (L.symm x)
  · simpa [ν,he.integrable_map_iff,Function.comp_def] using h₁
  · simpa [ν,he.integrable_map_iff,Function.comp_def] using h₂
  · simpa [ν,he.integrable_map_iff,Function.comp_def] using h₃

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.vertical_parts
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.haar_parts
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.parts
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end

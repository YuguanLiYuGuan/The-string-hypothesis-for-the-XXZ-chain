import StringsIX.SampleIXDual
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! At the resonant parameter only the entries that are differentiable
there are used. The derivative on this subspace is complex-linear, even
though the independent variable and the differentiation are real.
A sequence of distinct admissible points converging to a suffices. -/
noncomputable section
namespace XXZ.StringsIX.SampleIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 270000

open Module

variable {a : ℝ} {S : Set ℝ} {F : ℝ → ℂ}

def differentiableSpace (a : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | DifferentiableAt ℝ f a}
  zero_mem' := differentiableAt_const _
  add_mem' h k := DifferentiableAt.add h k
  smul_mem' c _ h := DifferentiableAt.const_smul h c

abbrev atPoint (W : Submodule ℂ (ℝ → ℂ)) (a : ℝ) := W ⊓ differentiableSpace a

def pointValue (V : Submodule ℂ (ℝ → ℂ)) (x : ℝ) : Dual ℂ V where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pointDeriv (W : Submodule ℂ (ℝ → ℂ)) (a : ℝ) : Dual ℂ (atPoint W a) where
  toFun f := deriv f.val a
  map_add' f g := deriv_add (show DifferentiableAt ℝ f.val a from f.property.2)
    (show DifferentiableAt ℝ g.val a from g.property.2)
  map_smul' c f := deriv_const_smul c (show DifferentiableAt ℝ f.val a from f.property.2)

theorem zero_value_deriv (hs : ∃ᶠ x in 𝓝[≠] a, x ∈ S)
    (hf : DifferentiableAt ℝ F a) (hz : ∀ x ∈ S, F x = 0) :
    F a = 0 ∧ deriv F a = 0 := by
  have h₀ : F a = 0 := tendsto_nhds_unique_of_frequently_eq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    (hs.mono fun x hx => hz x hx)
  refine ⟨h₀,tendsto_nhds_unique_of_frequently_eq hf.hasDerivAt.tendsto_slope
    tendsto_const_nhds (hs.mono ?_)⟩
  intro x hx
  simp only [slope_def_module,hz x hx,h₀,sub_self,smul_zero]

theorem frequently_off_center (hs : ∃ᶠ x in 𝓝[≠] a, x ∈ S) :
    ∃ᶠ x in 𝓝[≠] a, x ∈ S \ {a} :=
  hs.and_eventually (show ∀ᶠ x in 𝓝[≠] a, x ∈ ({a} : Set ℝ)ᶜ from self_mem_nhdsWithin)

/-- Node count, exclusion of the center and a joint formula for both
the value and the derivative. Neither the nodes nor the coefficients
depend on the function selected later. -/
theorem value_deriv_samples (hs : ∃ᶠ x in 𝓝[≠] a, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (s : Finset ℝ) (b c : ℝ → ℂ), (∀ x ∈ s, x ∈ S ∧ x ≠ a) ∧
      s.card ≤ finrank ℂ W ∧ ∀ F : ℝ → ℂ, F ∈ W → DifferentiableAt ℝ F a →
        F a = ∑ x ∈ s, b x * F x ∧ deriv F a = ∑ x ∈ s, c x * F x := by
  let V := atPoint W a
  obtain ⟨s,hs',hc,hK⟩ := sample_forms (pointValue V) (S \ {a})
  have hv (f : V) (hz : ∀ x ∈ S \ {a}, pointValue V x f = 0) :
      pointValue V a f = 0 ∧ pointDeriv W a f = 0 :=
    zero_value_deriv (frequently_off_center hs) (F:=f.val) f.property.2 hz
  obtain ⟨b,hb⟩ := hK (pointValue V a) (fun f hz => (hv f hz).1)
  obtain ⟨c,hd⟩ := hK (pointDeriv W a) (fun f hz => (hv f hz).2)
  refine ⟨s,b,c,hs',hc.trans (Submodule.finrank_mono (show V ≤ W from inf_le_left)),?_⟩
  intro F hF hdF
  let f : V := ⟨F,hF,hdF⟩
  exact ⟨hb f,hd f⟩

theorem deriv_samples_of_frequently (hs : ∃ᶠ x in 𝓝[≠] a, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (s : Finset ℝ) (c : ℝ → ℂ), (∀ x ∈ s, x ∈ S ∧ x ≠ a) ∧
      s.card ≤ finrank ℂ W ∧ ∀ F : ℝ → ℂ, F ∈ W → DifferentiableAt ℝ F a →
        deriv F a = ∑ x ∈ s, c x * F x := by
  obtain ⟨s,_,c,hs',hc,he⟩ := value_deriv_samples hs W
  exact ⟨s,c,hs',hc,fun F hF hd => (he F hF hd).2⟩

theorem deriv_samples (hs : ∀ᶠ x in 𝓝[≠] a, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (s : Finset ℝ) (c : ℝ → ℂ), (∀ x ∈ s, x ∈ S) ∧
      ∀ F : ℝ → ℂ, F ∈ W → DifferentiableAt ℝ F a →
        deriv F a = ∑ x ∈ s, c x * F x := by
  obtain ⟨s,c,hs',_,he⟩ := deriv_samples_of_frequently hs.frequently W
  exact ⟨s,c,fun x hx => (hs' x hx).1,he⟩

#print axioms XXZ.StringsIX.SampleIX.zero_value_deriv
#print axioms XXZ.StringsIX.SampleIX.frequently_off_center
#print axioms XXZ.StringsIX.SampleIX.value_deriv_samples
#print axioms XXZ.StringsIX.SampleIX.deriv_samples_of_frequently
#print axioms XXZ.StringsIX.SampleIX.deriv_samples
end XXZ.StringsIX.SampleIX
end

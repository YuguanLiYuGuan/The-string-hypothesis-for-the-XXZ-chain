import StringsIX.SampleIXDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-! Entrywise application of the scalar formula. The matrix sizes are
quantified after the nodes and the coefficients, so they may change
with chain length. The entrywise identity is independent of a matrix
norm. For the HasDerivAt statement we use the product topology. -/
noncomputable section
namespace XXZ.StringsIX.SampleIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 270000

variable {a : ℝ} {S : Set ℝ} {W : Submodule ℂ (ℝ → ℂ)}
    {s : Finset ℝ} {c : ℝ → ℂ} {m n : Type*}

def Formula (a : ℝ) (W : Submodule ℂ (ℝ → ℂ)) (s : Finset ℝ) (c : ℝ → ℂ) : Prop :=
  ∀ F : ℝ → ℂ, F ∈ W → DifferentiableAt ℝ F a → deriv F a = ∑ x ∈ s, c x * F x

def entryDeriv (F : ℝ → Matrix m n ℂ) (a : ℝ) : Matrix m n ℂ :=
  Matrix.of fun i j => deriv (fun x => F x i j) a

theorem Formula.entries (h : Formula a W s c) (F : ℝ → Matrix m n ℂ)
    (hw : ∀ i j, (fun x => F x i j) ∈ W)
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => F x i j) a) :
    entryDeriv F a = ∑ x ∈ s, c x • F x := by
  ext i j
  simp only [entryDeriv,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact h _ (hw i j) (hd i j)

/-- A finite family of different entry spaces can use one set of nodes
and one formula on their sum. -/
theorem formula_iSup {ι : Type*} [Finite ι] (hs : ∃ᶠ x in 𝓝[≠] a, x ∈ S)
    (V : ι → Submodule ℂ (ℝ → ℂ)) [∀ i, FiniteDimensional ℂ (V i)] :
    ∃ (s : Finset ℝ) (c : ℝ → ℂ), (∀ x ∈ s, x ∈ S ∧ x ≠ a) ∧
      s.card ≤ Module.finrank ℂ (⨆ i, V i : Submodule ℂ (ℝ → ℂ)) ∧
      Formula a (⨆ i, V i) s c := by
  exact deriv_samples_of_frequently hs (⨆ i, V i)

theorem Formula.mono {V : Submodule ℂ (ℝ → ℂ)}
    (h : Formula a W s c) (hv : V ≤ W) : Formula a V s c :=
  fun f hf => h f (hv hf)

variable [Fintype n]

theorem hasDerivAt_entries (F : ℝ → Matrix m n ℂ)
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => F x i j) a) :
    HasDerivAt F (entryDeriv F a) a := by
  have h : HasDerivAt (fun x i j => F x i j)
      (fun i j => deriv (fun x => F x i j) a) a :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hd i j).hasDerivAt
  exact h

theorem Formula.matrix (h : Formula a W s c) (F : ℝ → Matrix m n ℂ)
    (hw : ∀ i j, (fun x => F x i j) ∈ W)
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => F x i j) a) :
    HasDerivAt F (∑ x ∈ s, c x • F x) a := by
  rw [← h.entries F hw hd]
  exact hasDerivAt_entries F hd

open scoped Matrix.Norms.Elementwise

theorem matrix_samples (hs : ∀ᶠ x in 𝓝[≠] a, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (s : Finset ℝ) (c : ℝ → ℂ), (∀ x ∈ s, x ∈ S ∧ x ≠ a) ∧
      s.card ≤ Module.finrank ℂ W ∧
      ∀ {m n : Type} [Fintype m] [Fintype n] (F : ℝ → Matrix m n ℂ),
        (∀ i j, (fun x => F x i j) ∈ W) →
        (∀ i j, DifferentiableAt ℝ (fun x => F x i j) a) →
        deriv F a = ∑ x ∈ s, c x • F x := by
  obtain ⟨s,c,h₁,h₂,h₃⟩ := deriv_samples_of_frequently hs.frequently W
  refine ⟨s,c,h₁,h₂,?_⟩
  intro m n _ _ F hw hd
  exact (Formula.matrix h₃ F hw hd).deriv

#print axioms XXZ.StringsIX.SampleIX.Formula.entries
#print axioms XXZ.StringsIX.SampleIX.formula_iSup
#print axioms XXZ.StringsIX.SampleIX.Formula.mono
#print axioms XXZ.StringsIX.SampleIX.hasDerivAt_entries
#print axioms XXZ.StringsIX.SampleIX.Formula.matrix
#print axioms XXZ.StringsIX.SampleIX.matrix_samples
end XXZ.StringsIX.SampleIX
end

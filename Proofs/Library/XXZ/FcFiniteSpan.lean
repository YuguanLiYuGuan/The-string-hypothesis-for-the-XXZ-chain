import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Complex.Basic

/-! Finite-dimensional spans of families of complex-valued functions. -/
noncomputable section
namespace XXZ.Step37

/-- The functions obtained by varying the parameter lie in a single finite-dimensional subspace. -/
def HasFiniteSpan {U α : Type*} (f : U → α → ℂ) : Prop :=
  ∃ V : Submodule ℂ (α → ℂ), V.FG ∧ ∀ u, f u ∈ V

namespace HasFiniteSpan
variable {U α : Type*} {f g : U → α → ℂ}

theorem fixed (v : α → ℂ) : HasFiniteSpan (fun _ : U => v) :=
  ⟨_, Submodule.fg_span_singleton v, fun _ => Submodule.mem_span_singleton_self v⟩

theorem separated (c : U → ℂ) (v : α → ℂ) :
    HasFiniteSpan (fun u a => c u * v a) :=
  ⟨_, Submodule.fg_span_singleton v, fun u => Submodule.mem_span_singleton.mpr ⟨c u, rfl⟩⟩

theorem add (hf : HasFiniteSpan f) (hg : HasFiniteSpan g) :
    HasFiniteSpan (fun u a => f u a + g u a) := by
  obtain ⟨V,hV,hf⟩ := hf
  obtain ⟨W,hW,hg⟩ := hg
  exact ⟨_, hV.sup hW, fun u => Submodule.mem_sup.mpr ⟨_, hf u, _, hg u, rfl⟩⟩

theorem mul (hf : HasFiniteSpan f) (hg : HasFiniteSpan g) :
    HasFiniteSpan (fun u a => f u a * g u a) := by
  obtain ⟨V,hV,hf⟩ := hf
  obtain ⟨W,hW,hg⟩ := hg
  exact ⟨_, hV.mul hW, fun u => Submodule.mul_mem_mul (hf u) (hg u)⟩

theorem sum {ι : Type*} (s : Finset ι) (p : ι → U → α → ℂ)
    (hp : ∀ i, HasFiniteSpan (p i)) :
    HasFiniteSpan (fun u a => ∑ i ∈ s, p i u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fixed _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

end HasFiniteSpan
end XXZ.Step37

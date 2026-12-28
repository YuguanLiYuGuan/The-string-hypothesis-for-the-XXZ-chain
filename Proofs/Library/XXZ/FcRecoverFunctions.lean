import XXZ.FcFiniteSpan
import XXZ.FcWronskian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Ordered expressions and finite-dimensional interpolation.
Within a finite-dimensional subspace of functions on any set of solutions,
pointwise limits of polynomial expressions are again polynomial expressions.
In particular the expression produced uses only finitely many samples. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open FcWronskian

variable {α U κ : Type*}

/-- Polynomial functions in the available observations. An expression
keeps its multiplication order for the later matrix substitution. -/
def observedSpace (X : α → κ → ℂ) : Submodule ℂ (α → ℂ) where
  carrier := {f | ∃ p : FcExpr κ, ∀ a, p.eval (X a) = f a}
  zero_mem' := ⟨.const 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨.add p q, fun a => congrArg₂ (· + ·) (hp a) (hq a)⟩
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    exact ⟨.mul (.const c) p, fun a => congrArg (c * ·) (hp a)⟩

def Observed (X : α → κ → ℂ) (f : U → α → ℂ) : Prop :=
  HasFiniteSpan f ∧ ∀ u, f u ∈ observedSpace X

namespace Observed
variable {X : α → κ → ℂ} {f g : U → α → ℂ}

theorem scalar (X : α → κ → ℂ) (c : U → ℂ) :
    Observed X (fun u _ => c u) := by
  refine ⟨?_, fun u => ⟨.const (c u), fun _ => rfl⟩⟩
  simpa only [mul_one] using HasFiniteSpan.separated c (fun _ : α => 1)

theorem coord (X : α → κ → ℂ) (i : κ) : Observed X (fun _ : U => fun a => X a i) :=
  ⟨HasFiniteSpan.fixed _, fun _ => ⟨.var i, fun _ => rfl⟩⟩

theorem add (hf : Observed X f) (hg : Observed X g) :
    Observed X (fun u a => f u a + g u a) :=
  ⟨hf.1.add hg.1, fun u => (observedSpace X).add_mem (hf.2 u) (hg.2 u)⟩

theorem mul (hf : Observed X f) (hg : Observed X g) :
    Observed X (fun u a => f u a * g u a) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro u
  obtain ⟨p,hp⟩ := hf.2 u
  obtain ⟨q,hq⟩ := hg.2 u
  exact ⟨.mul p q, fun a => congrArg₂ (· * ·) (hp a) (hq a)⟩

theorem sub (hf : Observed X f) (hg : Observed X g) :
    Observed X (fun u a => f u a - g u a) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((scalar X (fun _ => -1)).mul hg)

theorem div_const (hf : Observed X f) (c : U → ℂ) :
    Observed X (fun u a => f u a / c u) := by
  simpa only [div_eq_mul_inv] using hf.mul (scalar X (fun u => (c u)⁻¹))

theorem eval_input (z : U → ℂ) (n : ℕ) (v : α → Fin n → ℂ) (b : ℂ)
    (h : ∀ i, Observed X (fun _ : U => fun a => v a i)) :
    Observed X (fun u a => (input n b (v a)).eval (z u)) := by
  induction n with
  | zero =>
    simp only [input, eval_C]
    exact scalar X _
  | succ n ih =>
    simp only [input, eval_add, eval_mul, eval_X, eval_C]
    exact ((scalar X z).mul (ih (fun a i => v a i.succ) (fun i => h i.succ))).add (h 0)

theorem extract (hf : Observed X f) (u : ℝ → U) (b : α → ℂ)
    (hb : ∀ a, Tendsto (fun t => f (u t) a) atTop (𝓝 (b a))) :
    ∃ p : FcExpr κ, ∀ a, p.eval (X a) = b a := by
  obtain ⟨V,hV,hmem⟩ := hf.1
  let : FiniteDimensional ℂ V := Module.Finite.of_fg hV
  let W := V ⊓ observedSpace X
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ V from inf_le_left)
  have ht : Tendsto (fun t => f (u t)) atTop (𝓝 b) := tendsto_pi_nhds.mpr hb
  have h : b ∈ W := W.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun t => ⟨hmem (u t), hf.2 (u t)⟩)
  exact h.2

end Observed
end XXZ.Step37

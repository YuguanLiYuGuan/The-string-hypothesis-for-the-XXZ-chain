import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-! Finite-dimensional real-boundary dependence in eq:Nav.
No degree bound depending on the volume is allowed. The subspace is
over the complex numbers, the boundary derivative over the reals. -/
noncomputable section
namespace XXZ.StringsIX.Sampling
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1100000
variable {I J : Type} {b : ℝ}

def Family (b : ℝ) (F : I → ℝ → ℂ) : Prop :=
  ∃ W : Submodule ℂ (ℝ → ℂ), W.FG ∧ ∀ i, F i ∈ W ∧ DifferentiableAt ℝ (F i) b

namespace Family
variable {F G : I → ℝ → ℂ}

theorem congr (h : Family b F) (e : ∀ i x, F i x = G i x) : Family b G := by
  rwa [← show F = G from funext fun i => funext (e i)]

theorem pre (h : Family b F) (f : J → I) : Family b (fun j => F (f j)) := by
  obtain ⟨W,w,k⟩ := h
  exact ⟨W,w,fun j => k (f j)⟩

theorem fixed {f : ℝ → ℂ} (h : DifferentiableAt ℝ f b) :
    Family b (fun _ : I => f) := by
  refine ⟨Submodule.span ℂ {f},Submodule.fg_span_singleton _,fun _ => ?_⟩
  exact ⟨Submodule.mem_span_singleton_self f,h⟩

theorem const (c : I → ℂ) : Family b (fun i (_ : ℝ) => c i) := by
  let u : ℝ → ℂ := fun _ => 1
  refine ⟨Submodule.span ℂ {u},Submodule.fg_span_singleton _,fun i => ⟨?_,differentiableAt_const _⟩⟩
  exact Submodule.mem_span_singleton.mpr ⟨c i, by ext; simp [u]⟩

theorem add (h : Family b F) (g : Family b G) :
    Family b (fun i x => F i x + G i x) := by
  obtain ⟨W,w,p⟩ := h
  obtain ⟨V,v,q⟩ := g
  exact ⟨W ⊔ V,w.sup v,fun i =>
    ⟨Submodule.add_mem_sup (p i).1 (q i).1,(p i).2.add (q i).2⟩⟩

theorem neg (h : Family b F) : Family b (fun i x => -F i x) := by
  obtain ⟨W,w,p⟩ := h
  exact ⟨W,w,fun i => ⟨W.neg_mem (p i).1,(p i).2.neg⟩⟩

theorem sub (h : Family b F) (g : Family b G) :
    Family b (fun i x => F i x - G i x) :=
  (h.add g.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem mul (h : Family b F) (g : Family b G) :
    Family b (fun i x => F i x * G i x) := by
  obtain ⟨W,w,p⟩ := h
  obtain ⟨V,v,q⟩ := g
  exact ⟨W * V,w.mul v,fun i =>
    ⟨Submodule.mul_mem_mul (p i).1 (q i).1,(p i).2.mul (q i).2⟩⟩

theorem total {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → ℝ → ℂ}
    (h : Family b (fun p : Sigma K => f p.1 p.2)) :
    Family b (fun i x => ∑ k, f i k x) := by
  obtain ⟨W,w,p⟩ := h
  refine ⟨W,w,fun i => ⟨?_,?_⟩⟩
  · dsimp only
    rw [show (fun x => ∑ k, f i k x) = ∑ k, f i k by ext; simp]
    exact Submodule.sum_mem W (fun j _ => (p ⟨i,j⟩).1)
  · exact DifferentiableAt.fun_sum fun j _ => (p ⟨i,j⟩).2

theorem smooth (h : Family b F) (i : I) : DifferentiableAt ℝ (F i) b := by
  obtain ⟨_,_,p⟩ := h
  exact (p i).2

end Family
#print axioms Family.fixed
#print axioms Family.const
#print axioms Family.add
#print axioms Family.mul
#print axioms Family.total
end XXZ.StringsIX.Sampling
end

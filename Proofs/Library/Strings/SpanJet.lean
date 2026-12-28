import StringsIX.SpanFamily

/-! Values and first derivatives along a complex curve. The physical
boundary coordinate remains real. -/
noncomputable section
namespace XXZ.StringsIX.Sampling
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1100000
variable {I J : Type} {b : ℝ}

structure Jet (b : ℝ) (F : I → ℝ → ℂ → ℂ) : Prop where
  diff : ∀ i x, DifferentiableAt ℂ (F i x) 0
  v : Family b (fun i x => F i x 0)
  d : Family b (fun i x => deriv (F i x) 0)

namespace Jet
variable {F G : I → ℝ → ℂ → ℂ}

theorem congr (h : Jet b F) (e : ∀ i x z, F i x z = G i x z) : Jet b G := by
  rwa [← show F = G from funext fun i => funext fun x => funext (e i x)]

theorem pre (h : Jet b F) (f : J → I) : Jet b (fun j => F (f j)) :=
  ⟨fun j => h.diff (f j),h.v.pre f,h.d.pre f⟩

theorem independent (F : I → ℂ → ℂ) (h : ∀ i, DifferentiableAt ℂ (F i) 0) :
    Jet b (fun i _ => F i) :=
  ⟨fun i _ => h i,Family.const (fun i => F i 0),Family.const (fun i => deriv (F i) 0)⟩

theorem const (F : I → ℂ) : Jet b (fun i _ _ => F i) :=
  independent _ fun _ => differentiableAt_const _

theorem boundary {g : ℝ → ℂ} (h : DifferentiableAt ℝ g b) :
    Jet b (fun _ : I => fun x _ => g x) := by
  refine ⟨fun _ _ => differentiableAt_const _,Family.fixed h,?_⟩
  exact (Family.const (b:=b) (fun _ : I => (0:ℂ))).congr (by intros; simp)

theorem add (h : Jet b F) (g : Jet b G) :
    Jet b (fun i x z => F i x z + G i x z) :=
  ⟨fun i x => (h.diff i x).add (g.diff i x),h.v.add g.v,
    (h.d.add g.d).congr fun i x => (deriv_fun_add (h.diff i x) (g.diff i x)).symm⟩

theorem sub (h : Jet b F) (g : Jet b G) :
    Jet b (fun i x z => F i x z - G i x z) :=
  ⟨fun i x => (h.diff i x).sub (g.diff i x),h.v.sub g.v,
    (h.d.sub g.d).congr fun i x => (deriv_fun_sub (h.diff i x) (g.diff i x)).symm⟩

theorem mul (h : Jet b F) (g : Jet b G) :
    Jet b (fun i x z => F i x z * G i x z) :=
  ⟨fun i x => (h.diff i x).mul (g.diff i x),h.v.mul g.v,
    ((h.d.mul g.v).add (h.v.mul g.d)).congr fun i x =>
      (deriv_fun_mul (h.diff i x) (g.diff i x)).symm⟩

theorem inv (h : Jet b F) (hz : ∀ i x, F i x 0 ≠ 0)
    (hv : Family b (fun i x => (F i x 0)⁻¹)) : Jet b (fun i x z => (F i x z)⁻¹) := by
  refine ⟨fun i x => (h.diff i x).inv (hz i x),hv,?_⟩
  refine ((h.d.neg.mul hv).mul hv).congr ?_
  intro i x
  rw [deriv_fun_inv'' (h.diff i x) (hz i x)]
  simp only [div_eq_mul_inv]
  ring

theorem simple {f : ℝ → ℂ → ℂ} (h : Jet b (fun _ : I => f))
    (hz : ∀ x, f x 0 ≠ 0) : Jet b (fun _ : I => fun x z => (f x z)⁻¹) := by
  refine h.inv (fun _ => hz) ?_
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨⊥,Submodule.fg_bot,fun i => isEmptyElim i⟩
  obtain ⟨i⟩ := hi
  exact Family.fixed ((h.v.smooth i).inv (hz b))

theorem total {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → ℝ → ℂ → ℂ}
    (h : Jet b (fun p : Sigma K => f p.1 p.2)) :
    Jet b (fun i x z => ∑ k, f i k x z) := by
  refine ⟨fun i x => DifferentiableAt.fun_sum (fun j _ => h.diff ⟨i,j⟩ x),
    Family.total (f:=fun i j x => f i j x 0) h.v,?_⟩
  refine (Family.total (f:=fun i j x => deriv (f i j x) 0) h.d).congr ?_
  exact fun i x => (deriv_fun_sum (A:=fun j => f i j x) (fun j _ => h.diff ⟨i,j⟩ x)).symm

end Jet
#print axioms Jet.boundary
#print axioms Jet.mul
#print axioms Jet.simple
#print axioms Jet.total
end XXZ.StringsIX.Sampling
end

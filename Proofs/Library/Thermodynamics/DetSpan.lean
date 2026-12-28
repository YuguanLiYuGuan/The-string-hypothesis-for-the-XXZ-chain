import XXZ.PhaseFourDetSpectrum

/-! The analytic representatives actually belong to the specialized
saturated order. Thus a character sees particular homogeneous Q,T,
even at a non-semisimple parameter. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Arithmetic.Axis
variable {n : ℕ} {α : ℂ} {p : Projection n} {χ v : Word n → ℂ}
    {M : ℂ → FcMat n} {f : Line n → ℂ}

theorem AtCenter.in_basis (h : AtCenter α f M) (p : Projection n) :
    p.InBasis α (M α) := by
  let F (z : ℂ) := ∑ i, p.coefficient z (M z) i • p.member z i
  have hA (i : Word n) (a : ℂ) : Entry (fun z => p.member z i) a :=
    fun j k => (Step61.RealPoint.analytic (matrices p.basis i) _ j k).comp
      (f:=fun z => 2*cosh z) (show AnalyticAt ℂ (fun z => 2*cosh z) a by fun_prop)
  have hf : Entry F α := by
    intro j k
    simp only [F,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hx : AnalyticAt ℂ (fun z => 2*cosh z) α := by fun_prop
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (coord_analytic hx (p.forms i) h.2).mul (hA i _ j k)
  have hm : Entries F := by
    intro j k z
    simp only [F,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact MeromorphicAt.fun_sum fun i _ =>
      (Expansion.coord_meromorphic p h.1.1 i z).mul (hA i z j k).meromorphicAt
  have hr (x : ℝ) (hx : 0 < x) : F x = M x := by
    obtain ⟨s,rfl⟩ := Step61.Fixed.Comparison.frame_exists n hx
    obtain ⟨E,hE,he,-⟩ := Projection.real_columns s
    have hw : M s.η ∈ fcAlgebra n (2*cosh s.η) := by
      rw [Projection.project s he h.1]
      exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hE i) _
    exact coord_span _ p.evaluate hw
  have hF : AtCenter α f F := by
    refine ⟨⟨hm,fun a => ?_⟩,hf⟩
    rw [hr a.η a.pos,h.1.2]
  exact hF.eq h

theorem AtCenter.eval (h : AtCenter α f M)
    (he : ∀ i, p.member α i *ᵥ v = χ i • v) :
    EvalAt α v f (p.coefficient α (M α) ⬝ᵥ χ) := by
  refine ⟨M,h,?_⟩
  have hb : (∑ i, p.coefficient α (M α) i • p.member α i) = M α := h.in_basis p
  conv_lhs => lhs;rw [←hb]
  simp only [sum_mulVec,smul_mulVec,he,smul_smul,dotProduct,sum_smul]

theorem Character.solution (h : Character p α χ) (hs : Pivots n α) :
    ∃ (v : Word n → ℂ) (w : Index n → ℂ), v ≠ 0 ∧
      (∀ i, p.member α i *ᵥ v = χ i • v) ∧
      (∀ j, EvalAt α v (fun q => q.w j) (w j)) ∧
      site n (cosh α) w = X^(2*n) := by
  obtain ⟨v,hv,he⟩ := h.physical
  obtain ⟨A,hA⟩ := hs.coordinates
  exact ⟨v,_,hv,he,fun j => (hA j).eval he,
    EvalAt.homogeneous (fun j => (hA j).eval he) hv⟩

end XXZ.Step65.Det

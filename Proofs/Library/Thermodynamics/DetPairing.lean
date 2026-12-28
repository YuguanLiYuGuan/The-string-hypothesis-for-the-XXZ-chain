import XXZ.PhaseFourDetProjection

/-! Step 60 norm §1. The divided-difference determinant of (F)
expressed in two copies of the saturated basis. Its coefficient
matrix is holomorphic at α. The determinant on the spin space
is its determinant times the actual trace determinant. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site Step61.Fixed.Comparison Arithmetic.Axis
variable {n : ℕ} {α : ℂ}

structure Expansion (n : ℕ) (α : ℂ) where
  ι : Type
  finite : Fintype ι
  left : ι → ℂ → FcMat n
  right : ι → ℂ → FcMat n
  a : ι → Line n → ℂ
  b : ι → Line n → ℂ
  first : ∀ k, AtCenter α (a k) (left k)
  second : ∀ k, AtCenter α (b k) (right k)
  pairing : ∀ p q, pairDet p q = ∑ k, a k p * b k q

attribute [local instance] Expansion.finite

theorem Pivots.expansion (h : Pivots n α) : Nonempty (Expansion n α) := by
  obtain ⟨ι,hi,a,b,ha,hb,he⟩ := h.pair
  choose A hA using ha
  choose B hB using hb
  exact ⟨⟨ι,hi,A,B,a,b,hA,hB,he⟩⟩

namespace Expansion
variable (e : Expansion n α) (p : Projection n)

def entries (z : ℂ) : FcMat n :=
  fun i j => ∑ k, p.coefficient z (e.left k z) i * p.coefficient z (e.right k z) j

theorem regular : Entry (e.entries p) α := by
  have hx : AnalyticAt ℂ (fun z => 2*cosh z) α := by fun_prop
  intro i j
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (coord_analytic hx (p.forms i) (e.first k).2).mul
      (coord_analytic hx (p.forms j) (e.second k).2)

theorem coord_meromorphic {A : ℂ → FcMat n} (h : Entries A) (i : Word n) :
    Meromorphic (fun z => p.coefficient z (A z) i) := by
  intro z
  have hp (P : ℚ[X]) : AnalyticAt ℂ (fun z => Series.eval (2*cosh z) P) z := by
    change AnalyticAt ℂ (fun z => Polynomial.eval₂ (algebraMap ℚ ℂ) (2*cosh z) P) z
    simp_rw [←eval_map]
    exact (eval_analytic _ _).comp (f:=fun z => 2*cosh z) (by fun_prop)
  exact MeromorphicAt.fun_sum (fun j _ => MeromorphicAt.fun_sum fun k _ =>
    (h j k z).mul (hp (p.forms i (Matrix.single j k 1))).meromorphicAt)

theorem meromorphic : Entries (e.entries p) := by
  intro i j z
  exact MeromorphicAt.fun_sum (fun k _ =>
    (coord_meromorphic p (e.first k).1.1 i z).mul (coord_meromorphic p (e.second k).1.1 j z))

theorem diagonal_form (s : Frame n) :
    ∃ D : FcMat n, D.det^2 * traceGram (atX p.basis (2*cosh s.η)) = 1 ∧
      e.entries p s.η = D * diagonal (fun j => jdet (s.line j)) * Dᵀ := by
  obtain ⟨D,hD,hd⟩ := p.table s
  refine ⟨D,hD,?_⟩
  have h (i j : Word n) :
      ∑ k, e.a k (s.line i) * e.b k (s.line j) = diagonal (fun j => jdet (s.line j)) i j :=
    (e.pairing _ _).symm.trans (pairDet_frame s i j)
  apply Matrix.ext
  intro i j
  change (∑ k, p.coefficient s.η (e.left k s.η) i * p.coefficient s.η (e.right k s.η) j) = _
  simp_rw [fun k => hd (e.first k).1,fun k => hd (e.second k).1]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_apply]
  simp only [mul_sum,sum_mul,←h,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem on_frame (s : Frame n) {M : ℂ → FcMat n} (h : RealAction jdet M) :
    (M s.η).det = traceGram (atX p.basis (2*cosh s.η)) * (e.entries p s.η).det := by
  obtain ⟨D,hD,hd⟩ := e.diagonal_form p s
  have eq : (M s.η).det = ∏ i, jdet (s.line i) := by
    apply by_columns (W_ne s.basis)
    intro i
    simpa only [W_apply,s.eta_eq,s.v_eq] using h.2 (s.line i)
  rw [hd,det_mul,det_mul,det_transpose,det_diagonal,eq]
  linear_combination -(∏ i, jdet (s.line i)) * hD

theorem continued {M : ℂ → FcMat n} (h : RealAction jdet M) :
    ∃ r : ℂ, r ≠ 0 ∧ (fun z => (M z).det) =ᶠ[𝓝[≠] α]
      (fun z => r * (Arithmetic.polyC (Arithmetic.xxzPoly n)).eval (2*cosh z) *
        (e.entries p z).det) := by
  obtain ⟨r,hr,he⟩ := basis_gram p.basis
  let f (z : ℂ) := r * (Arithmetic.polyC (Arithmetic.xxzPoly n)).eval (2*cosh z)
  have hf : Meromorphic f := fun _ => (analyticAt_const.mul
    ((eval_analytic _ _).comp (f:=fun z => 2*cosh z) (by fun_prop))).meromorphicAt
  have hg := (meromorphic_det h.1).sub (hf.mul (meromorphic_det (e.meromorphic p)))
  refine ⟨r,hr,?_⟩
  have eq (x : ℝ) (hx : 0 < x) :
      (M x).det - f x * (e.entries p x).det = 0 := by
    obtain ⟨s,rfl⟩ := Step61.Fixed.Comparison.frame_exists n hx
    rw [sub_eq_zero,e.on_frame p s h,he]
  exact (Step61.Site.ray hg eq α).mono fun _ hz => sub_eq_zero.mp hz

end Expansion
end XXZ.Step65.Det

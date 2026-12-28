import XXZ.PhaseFourDetSpan

/-! Stacks Project tag 0BWD, specialization of one set of variables
at a character. This calculation reduces the remaining non-real
comparison to nonvanishing of an actual matrix. In particular the
matrix need not be invertible in a non-reduced fibre. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Arithmetic.Axis
variable {n : ℕ} {α : ℂ} {p : Projection n} {χ v : Word n → ℂ}
    {w : Index n → ℂ}

def fixed (α : ℂ) (w : Index n → ℂ) (q : Line n) :=
  ((1/2:ℂ) • (WeightedMap.jacobianAt (coordinate (cosh q.η)) q.w +
    WeightedMap.jacobianAt (coordinate (cosh α)) w)).det

theorem EvalAt.entry (h : ∀ j, EvalAt α v (fun q => q.w j) (w j))
    (i j : Index n) :
    EvalAt α v (fun q => WeightedMap.jacobianAt (coordinate (cosh q.η)) q.w i j)
      (WeightedMap.jacobianAt (coordinate (cosh α)) w i j) := by
  let a := finSumFinEquiv i
  let b := finSumFinEquiv j
  have hp := EvalAt.site_coeff (b:=fun q => q.w + direction b) (c:=w + direction b)
    (fun k => (h k).add (EvalAt.const _)) a.val
  have hm := EvalAt.site_coeff (b:=fun q => q.w - direction b) (c:=w - direction b)
    (fun k => (h k).sub (EvalAt.const _)) a.val
  have e (z : ℂ) (x : Index n → ℂ) : WeightedMap.jacobianAt (coordinate z) x i j =
      J z x a b := by simp [J,a,b]
  simp_rw [e,centered_J]
  exact (hp.sub hm).mul (EvalAt.const _)

theorem EvalAt.fixed (h : ∀ j, EvalAt α v (fun q => q.w j) (w j)) (q : Line n) :
    EvalAt α v (pairDet q) (Det.fixed α w q) := by
  apply EvalAt.det (L:=pairMatrix q)
  intro i j
  exact (EvalAt.const _).mul ((EvalAt.const _).add (EvalAt.entry h i j))

namespace Expansion
attribute [local instance] Expansion.finite
variable (e : Expansion n α)

def weight (p : Projection n) (χ : Word n → ℂ) (k : e.ι) :=
  p.coefficient α (e.right k α) ⬝ᵥ χ

def slice (p : Projection n) (χ : Word n → ℂ) (z : ℂ) :=
  ∑ k, e.weight p χ k • e.left k z

theorem fixed_eq (he : ∀ i, p.member α i *ᵥ v = χ i • v)
    (hw : ∀ j, EvalAt α v (fun q => q.w j) (w j))
    (hv : v ≠ 0) (q : Line n) :
    fixed α w q = ∑ k, e.a k q * e.weight p χ k := by
  have h := EvalAt.fixed hw q
  have hc : pairDet q = fun r => ∑ k, e.a k q * e.b k r := funext (e.pairing q)
  rw [hc] at h
  exact h.eq (EvalAt.sum _ (fun k _ => (EvalAt.const _).mul ((e.second k).eval he))) hv

theorem action (he : ∀ i, p.member α i *ᵥ v = χ i • v)
    (hw : ∀ j, EvalAt α v (fun q => q.w j) (w j)) (hv : v ≠ 0) :
    AtCenter α (fixed α w) (e.slice p χ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j z
    simp only [slice,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact MeromorphicAt.fun_sum (fun k _ => (MeromorphicAt.const _ _).mul ((e.first k).1.1 i j z))
  · intro q
    rw [slice,e.fixed_eq he hw hv q,sum_mulVec,sum_smul]
    exact sum_congr rfl fun k _ => by rw [smul_mulVec,(e.first k).1.2,smul_smul,mul_comm]
  intro i j
  simp only [slice,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ((e.first k).2 i j)

theorem vector (p : Projection n) (χ : Word n → ℂ) :
    e.entries p α *ᵥ χ = ∑ k, e.weight p χ k • p.coefficient α (e.left k α) := by
  funext i
  simp only [mulVec,dotProduct,entries,weight,sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem image (p : Projection n) (χ : Word n → ℂ) :
    p.realize α (e.entries p α *ᵥ χ) = e.slice p χ α := by
  rw [e.vector,map_sum,slice]
  apply sum_congr rfl
  intro k _
  rw [map_smul]
  exact congrArg (e.weight p χ k • ·) (show p.realize α (p.coefficient α (e.left k α)) =
    e.left k α from (e.first k).in_basis p)

end Expansion

/-- Nonvanishing of the divided-difference determinant with one
argument specialized at a joint character. This asks that the
corresponding element is nonzero in the physical representation. -/
def NonzeroAt (n : ℕ) (α : ℂ) :=
  ∀ (v : Word n → ℂ) (w : Index n → ℂ), v ≠ 0 →
    (∀ j, EvalAt α v (fun q => q.w j) (w j)) → site n (cosh α) w = X^(2*n) →
    ∃ M, AtCenter α (fixed α w) M ∧ M α ≠ 0

theorem Pivots.matches (h : Pivots n α) (hn : NonzeroAt n α) :
    (poly n).rootMultiplicity (2*cosh α) =
      (Arithmetic.polyC (Arithmetic.xxzPoly n)).rootMultiplicity (2*cosh α) := by
  obtain ⟨e⟩ := h.expansion
  let p := Projection.actual n
  apply e.matches_of_characters p h
  intro χ hχ hz
  obtain ⟨v,w,hv,he,hw,hs⟩ := hχ.solution h
  obtain ⟨M,hM,hm⟩ := hn v w hv hw hs
  exact hm (by rw [hM.eq (e.action he hw hv),←e.image,hz,map_zero])

end XXZ.Step65.Det

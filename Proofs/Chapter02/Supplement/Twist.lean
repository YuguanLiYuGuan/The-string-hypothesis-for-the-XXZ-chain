import AFEFusion
import Mathlib.LinearAlgebra.Matrix.Kronecker
/- Original eq:R and the statement on diagonal twists following eq:tau. -/
noncomputable section
namespace XXZ.Reading.AFE
open Matrix Step61.Site.Fusion.Spin XXZ.Reading.RLL
open scoped Kronecker
variable {φ : ℂ → ℂ}

def spinPair : Bool × Bool ≃ State 1 where
  toFun v := (if v.1 then 1 else 0,v.2)
  invFun q := (decide (q.1.val = 1),q.2)
  left_inv := by rintro ⟨a,b⟩; cases a <;> rfl
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> rfl

def twoSite (φ : ℂ → ℂ) (η v : ℂ) :=
  (localL φ 1 η v).submatrix spinPair spinPair

/-- Formula for all matrix entries. Only opposite spins can be exchanged. -/
theorem twoSite_apply (hφ : φ = Complex.sinh ∨ φ = Complex.sin ∨ φ = id)
    (η v : ℂ) (i j : Bool × Bool) :
    twoSite φ η v i j =
      (if i = j then (if i.1 = i.2 then φ (v+η) else φ v) else 0) +
      if i.1 ≠ i.2 ∧ i.swap = j then φ η else 0 := by
  have e (p : Bool × Bool) : spinPair p = (if p.1 then 1 else 0,p.2) := rfl
  simp only [twoSite, Matrix.submatrix_apply, e, localL, Matrix.of_apply]
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [depth,opposite,weight_zero hφ, Prod.swap, Fin.ext_iff]

theorem twoSite_zero (hφ : φ = Complex.sinh ∨ φ = Complex.sin ∨ φ = id) (η : ℂ) :
    twoSite φ η 0 = φ η • (Matrix.of fun i j : Bool × Bool => if i.swap = j then (1:ℂ) else 0) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [twoSite_apply hφ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [weight_zero hφ,Prod.swap]

theorem twist_square (hφ : φ = Complex.sinh ∨ φ = Complex.sin ∨ φ = id) (η v : ℂ)
    (d : Bool → ℂ) : Commute (twoSite φ η v) (diagonal d ⊗ₖ diagonal d) := by
  rw [diagonal_kronecker_diagonal]
  change _ * _ = _ * _
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,twoSite_apply hφ]
  by_cases hij : i=j
  · subst j; exact mul_comm _ _
  by_cases h : i.swap=j
  · subst j; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  simp [hij,h]

#print axioms twoSite_zero
#print axioms twist_square
end XXZ.Reading.AFE

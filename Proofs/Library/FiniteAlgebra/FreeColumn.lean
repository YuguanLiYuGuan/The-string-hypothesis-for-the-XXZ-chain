import XXZ.PhaseThreeFreeProjection
import XXZ.PhaseThreeFreeTest

/-! Step 60, free point §§4–5. The constant terms of A and its
spectral derivative on a saturated column are evaluations of the
Slater polynomials. At a zero, the linear coefficient in X is obtained
by compression of the actual derivative of A. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed Direct

variable {n : ℕ} {p : Pairing n}
variable {P M N : Square n ℂ} {a b : ℂ}

def OnColumn (P M : Square n ℂ) (a : ℂ) :=
  Commute P M ∧ ev M * ev P = a • ev P

theorem OnColumn.smul (h : OnColumn P M a) (c : ℂ[X]) :
    OnColumn P (c • M) (c.eval 0 * a) := by
  refine ⟨h.1.smul_right c,?_⟩
  rw [ev_smul,Matrix.smul_mul,h.2,smul_smul]

theorem OnColumn.mul (h : OnColumn P M a) (h' : OnColumn P N b) :
    OnColumn P (M*N) (a*b) := by
  refine ⟨h.1.mul_right h'.1,?_⟩
  rw [map_mul,Matrix.mul_assoc,h'.2,Matrix.mul_smul,h.2,smul_smul,mul_comm a]

theorem OnColumn.value (h : OnColumn P M a) : Projected P M 0 a :=
  Projected.value h.2

private theorem on_eval (T : Matrix (Word n) (Word n) ℂ[X][X]) (f : ℂ[X])
    (h : ∀ j, OnColumn P (T.map fun q => q.coeff j) (f.coeff j)) (z : ℂ) :
    OnColumn P (T.map (eval (C z))) (f.eval z) := by
  let g := fun i : Word n × Word n => (T i.1 i.2).natDegree
  let r := max f.natDegree (univ.sup g) + 1
  have hd : f.natDegree < r := Nat.lt_succ_of_le (le_max_left _ _)
  have hT : T.map (eval (C z)) =
      ∑ j ∈ range r, ((C z)^j) • T.map (fun q => q.coeff j) := by
    apply Matrix.ext
    intro i k
    have he : (T i k).natDegree < r :=
      Nat.lt_succ_of_le ((Finset.le_sup (f := g) (mem_univ (i,k))).trans (le_max_right _ _))
    rw [Matrix.map_apply,eval_eq_sum_range' he,Matrix.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm]
  rw [hT,eval_eq_sum_range' hd]
  constructor
  · show P * _ = _ * P
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun j _ => ((h j).smul (C z ^ j)).1.eq
  · rw [map_sum,Matrix.sum_mul,Finset.sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [((h j).smul (C z ^ j)).2,eval_pow,eval_C,mul_comm (z^j)]

def actual (n : ℕ) (z : ℂ) : Square n ℂ := (transferOver n ℂ).map (eval (C z))

def spectral (n : ℕ) (z : ℂ) : Square n ℂ :=
  ((transferOver n ℂ).map derivative).map (eval (C z))

theorem actual_coeff (n : ℕ) (j : ℕ) : ((transferOver n ℂ).map fun q => q.coeff j) =
    complexPoly (transferCoeff n j) := by
  apply Matrix.ext
  intro i k
  have h := congrArg (fun q : ℂ[X][X] => q.coeff j)
    (transferOver_map (algebraMap ℚ ℂ) i k)
  rw [coeff_map] at h
  exact h.symm

theorem actual_column (f : ℂ[X])
    (h : ∀ j, OnColumn P (complexPoly (transferCoeff n j)) (f.coeff j)) (z : ℂ) :
    OnColumn P (actual n z) (f.eval z) :=
  on_eval _ f (fun j => by rw [actual_coeff]; exact h j) z

theorem spectral_column (f : ℂ[X])
    (h : ∀ j, OnColumn P (complexPoly (transferCoeff n j)) (f.coeff j)) (z : ℂ) :
    OnColumn P (spectral n z) ((derivative f).eval z) := by
  refine on_eval ((transferOver n ℂ).map derivative) (derivative f) ?_ z
  intro j
  have he : ((transferOver n ℂ).map derivative).map (fun q => q.coeff j) =
      ((j : ℂ[X]) + 1) • ((transferOver n ℂ).map fun q => q.coeff (j+1)) := by
    apply Matrix.ext
    intro i k
    rw [Matrix.map_apply,Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,
      coeff_derivative,smul_eq_mul,mul_comm]
  rw [he,actual_coeff,coeff_derivative,mul_comm]
  simpa using (h (j+1)).smul ((j : ℂ[X])+1)

structure FreeFrame (p : Pairing n) where
  U : Mat n
  σ : Equiv.Perm (Word n)
  P : Word n → Square n ℂ
  orth : U.transpose * U = 1
  sat : SaturatedFrame 0 U
  diag : ∀ j, opCoeff n 0 j * U = U * diagonal (fun i => (freeEigen p (σ i)).coeff j)
  compressed : ∀ j i k, i ≠ k → singles p (σ i) = singles p (σ k) →
    (U.transpose * opSlope n 0 j * U) i k = 0
  lift : ∀ i, ev (P i) = proj (toComplex U) i
  comm : ∀ i j, Commute (P i) (complexPoly (transferCoeff n j))

theorem freeFrame_exists (p : Pairing n) : Nonempty (FreeFrame p) := by
  obtain ⟨U,σ,γ,hU,hs,ha,-,hc⟩ := saturated_free_frame p
  obtain ⟨P,hP,hc'⟩ := lift_proj hU hs
  refine ⟨⟨U,σ,P,hU,hs,ha,?_,hP,hc'⟩⟩
  intro j i k hik he
  rw [hc j i k he,diagonal_apply_ne _ hik]

namespace FreeFrame

variable (F : FreeFrame p)

/-- The anisotropy derivative of the actual polynomial matrix, evaluated
on a column of the saturated eigenbasis. -/
def linear (i : Word n) (z : ℂ) : ℂ :=
  ((toComplex F.U).transpose * diff (actual n z) * toComplex F.U) i i

theorem idem (i : Word n) : IsIdempotentElem (ev (F.P i)) := by
  rw [F.lift]
  exact proj_idem (orthog_complex F.orth) _

theorem total : (∑ i, ev (F.P i)) = 1 := by
  simp only [F.lift]
  exact proj_sum (orthog_complex F.orth)

theorem trace_one (i : Word n) : (ev (F.P i)).trace = 1 := by
  rw [F.lift]
  exact proj_trace (orthog_complex F.orth) _

theorem coeff (i : Word n) (j : ℕ) :
    OnColumn (F.P i) (complexPoly (transferCoeff n j)) ((eigenC p (F.σ i)).coeff j) := by
  refine ⟨F.comm _ _,?_⟩
  rw [F.lift]
  exact coeff_proj F.σ F.diag _ _

theorem val_A (i : Word n) (z : ℂ) :
    OnColumn (F.P i) (actual n z) ((eigenC p (F.σ i)).eval z) :=
  actual_column _ (F.coeff i) z

theorem val_dA (i : Word n) (z : ℂ) :
    OnColumn (F.P i) (spectral n z) ((derivative (eigenC p (F.σ i))).eval z) :=
  spectral_column _ (F.coeff i) z

theorem linear_A (i : Word n) (z : ℂ) (h : (eigenC p (F.σ i)).eval z = 0) :
    Projected (F.P i) (actual n z) 1 (F.linear i z) := by
  apply Projected.first (F.val_A i z).1
  · rw [(F.val_A i z).2,h,zero_smul]
  rw [F.lift,proj_compress]
  rfl

end FreeFrame
end XXZ.Step60.Free

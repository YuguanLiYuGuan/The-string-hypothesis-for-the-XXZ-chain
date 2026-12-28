import AnnalsGibbs.ActionAnalytic

/-! Conjugate transpose of the homogeneous chain. At a local site
interchanging both auxiliary indices changes the signs of the two
off-diagonal blocks. The signs cancel on internal indices. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

open scoped ComplexConjugate
variable {l : List (Fin L)} {η : ℂ}

def sign (a b : Bool) : ℂ := if a = b then 1 else -1

theorem sign_mul (a b c : Bool) : sign c b * sign a c = sign a b := by
  cases a <;> cases b <;> cases c <;> simp [sign]

set_option maxHeartbeats 800000 in
theorem site_adjoint (i : Fin L) (he : conj η = -η) (u : ℂ) (a b : Bool) :
    (S i η (conj u - η) a b)ᴴ = sign a b • S i η u (!a) (!b) := by
  have h (s t : Word L) : conj (lower i s t) = lower i s t := by
    by_cases hi : i ∈ t <;> by_cases hs : s = insert i t <;>
      simp [lower,Pi.single_apply,hi,hs]
  ext s t
  cases a <;> cases b <;>
    simp only [S,Block.full,Block.site,sign,Bool.not_false,Bool.not_true,of_apply,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,Matrix.smul_apply,
      smul_eq_mul,conjTranspose_apply,transpose_apply,← starRingEnd_apply,diagonal_apply]
  all_goals
    by_cases hst : s = t
    · subst t
      by_cases hi : i ∈ s <;>
        simp [hi,h,← sinh_conj,he]
    · simp [hst,Ne.symm hst,h,← sinh_conj,he]

set_option maxHeartbeats 800000 in
theorem row_adjoint (hl : l.Nodup) (he : conj η = -η) (u : ℂ) (a b : Bool) :
    (T l η 0 (conj u - η) a b)ᴴ = sign a b • T l η 0 u (!a) (!b) := by
  induction l generalizing a with
  | nil =>
    cases a <;> cases b <;> simp [T_nil,sign]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have term (c : Bool) :
        (S i η (conj u - η) a c * T l η 0 (conj u - η) c b)ᴴ =
          sign a b • (S i η u (!a) (!c) * T l η 0 u (!c) (!b)) := by
      rw [conjTranspose_mul,ih hn,site_adjoint i he,smul_mul_assoc,mul_smul_comm,
        smul_smul,sign_mul,(disjoint hi η 0 u u (!c) (!b) (!a) (!c)).eq]
    rw [T_cons,T_cons i l η 0 u,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Pi.zero_apply,sub_zero,Fintype.sum_bool,conjTranspose_add,term,
      Bool.not_true,Bool.not_false,smul_add,add_comm]

theorem adjoint (hl : l.Nodup) (M : ℕ) (t φ : ℝ) (u : ℂ) :
    (transfer M l (I * (t:ℂ)) 0 (twist φ) (conj u - I * (t:ℂ)))ᴴ =
      (twist φ)⁻¹ • transfer M l (I * (t:ℂ)) 0 (twist φ) u := by
  let η := I * (t:ℂ)
  have he : conj η = -η := by simp [η]
  have hz : star (twist φ) = (twist φ)⁻¹ := by
    simp [twist,← starRingEnd_apply,← exp_conj,← exp_neg]
  have hn : twist φ ≠ 0 := exp_ne_zero _
  have ha : ((U l η 0 (conj u - η)).A)ᴴ = (U l η 0 u).D := by
    simpa only [sign,ite_true,one_smul,Bool.not_false] using! row_adjoint hl he u false false
  have hd : ((U l η 0 (conj u - η)).D)ᴴ = (U l η 0 u).A := by
    simpa only [sign,ite_true,one_smul,Bool.not_true] using! row_adjoint hl he u true true
  have hs (Y : Op L) : (twist φ)⁻¹ • Y.submatrix (fun i : Sector L M => i.val)
      (fun j : Sector L M => j.val) = ((twist φ)⁻¹ • Y).submatrix Subtype.val Subtype.val := rfl
  unfold transfer
  rw [conjTranspose_submatrix,conjTranspose_add,conjTranspose_smul,hz,ha,hd,
    hs,smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,add_comm]

theorem homogeneous (L M : ℕ) (η z : ℂ) :
    equation M η (0 : Fin L → ℂ) z = Q.periodic L M sinh cosh 0 η z := by
  simp [equation,Q.periodic]

theorem scalar (L M : ℕ) (t φ : ℝ) :
    ScalarData (equation M (I * (t:ℂ)) (0 : Fin L → ℂ) (twist φ)) (twist φ)⁻¹ := by
  rw [homogeneous]
  exact (hyperbolic t).periodic_data L M 0 φ

#print axioms site_adjoint
#print axioms row_adjoint
#print axioms adjoint
#print axioms homogeneous
#print axioms scalar
end XXZ.AnnalsGibbs.Q.Generic.ABA
end

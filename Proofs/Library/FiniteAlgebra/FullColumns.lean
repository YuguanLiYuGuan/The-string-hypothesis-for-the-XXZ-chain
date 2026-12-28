import XXZ.PhaseThreeLevel

/-! Step 61 rank, §§3–4. Vanishing in every diagonal block implies
injectivity in the full matrix. The determinant is unchanged by replacing
all matrix coefficients at once with those at an arbitrary real x. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

theorem modes_det (p : Pairing n) (hd : DoubleTest p) :
    ((modes p).submatrix id (Input.columnEquiv p).symm).det ≠ 0 := by
  let A := (modes p).submatrix id (Input.columnEquiv p).symm
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have hh : ∀ w, ∑ j, (x-y) (Input.columnEquiv p j) * modes p w j = 0 := by
    intro w
    have h0 := congrFun (show A *ᵥ (x-y) = 0 by rw [Matrix.mulVec_sub,e,sub_self]) w
    simp only [Matrix.mulVec,dotProduct,A,submatrix_apply,id_eq,Pi.zero_apply] at h0
    rw [←Equiv.sum_comp (Input.columnEquiv p)] at h0
    simpa only [Equiv.symm_apply_apply,mul_comm] using h0
  ext i
  have h := modes_kernel p hd (fun j => (x-y) (Input.columnEquiv p j)) hh
    ((Input.columnEquiv p).symm i)
  rw [Equiv.apply_symm_apply,Pi.sub_apply,sub_eq_zero] at h
  exact h

theorem basis_det (p : Pairing n) (hd : DoubleTest p) :
    ((basis p).submatrix id (Input.columnEquiv p).symm).det ≠ 0 := by
  have e : (modes p).submatrix id (Input.columnEquiv p).symm =
      (slaterMatrix p)ᵀ * ((basis p).submatrix id (Input.columnEquiv p).symm) := by
    rw [← basis_modes]
    rfl
  have d := modes_det p hd
  rw [e,det_mul] at d
  exact right_ne_zero_of_mul d

abbrev Family (n : ℕ) := ∀ b : Fin (n/2+1), Sign.Index n (n-2*b.val) → Mat n

def imageMatrix (T : Family n) : Matrix (Word n) (Input.Column n) ℝ :=
  Matrix.of fun s c => T c.1 c.2.1 s (Wcol c)

theorem all_columns (hn : 2 ≤ n) (p : Pairing n) (hd : DoubleTest p) (x : ℝ) :
    ∃ T : Family n, (∀ b q, T b q ∈ directAt n x) ∧
      LinearIndependent ℝ (imageMatrix T).col := by
  choose T hT he using (fun b : Fin (n/2+1) => fun q : Sign.Index n (n-2*b.val) =>
    shifted_realize (op p q).mem x)
  let e := (Input.columnEquiv p).symm
  have h := det_equal_of_degrees posSum (fun i => Input.colDegree (e i))
    ((Input.grouped p).total hn) ((basis p).submatrix id e)
    ((imageMatrix T).submatrix id e) (fun i j => basis_degree p i (e j))
    (fun i j hj => he _ _ i (Wcol (e j)) hj)
  have hi := linearIndependent_cols_of_det_ne_zero (h.trans_ne (basis_det p hd))
  have eq : (imageMatrix T).col =
      ((imageMatrix T).submatrix id e).col ∘ e.symm := by
    ext c s
    change imageMatrix T s c = imageMatrix T s (e (e.symm c))
    rw [Equiv.apply_symm_apply]
  exact ⟨T,hT,by rw [eq]; exact hi.comp e.symm e.symm.injective⟩

theorem window_rank (hn : 2 ≤ n) (p : Pairing n) (hd : DoubleTest p) (x : ℝ) :
    ∃ U : WindowGroup n → Mat n, (∀ j, U j ∈ directAt n x) ∧
      OriginalRank (Input.window n) U := by
  obtain ⟨T,hT,hi⟩ := all_columns hn p hd x
  refine ⟨Input.windowOps T, fun _ => hT _ _, ?_⟩
  have ei : (fun u : WindowColumn n Nat.centralBinom =>
      Input.windowOps T u.1 *ᵥ Pi.single (Input.window n u.1.1 u.2) 1) =
      (imageMatrix T).col ∘ (Input.windowColumn n) := by
    funext u
    rw [Matrix.mulVec_single_one]
    rfl
  unfold OriginalRank
  rw [ei]
  exact hi.comp _ (Input.windowColumn n).injective

end XXZ.Step61.Fixed


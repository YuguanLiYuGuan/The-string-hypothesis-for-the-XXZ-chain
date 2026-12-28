import XXZ.PhaseFourMinorKernel

/-! Adding columns one at a time suffices; only the cardinality of the
complement is used. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {N m : Type} [Fintype m] [Fintype N]

theorem supplement (A : Matrix N m ℂ) (d : ℕ) (h : Fintype.card m + d ≤ Fintype.card N) :
    ∃ U : Matrix N (Fin d) ℂ, Uᴴ*A = 0 ∧ Uᴴ*U = 1 := by
  induction d with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨U,hu,ho⟩ := ih (by omega)
    obtain ⟨v,hv,hv'⟩ := perpendicular (fromCols A U)
      (by rw [Fintype.card_sum,Fintype.card_fin]; omega)
    let W : Matrix N (Fin (d+1)) ℂ := Matrix.of fun i j => Fin.cases (v i) (U i) j
    have h₀ (j : m) : ∑ i, star (A i j)*v i = 0 := congrFun hv (.inl j)
    have h₁ (j : Fin d) : ∑ i, star (U i j)*v i = 0 := congrFun hv (.inr j)
    have flip (w : N → ℂ) (hw : ∑ i, star (w i)*v i = 0) :
        ∑ i, star (v i)*w i = 0 := by
      simpa [mul_comm] using congrArg star hw
    refine ⟨W,?_,?_⟩
    · ext i j
      cases i using Fin.cases with
      | zero => exact flip _ (h₀ j)
      | succ k => exact congrFun (congrArg (fun T => T k) hu) j
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rw [Matrix.one_apply_eq]; exact hv'
      | succ l => rw [Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]; exact flip _ (h₁ l)
    | succ k =>
      cases j using Fin.cases with
      | zero => rw [Matrix.one_apply_ne (Fin.succ_ne_zero _)]; exact h₁ k
      | succ l =>
        have ht : (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) k.succ l.succ =
            (1 : Matrix (Fin d) (Fin d) ℂ) k l := by simp [Matrix.one_apply]
        rw [ht]
        exact congrArg (fun T : Matrix (Fin d) (Fin d) ℂ => T k l) ho

theorem isometry_entries {b : Type} [DecidableEq b] {A : Matrix N b ℂ}
    (ha : Aᴴ*A=1) : Entry A 1 := by
  intro i j
  have he : ((∑ a, ‖A a j‖^2 : ℝ):ℂ) = 1 := by
    rw [← col_norm (fun a => A a j)]
    change (Aᴴ*A) j j = 1
    rw [ha,Matrix.one_apply_eq]
  have ht : (∑ a, ‖A a j‖^2 : ℝ) = 1 := by exact_mod_cast he
  have h : ‖A i j‖^2 ≤ 1 := ht ▸ single_le_sum (f:=fun a => ‖A a j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

end XXZ.Step70.Volume
end


import XXZ.PhaseFourMinorPerturb
import XXZ.PhaseFourMinorFamilies

/-! The selected block and the triangular approximation need not have
the same rank. Only the triangular approximation is inverted. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {m : Type} [Fintype m] [DecidableEq m] {S A G F : Matrix m m ℂ}
    {p e δ q : ℝ} {r : ℕ}

theorem correct (hl : F*S=1) (hp : Entry F p) (he : Entry (S+G-A) δ)
    (hg : Series.Decomp G r 1 q e)
    (hs : (Fintype.card m:ℝ) * ((Fintype.card m:ℝ)*(p*(δ+e))) ≤ 1/2) :
    ∃ (W : Matrix m (Fin r) ℂ) (Z : Matrix (Fin r) m ℂ) (R : Matrix m m ℂ),
      (A-W*Z)*R=1 ∧ Entry W 1 ∧ Entry Z q ∧ Entry R (2*p) := by
  obtain ⟨W,Z,hw,hz,h⟩ := hg
  have hh : Entry (S-(A-W*Z)) (δ+e) := by
    rw [show S-(A-W*Z)=(S+G-A)-(G-W*Z) by abel]
    intro i j
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (he i j) (h i j))
  obtain ⟨h₁,h₂⟩ := stable hl hp hh hs
  exact ⟨W,Z,_,h₁,hw,hz,h₂⟩

omit [DecidableEq m] in
theorem small_error {n : ℝ} (hn : 0 < n) (hm : (Fintype.card m:ℝ) ≤ 2*n)
    (hp : 0 < p) (hd : δ ≤ 1/(16*n^2*p)) (he : e ≤ 1/(16*n^2*p)) :
    (Fintype.card m:ℝ) * ((Fintype.card m:ℝ)*(p*(δ+e))) ≤ 1/2 := by
  calc
    _ ≤ (Fintype.card m:ℝ) * ((Fintype.card m:ℝ)*(p*(1/(16*n^2*p)+1/(16*n^2*p)))) := by gcongr
    _ ≤ 2*n*(2*n*(p*(1/(16*n^2*p)+1/(16*n^2*p)))) := by gcongr
    _ = _ := by field_simp;ring

end XXZ.Step70.Volume
end

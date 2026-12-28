import AnnalsGibbs.OVIIIScalar

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

theorem in_succ (v : ℂ) (i M l : ℕ) :
    e.inner v i M (l+1) = e.inner v i M l * (e.am v i l / e.ap v i (M-1-l)) := by
  rw [inner,prod_range_succ];rfl

theorem out_succ (v : ℂ) (i M l : ℕ) :
    e.outer v i M (l+1) = e.outer v i M l * (e.cm v i (M-l) / e.cp v i (l+1)) := by
  simp only [outer,prod_range_succ,cm,cp,add_assoc]

theorem inc_in (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    e.inner v i (M+1) l = e.inner v i M l * e.ap v i (M-l) / e.ap v i M ∧
    e.inner v i (M+1) (l+1) = e.inner v i M l * e.am v i l / e.ap v i M := by
  have nz (j : ℕ) := (e.nz hv i j).1
  have hh : e.inner v i (M+1) l = e.inner v i M l * e.ap v i (M-l) / e.ap v i M := by
    induction l with
    | zero => simp [inner,nz]
    | succ l ih =>
      rw [in_succ,ih (by omega),in_succ,show M+1-1-l=M-l by omega,
        show M-1-l=M-(l+1) by omega]
      field_simp [nz]
  refine ⟨hh,?_⟩
  rw [in_succ,hh,show M+1-1-l=M-l by omega]
  field_simp [nz]

theorem inc_out (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    e.outer v i (M+1) l = e.outer v i M l * e.cm v i (M+1) / e.cm v i (M+1-l) ∧
    e.outer v i (M+1) (l+1) = e.outer v i M l * e.cm v i (M+1) / e.cp v i (l+1) := by
  have nz (j : ℕ) := (e.nz hv i j).2.2.2.1
  have np (j : ℕ) := (e.nz hv i j).2.2.1
  have hh : e.outer v i (M+1) l = e.outer v i M l * e.cm v i (M+1) / e.cm v i (M+1-l) := by
    induction l with
    | zero => simp [outer,nz]
    | succ l ih =>
      rw [out_succ,ih (by omega),out_succ,Nat.add_sub_add_right]
      field_simp [nz,np]
  refine ⟨hh,?_⟩
  rw [out_succ,hh]
  field_simp [nz,np]

#print axioms in_succ
#print axioms out_succ
#print axioms inc_in
#print axioms inc_out

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

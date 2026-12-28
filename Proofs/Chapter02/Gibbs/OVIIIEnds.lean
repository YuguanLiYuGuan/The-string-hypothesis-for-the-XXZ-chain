import AnnalsGibbs.OVIIIRatio
import AnnalsGibbs.OVIIIEntry

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

def dl (v : ℂ) (i M : ℕ) := e.am v i M / e.ap v i M
def dr (v : ℂ) (i M : ℕ) := e.cm v i (M+1) / e.cp v i (M+1)
def lowL (v : ℂ) (i M : ℕ) := e.bb v i M * e.am v i (M+1) / e.ap v i M
def lowR (v : ℂ) (i M : ℕ) := e.bb v i (2*(M+2)) * e.cm v i (M+1) / e.cp v i (M+2)

theorem lhs_reflect (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (2*M-l) * e.am v i M + p e.η l * e.ap v i M =
      e.bb v i (2*M) * e.am v i (M-l) := by
  have h := e.b_plus e.minus (-e.u v (i+M)) (-e.u v (i+(M-l)))
  rw [neg_neg,← neg_add,neg_sub_neg,show e.u v (i+(M-l)) - e.u v (i+M) = -(e.u v (i+M)-e.u v (i+(M-l))) by ring,mul_neg,sinh_neg,sinh_neg,sinh_neg] at h
  simp only [neg_mul,← neg_add,neg_inj] at h
  rw [show e.u v (i+M) + e.u v (i+(M-l)) = 2*e.u v i + (↑(2*M-l:ℕ):ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl,Nat.cast_sub (show l ≤ 2*M by omega),Nat.cast_mul,Nat.cast_ofNat];ring,
      show e.u v (i+M) - e.u v (i+(M-l)) = (l:ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show 2*e.u v (i+M) = 2*e.u v i + (↑(2*M:ℕ):ℂ)*e.η by simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring] at h
  exact h


theorem left_top (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    e.inner v i M l * (e.bb v i (2*M-l) + p e.η l * e.dl v i M) =
      e.bb v i (2*M) * e.inner v i (M+1) l ∧
    e.inner v i M l * (e.bb v i (M+l) * e.dl v i M + p e.η (M-l)) =
      e.bb v i (2*M) * e.inner v i (M+1) (l+1) := by
  have hx := e.lhs_reflect v i (Nat.sub_le M l)
  rw [show 2*M-(M-l)=M+l by omega,show M-(M-l)=l by omega] at hx
  rw [(e.inc_in hv i hl).1,(e.inc_in hv i hl).2,dl]
  constructor
  · field_simp [(e.nz hv i M).1]
    linear_combination e.inner v i M l * e.lhs_plus v i hl
  · field_simp [(e.nz hv i M).1]
    linear_combination e.inner v i M l * hx

theorem left_low (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    (e.inner v i (M+1) l * e.bb v i (M+1+l) -
     e.inner v i (M+1) (l+1) * p e.η (l+1)) * e.dl v i (M+1) =
      e.lowL v i M * e.inner v i M l := by
  rw [(e.inc_in hv i hl).1,(e.inc_in hv i hl).2,dl,lowL]
  field_simp [(e.nz hv i M).1,(e.nz hv i (M+1)).1]
  linear_combination e.inner v i M l * e.am v i (M+1) * e.lhs_minus v i hl

theorem right_top (hv : v.re ≠ 0) (i : ℕ) (hl : l+1 ≤ M) :
    e.bb v i (M+1+(l+1)) * e.outer v i M (l+1) - p e.η (l+1) * e.outer v i M l =
      e.bb v i (M+1) * e.outer v i (M+1) (l+1) := by
  have hx := e.rhs_minus v i (show l+1 ≤ M+1 by omega)
  rw [Nat.add_sub_add_right] at hx
  rw [(e.inc_out hv i (show l ≤ M by omega)).2,out_succ]
  field_simp [(e.nz hv i (l+1)).2.2.1]
  linear_combination e.outer v i M l * hx

theorem reflected_sub (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (M+l) * e.cp v i (M-l) - p e.η l * e.cm v i l =
      e.bb v i M * e.cp v i M := by
  have h := e.b_minus e.plus (2*e.u v i + M*e.η) (e.u v (i+(M-l))) (l*e.η)
  rw [show 2*e.u v i + M*e.η + l*e.η = 2*e.u v i + (↑(M+l:ℕ):ℂ)*e.η by push_cast;ring,
      show e.u v (i+(M-l)) - (2*e.u v i + M*e.η) = -e.u v (i+l) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show e.u v (i+(M-l)) + l*e.η = e.u v (i+M) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring] at h
  exact h

theorem right_last (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    e.dr v i M * (e.bb v i (M+1+(M-l)) * e.outer v i M l -
      p e.η (M-l) * e.outer v i M (l+1)) =
      e.bb v i (M+1) * e.outer v i (M+1) (l+1) := by
  have hx := e.reflected_sub v i (show M-l ≤ M+1 by omega)
  rw [show M+1-(M-l)=l+1 by omega] at hx
  rw [(e.inc_out hv i hl).2,out_succ,dr]
  field_simp [(e.nz hv i (l+1)).2.2.1,(e.nz hv i (M+1)).2.2.1]
  linear_combination e.outer v i M l * e.cm v i (M+1) * hx

theorem right_low (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) :
    (e.dr v i (M+1) * e.bb v i (M+2+(M+1-l)) + p e.η (l+1)) * e.outer v i (M+1) l =
      e.lowR v i M * e.outer v i M l := by
  have hx := e.rhs_plus v i (show l+1 ≤ M+2 by omega)
  rw [show 2*(M+2)-(l+1)=M+2+(M+1-l) by omega,show M+2-(l+1)=M+1-l by omega] at hx
  rw [(e.inc_out hv i hl).1,dr,lowR]
  field_simp [(e.nz hv i (M+2)).2.2.1,(e.nz hv i (M+1-l)).2.2.2.1]
  linear_combination e.outer v i M l * e.cm v i (M+1) * hx

#print axioms left_top
#print axioms left_low
#print axioms right_top
#print axioms right_last
#print axioms right_low

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

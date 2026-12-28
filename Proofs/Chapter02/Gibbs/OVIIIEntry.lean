import AnnalsGibbs.OVIIIScalar

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

theorem lhs_plus (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (2*M-l) * e.ap v i M + p e.η l * e.am v i M =
      e.bb v i (2*M) * e.ap v i (M-l) := by
  have h := e.b_plus e.minus (e.u v (i+M)) (e.u v (i+(M-l)))
  rw [show e.u v (i+M) + e.u v (i+(M-l)) = 2*e.u v i + (↑(2*M-l:ℕ):ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl,Nat.cast_sub (show l ≤ 2*M by omega),Nat.cast_mul,Nat.cast_ofNat];ring,
      show e.u v (i+M) - e.u v (i+(M-l)) = (l:ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show 2*e.u v (i+M) = 2*e.u v i + (↑(2*M:ℕ):ℂ)*e.η by simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring] at h
  exact h

theorem lhs_minus (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (M+1+l) * e.ap v i (M-l) - p e.η (l+1) * e.am v i l =
      e.bb v i M * e.ap v i (M+1) := by
  have h := e.b_minus e.minus (2*e.u v i + M*e.η) (e.u v (i+(M-l))) ((↑(l+1:ℕ):ℂ)*e.η)
  rw [show 2*e.u v i + M*e.η + (↑(l+1:ℕ):ℂ)*e.η = 2*e.u v i + (↑(M+1+l:ℕ):ℂ)*e.η by push_cast;ring,
      show e.u v (i+(M-l)) - (2*e.u v i + M*e.η) = -e.u v (i+l) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show e.u v (i+(M-l)) + (↑(l+1:ℕ):ℂ)*e.η = e.u v (i+(M+1)) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring] at h
  exact h

theorem rhs_plus (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (2*M-l) * e.cm v i M + p e.η l * e.cp v i M =
      e.bb v i (2*M) * e.cm v i (M-l) := by
  have h := e.b_plus e.plus (-e.u v (i+M)) (-e.u v (i+(M-l)))
  rw [neg_neg,← neg_add,neg_sub_neg,show e.u v (i+(M-l)) - e.u v (i+M) = -(e.u v (i+M)-e.u v (i+(M-l))) by ring,mul_neg,sinh_neg,sinh_neg,sinh_neg] at h
  simp only [neg_mul,← neg_add,neg_inj] at h
  rw [show e.u v (i+M) + e.u v (i+(M-l)) = 2*e.u v i + (↑(2*M-l:ℕ):ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl,Nat.cast_sub (show l ≤ 2*M by omega),Nat.cast_mul,Nat.cast_ofNat];ring,
      show e.u v (i+M) - e.u v (i+(M-l)) = (l:ℂ)*e.η by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show 2*e.u v (i+M) = 2*e.u v i + (↑(2*M:ℕ):ℂ)*e.η by simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring] at h
  exact h

theorem rhs_minus (v : ℂ) (i : ℕ) (hl : l ≤ M) :
    e.bb v i (M+l) * e.cm v i (M-l) - p e.η l * e.cp v i l =
      e.bb v i M * e.cm v i M := by
  have h := e.b_switch e.plus (2*e.u v i + M*e.η) (e.u v (i+(M-l))) (l*e.η)
  rw [show 2*e.u v i + M*e.η + l*e.η = 2*e.u v i + (↑(M+l:ℕ):ℂ)*e.η by push_cast;ring,
      show 2*e.u v i + M*e.η - e.u v (i+(M-l)) = e.u v (i+l) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring,
      show e.u v (i+(M-l)) + l*e.η = e.u v (i+M) by
        simp only [u,Nat.cast_add,Nat.cast_sub hl];ring] at h
  exact h

#print axioms lhs_plus
#print axioms lhs_minus
#print axioms rhs_plus
#print axioms rhs_minus

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

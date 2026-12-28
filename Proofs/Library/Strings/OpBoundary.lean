import StringsIX.OpEdges

/-! Evaluate the inner and outer diagonal boundary factors on the
symmetric auxiliary representation and the quotient.  The algebra
follows OVIIIScalar, OVIIIEntry, OVIIIRatio and OVIIIEnds.  Both
ratios are real in this coordinate, so nonvanishing uses sin (2 Im v). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : SineEnds) {v : ℂ} {i M l : ℕ}

def ap (v : ℂ) (i k : ℕ) := e.b e.minus (e.u v (i+k))
def am (v : ℂ) (i k : ℕ) := e.b e.minus (-e.u v (i+k))
def cp (v : ℂ) (i k : ℕ) := e.b e.plus (e.u v (i+k))
def cm (v : ℂ) (i k : ℕ) := e.b e.plus (-e.u v (i+k))
def bb (v : ℂ) (i k : ℕ) := Zhou.b e.η (e.u v i) k

theorem nz (hv : Real.sin (2*v.im) ≠ 0) (i k : ℕ) : e.ap v i k ≠ 0 ∧ e.am v i k ≠ 0 ∧
    e.cp v i k ≠ 0 ∧ e.cm v i k ≠ 0 ∧ e.bb v i k ≠ 0 :=
  ⟨e.b_ne _ (by rwa [e.u_im]), e.b_ne _ (by simp [e.u_im,hv]),
   e.b_ne _ (by rwa [e.u_im]), e.b_ne _ (by simp [e.u_im,hv]),
   sinh_ne_im (by simp [e.u_im,η,hv])⟩

theorem b_plus (g : ℝ) (x y : ℂ) :
    sinh (x+y) * e.b g x + sinh (x-y) * e.b g (-x) =
      sinh (2*x) * e.b g y := by
  simp only [b,Q.boundary,show 2*x=x+x by ring,sinh_add,sinh_sub,sinh_neg,cosh_neg,div_eq_mul_inv]
  ring

theorem b_minus (g : ℝ) (x y z : ℂ) :
    sinh (x+z) * e.b g y - sinh z * e.b g (y-x) = sinh x * e.b g (y+z) := by
  simp only [b,Q.boundary,sinh_add,sinh_sub,cosh_sub,cosh_add,div_eq_mul_inv]
  ring

theorem b_switch (g : ℝ) (x y z : ℂ) :
    sinh (x+z) * e.b g (-y) - sinh z * e.b g (x-y) = sinh x * e.b g (-(y+z)) := by
  simp only [b,Q.boundary,sinh_neg,cosh_neg,sinh_add,sinh_sub,cosh_sub,cosh_add,div_eq_mul_inv]
  ring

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

theorem in_succ (v : ℂ) (i M l : ℕ) :
    e.inner v i M (l+1) = e.inner v i M l * (e.am v i l / e.ap v i (M-1-l)) := by
  rw [inner,prod_range_succ];rfl

theorem out_succ (v : ℂ) (i M l : ℕ) :
    e.outer v i M (l+1) = e.outer v i M l * (e.cm v i (M-l) / e.cp v i (l+1)) := by
  simp only [outer,prod_range_succ,cm,cp,add_assoc]

theorem inc_in (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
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

theorem inc_out (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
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


theorem left_top (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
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

theorem left_low (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
    (e.inner v i (M+1) l * e.bb v i (M+1+l) -
     e.inner v i (M+1) (l+1) * p e.η (l+1)) * e.dl v i (M+1) =
      e.lowL v i M * e.inner v i M l := by
  rw [(e.inc_in hv i hl).1,(e.inc_in hv i hl).2,dl,lowL]
  field_simp [(e.nz hv i M).1,(e.nz hv i (M+1)).1]
  linear_combination e.inner v i M l * e.am v i (M+1) * e.lhs_minus v i hl

theorem right_top (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l+1 ≤ M) :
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

theorem right_last (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
    e.dr v i M * (e.bb v i (M+1+(M-l)) * e.outer v i M l -
      p e.η (M-l) * e.outer v i M (l+1)) =
      e.bb v i (M+1) * e.outer v i (M+1) (l+1) := by
  have hx := e.reflected_sub v i (show M-l ≤ M+1 by omega)
  rw [show M+1-(M-l)=l+1 by omega] at hx
  rw [(e.inc_out hv i hl).2,out_succ,dr]
  field_simp [(e.nz hv i (l+1)).2.2.1,(e.nz hv i (M+1)).2.2.1]
  linear_combination e.outer v i M l * e.cm v i (M+1) * hx

theorem right_low (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) :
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
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end

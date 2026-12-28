import StringsIX.HighestIXExtreme

/-! Extremal coefficients with the quantum factorials cleared. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (η d : ℂ)

theorem cleared (m a j : ℕ) (v : ℂ) (h : m=a+j) :
    f η a * f η j * paths η d m v j =
    f η m * seg η (d+η) j * seg η (v-d) a := by
  induction m generalizing a j v with
  | zero =>
    obtain ⟨rfl,rfl⟩ : a=0 ∧ j=0 := by omega
    simp [f,seg,paths]
  | succ m ih =>
    cases j with
    | zero =>
      rw [diagonal,show a = m+1 by omega]
      simp [f,seg]
    | succ j =>
      cases a with
      | zero =>
        rw [show m=j by omega,alternate]
        simp [f,seg]
      | succ a =>
        have hu := ih a (j+1) (v+η) (by omega)
        have hd := ih (a+1) j (v+η) (by omega)
        rw [show v+η-d=v-d+η by ring] at hu hd
        rw [seg_next η (v-d+η),show v-d+η+a*η=v-d+((a+1:ℕ):ℂ)*η by push_cast; ring] at hd
        rw [seg_next η (d+η),show d+η+j*η=d+((j+1:ℕ):ℂ)*η by push_cast; ring] at hu
        rw [paths_succ,ite_eq_right (Nat.succ_ne_zero j),Nat.add_sub_cancel,
          seg_first η (v-d),seg_next η (d+η),f_next η m,
          show v-(d+((j+1:ℕ):ℂ)*η)=v-d-((j+1:ℕ):ℂ)*η by ring,
          show d+η+j*η=d+((j+1:ℕ):ℂ)*η by push_cast; ring]
        have ha := add η (a+1) (j+1) (v-d)
        rw [← h] at ha
        rw [f_next η (a), f_next η j]
        rw [f_next η j] at hu
        rw [f_next η a] at hd
        linear_combination
          Spin.p η (a+1) * sinh (v-d-((j+1:ℕ):ℂ)*η) * hu +
          Spin.p η (j+1) * sinh (d+((j+1:ℕ):ℂ)*η) * hd +
          f η m * seg η (d+η) j * sinh (d+((j+1:ℕ):ℂ)*η) * seg η (v-d+η) a * ha

#print axioms cleared
end XXZ.StringsIX.Highest.Ends
end

import XXZ.PhaseThreeNearby

/-! Equality of the fibre at η and the unscaled equation (5). -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step61.Nearby
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d n r a p b : ℕ} {η : ℂ}

def secondAt (η : ℂ) (x : Idx p b → ℂ) := second (diag (diffK (cosh η))) x

theorem second_top (hη : 0 < η.re) (x : Idx p b → ℂ) (h : p < b) :
    δ (b-p) η * (secondAt η x).coeff b = 1 := by
  have ht : δ (b-p) η ≠ 0 := div_ne_zero
    (sinh_right (v:=(b-p:ℕ)*η) (by simp;exact mul_pos (by exact_mod_cast Nat.sub_pos_of_lt h) hη))
    (sinh_right hη)
  rw [secondAt,second_coeff]
  simp [Auxiliary.S,h.ne',leadS,diag_D hη h,ht]

theorem equation (hη : 0 < η.re) (hm : 0 < m) (hr : r*m ≤ n)
    (y : Limit.Point n) (x : Fibre (atSite (cosh η) n (r*m)) (Limit.segment n n (r*m) y)) :
    Equation (n-r*m) m r η (Auxiliary.scalar x.val) (Limit.monicValue 0 (2*n) y)
      (first x.val) (secondAt η x.val) := by
  have ht : n-r*m+2*r*m = n+r*m := by rw [Nat.mul_assoc];omega
  obtain ⟨h1,h2⟩ := first_monic x.val
  refine ⟨h1,h2,?_,?_,?_,?_,?_⟩
  · rw [ht]
    exact natDegree_le_iff_coeff_eq_zero.mpr (second_high _ x.val)
  · simp [secondAt,second_coeff,Auxiliary.S]
  · rintro rfl; simp [Auxiliary.scalar,A]
  · intro h
    have he := second_top hη x.val (by have := Nat.mul_pos h hm;omega)
    rw [show n+r*m-(n-r*m)=2*r*m by rw [Nat.mul_assoc];omega] at he
    rw [ht];exact he
  · have hq := (full_iff (outside hη) hr x.val y).mp x.property
    rw [←hq,full_eq (by omega) (sinh_right hη)]
    rfl

theorem recover_second (hp : p ≤ b) (hη : 0 < η.re) (Q T : ℂ[X]) (a : ℂ)
    (hu : T.natDegree ≤ b) (hv : T.coeff p = 0)
    (hl : p < b → δ (b-p) η * T.coeff b = 1) :
    secondAt η (coord p b a Q T) = T := by
  ext i
  rw [secondAt,second_coeff]
  by_cases hi : i = p
  · simp [Auxiliary.S,hi,hv]
  rcases lt_trichotomy i b with h|h|h
  · simp [Auxiliary.S,h,hi,coord]
  · subst i
    have hlt := hp.lt_of_ne (Ne.symm hi)
    have hT : T.coeff b = (δ (b-p) η)⁻¹ := by
      exact (inv_eq_of_mul_eq_one_right (hl hlt)).symm
    simp [Auxiliary.S,hi,leadS,diag_D hη hlt,hT]
  · simp [Auxiliary.S,hi,h.ne',not_lt.mpr h.le,coeff_eq_zero_of_natDegree_lt (hu.trans_lt h)]

theorem of_equation (hη : 0 < η.re) (hm : 0 < m) (hr : r*m ≤ n)
    {y : Limit.Point n} {a : ℂ} {Q T : ℂ[X]}
    (h : Equation (n-r*m) m r η a (Limit.monicValue 0 (2*n) y) Q T) :
    ∀ i, MvPolynomial.eval (coord (n-r*m) (n+r*m) a Q T)
      (atSite (cosh η) n (r*m) i) = Limit.segment n n (r*m) y i := by
  have ht : n-r*m+2*r*m = n+r*m := by rw [Nat.mul_assoc];omega
  have hn : n-r*m ≤ n+r*m := by omega
  have hT := recover_second hn hη Q T a (ht ▸ h.upper) h.repr (by
    intro hi
    rw [show n+r*m-(n-r*m)=2*r*m by rw [Nat.mul_assoc];omega,←ht]
    exact h.lead (Nat.pos_of_ne_zero (by rintro rfl; simp at hi)))
  apply (full_iff (outside hη) hr _ y).mpr
  unfold secondAt at hT
  rw [full_eq hn (sinh_right hη),coord_first h.monic h.degree,hT,coord_scalar hn Q T
    (fun he => h.scalar ((Nat.mul_eq_zero.mp (show r*m=0 by omega)).resolve_right hm.ne'))]
  exact h.eqn.symm

end XXZ.Step61.Nearby


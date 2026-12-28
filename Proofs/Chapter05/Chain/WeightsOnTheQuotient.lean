import StringsIX.HighestIXBoth

/-! Reading edition, §5, "Fusion at the extra site".
The coefficient of the output with b down spins is evaluated on the word
with all the up spins first. Highest.Ends.perm proves independence of this
choice. Matrices have entries in End(E), so diagonal blocks of J carry
the identity of E. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
namespace Reading
variable (c : Resonance.Model)

def R (e v : ℂ) (l : ℕ) : Matrix (Fin (l+1)) (Fin (l+1)) (Mat c.s) :=
  Matrix.of fun i j => entry c e v (l-i.val) i.val j.val

theorem R_zero (e v : ℂ) : R c e v 0 = 1 := by
  apply Matrix.ext
  intro i j
  have hi : i = 0 := by apply Fin.ext; simp
  have hj : j = 0 := by apply Fin.ext; simp
  subst i
  subst j
  rw [Matrix.one_apply_eq]
  rfl

def J : Matrix c.Core c.Core (Mat c.s) :=
  Matrix.diagonal fun i => (Spin.p (c.eta 0) 1 / c.midWeight i) • (1 : Mat c.s)

def quotient (e v : ℂ) : Matrix Bool Bool (Mat c.s) :=
  Matrix.diagonal fun x => Matrix.diagonal fun i : Fin c.s =>
    (-1 : ℂ)^(c.p*i.val) * ∏ j ∈ range c.s,
      sinh ((if x then v else v+e/2)+j*c.eta 0)

theorem endpoints (hp : c.p.Coprime c.s) (e v : ℂ) (x : Bool) (j : c.Height) :
    R c e v c.s (c.terminal x) j =
      if j = c.terminal x then quotient c e v x x else 0 := by
  rw [quotient, Matrix.diagonal_apply_eq, R, Matrix.of_apply]
  have hd : (fun i : Fin c.s => (-1 : ℂ)^(c.p*i.val) *
      ∏ j ∈ range c.s, sinh ((if x then v else v+e/2)+j*c.eta 0)) =
      (fun i : Fin c.s => c.phase^i.val * vacuum c e v x) := by
    funext i
    rw [pow_mul]
    rfl
  rw [hd]
  cases x
  · rw [show c.terminal false = 0 from rfl, Fin.val_zero, Nat.sub_zero, top c hp]
    simp only [Fin.ext_iff, Fin.val_zero]
  · rw [show c.terminal true = Fin.last c.s from rfl, Fin.val_last, Nat.sub_self, bottom c hp]
    simp only [Fin.ext_iff, Fin.val_last]

theorem preserves (hp : c.p.Coprime c.s) (e v : ℂ) :
    (R c e v c.s).submatrix c.terminal c.enter = 0 := by
  apply Matrix.ext
  intro x j
  have ne : c.enter j ≠ c.terminal x := by
    intro h
    have ht := c.core_lt j
    have he := congrArg Fin.val h
    cases x <;> simp [Resonance.Model.enter, Resonance.Model.terminal] at he
    omega
  rw [Matrix.submatrix_apply, endpoints c hp, ite_eq_right ne, Matrix.zero_apply]

theorem quotient_eq (hp : c.p.Coprime c.s) (e v : ℂ) :
    (R c e v c.s).submatrix c.terminal c.terminal = quotient c e v := by
  apply Matrix.ext
  intro x y
  rw [Matrix.submatrix_apply, endpoints c hp]
  have h : c.terminal false ≠ c.terminal true := by
    intro h
    have he := congrArg Fin.val h
    have hs := c.two_le
    simp [Resonance.Model.terminal] at he
    omega
  cases x <;> cases y <;> simp [h,h.symm,quotient]

theorem intertwines (hp : c.p.Coprime c.s) (e v : ℂ) :
    J c * (R c e v c.s).submatrix c.enter c.enter =
      (sinh (v+((c.s:ℂ)-1)*c.eta 0) * sinh (v+e/2)) •
      (R c e (v+c.eta 0) (c.s-2) * J c) := by
  apply Matrix.ext
  intro i j
  have hi := c.core_lt i
  have hj := c.core_lt j
  rw [J, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, Matrix.submatrix_apply]
  have hs : c.s - 2 - i.val + i.val + 2 = c.s := by omega
  have ht := restriction c hp e v hs hj
  simp only [R, Matrix.of_apply, Resonance.Model.enter, Resonance.Model.midWeight]
  rw [show c.s-(i.val+1)=c.s-2-i.val+1 by omega, ht, smul_comm]
  rfl

#print axioms R_zero
#print axioms preserves
#print axioms quotient_eq
#print axioms intertwines

end Reading
end XXZ.StringsIX.Highest.Ends
end

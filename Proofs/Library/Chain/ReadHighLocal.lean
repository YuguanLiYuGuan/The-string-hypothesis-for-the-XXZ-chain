import ReadFusion

/-! The local Yang–Baxter identity with the extra site at the prescribed
angle. Matrix indices in E are output first. In the four spin labels,
x,q are the auxiliary and physical outputs and y,p are the inputs. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)


def mix (w : ℂ) (x y : Bool) (U V : Mat c.s) : Mat c.s :=
  if x = y then sinh (w+c.eta 0) • U else sinh w • U + sinh (c.eta 0) • V

private theorem tri (η t w : ℂ) :
    sinh w * sinh t + sinh η * sinh (t+w+η) = sinh (w+η) * sinh (t+η) ∧
    sinh w * sinh (t+w+η) + sinh η * sinh t = sinh (w+η) * sinh (t+w) := by
  have h := Spin.triangle η t w 0
  simp only [Spin.S,Nat.zero_add,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero] at h
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

private theorem center (η v w x y : ℂ) :
    sinh w * (sinh y * sinh (x+η)) + sinh η * (sinh (v+x) * sinh (v+w+y)) =
    sinh w * (sinh x * sinh (y+η)) + sinh η * (sinh (v+w+x) * sinh (v+y)) := by
  have h := Spin.difference (v+x) (v+y) w
  rw [show v+x-(v+y)=x-y by ring, show v+y+w=v+w+y by ring, show v+x+w=v+w+x by ring] at h
  linear_combination sinh η * h - sinh w * Spin.difference x y η

private theorem middle (e v w : ℂ) :
    sinh w • (step c e v false true * step c e (v+w) true false) +
        sinh (c.eta 0) • (step c e v false false * step c e (v+w) true true) =
    sinh w • (step c e (v+w) true false * step c e v false true) +
        sinh (c.eta 0) • (step c e (v+w) false false * step c e v true true) := by
  rw [bc, cb, a, a, d, d]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.diagonal_apply,smul_eq_mul]
  by_cases hi : i = k
  · simp only [ite_eq_left hi]
    have h := center (c.eta 0) v w (e/2-i.val*c.eta 0) (i.val*c.eta 0)
    convert h using 1 <;> ring_nf
  simp [hi]

private theorem offdiagB (e v w : ℂ) : step c e v false true = step c e w false true := by
  ext i k; rw [b,b]

private theorem offdiagC (e v w : ℂ) : step c e v true false = step c e w true false := by
  ext i k; rw [lower,lower]

private theorem diag_comm {n : ℕ} (f g : Fin n → ℂ) :
    Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_apply]
  split
  · subst j; ring
  ring

theorem local_exchange (e v w : ℂ) (x q y p : Bool) :
    mix c w y p (step c e v x y * step c e (v+w) q p)
      (step c e v x p * step c e (v+w) q y) =
    mix c w x q (step c e (v+w) q p * step c e v x y)
      (step c e (v+w) x p * step c e v q y) := by
  cases x <;> cases q <;> cases y <;> cases p <;>
    simp only [mix,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  · rw [a,a]; rw [diag_comm]
  · ext i k
    simp only [a,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,b]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+e/2-(k.val+1)*c.eta 0) w).1
      ring_nf at ht ⊢
      linear_combination sinh ((k.val:ℂ)*c.eta 0+c.eta 0) * ht
    ring
  · ext i k
    simp only [a,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,b]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+e/2-(k.val+1)*c.eta 0) w).2
      ring_nf at ht ⊢
      linear_combination sinh ((k.val:ℂ)*c.eta 0+c.eta 0) * ht
    ring
  · rw [offdiagB c e v (v+w)]
  · ext i k
    simp only [a,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,lower]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+e/2-(i.val+1)*c.eta 0) w).1
      have ht' := congrArg (fun z : ℂ => sinh (e/2-i.val*c.eta 0) * z) ht
      convert ht'.symm using 1 <;> ring_nf
    ring
  · rw [a,d,bc,bc,diag_comm]
  · exact middle c e v w
  · ext i k
    simp only [d,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,b]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+k.val*c.eta 0) w).2
      ring_nf at ht ⊢
      linear_combination -sinh ((k.val:ℂ)*c.eta 0+c.eta 0) * ht
    ring
  · ext i k
    simp only [a,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,lower]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+e/2-(i.val+1)*c.eta 0) w).2
      have ht' := congrArg (fun z : ℂ => sinh (e/2-i.val*c.eta 0) * z) ht
      convert ht'.symm using 1 <;> ring_nf
    ring
  · rw [cb,bc,d,d,a,a,diag_comm,diag_comm
      (fun i : Fin c.s => sinh (v+w+i.val*c.eta 0))]
    simpa only [bc,cb,a,d] using (middle c e v w).symm
  · rw [d,a,cb,cb,diag_comm]
  · ext i k
    simp only [d,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,b]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+k.val*c.eta 0) w).1
      ring_nf at ht ⊢
      linear_combination -sinh ((k.val:ℂ)*c.eta 0+c.eta 0) * ht
    ring
  · rw [offdiagC c e v (v+w)]
  · ext i k
    simp only [d,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,lower]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+i.val*c.eta 0) w).2
      have ht' := congrArg (fun z : ℂ => sinh (e/2-i.val*c.eta 0) * z) ht
      convert ht' using 1 <;> ring_nf
    ring
  · ext i k
    simp only [d,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,lower]
    split
    · rename_i h
      rw [h]
      push_cast
      have ht := (tri (c.eta 0) (v+i.val*c.eta 0) w).1
      have ht' := congrArg (fun z : ℂ => sinh (e/2-i.val*c.eta 0) * z) ht
      convert ht' using 1 <;> ring_nf
    ring
  · rw [d,d]; rw [diag_comm]

#print axioms local_exchange

end XXZ.StringsIX.Highest.Ends.Reading
end

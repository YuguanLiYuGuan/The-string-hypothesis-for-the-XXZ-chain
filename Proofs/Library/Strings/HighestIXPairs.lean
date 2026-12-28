import StringsIX.HighestIXGate

/-! Products of the two opposite changes of spin on the extra site.
Both cutoffs matter. The top uses sinh 0, the bottom uses [s]=0. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem a (e v : ℂ) :
    step c e v false false = Matrix.diagonal
      (fun i : Fin c.s => sinh (v+e/2-i.val*c.eta 0)) := by
  ext i k
  rw [same,up,Matrix.diagonal_apply]

theorem d (e v : ℂ) :
    step c e v true true = Matrix.diagonal
      (fun i : Fin c.s => sinh (v+i.val*c.eta 0)) := by
  ext i k
  rw [same,down,Matrix.diagonal_apply,show v+e/2-(e/2-i.val*c.eta 0)=v+i.val*c.eta 0 by ring]

theorem b (e v : ℂ) (i k : Fin c.s) :
    step c e v false true i k =
      if i.val = k.val+1 then sinh (i.val*c.eta 0) else 0 := by
  have h := flip c e v false i k
  rw [up] at h
  exact h

theorem lower (e v : ℂ) (i k : Fin c.s) :
    step c e v true false i k =
      if k.val = i.val+1 then sinh (e/2-i.val*c.eta 0) else 0 := by
  have h := flip c e v true i k
  rw [down] at h
  rw [show false = (!true) from rfl, h]
  simp only [levels,ite_true,Fin.revPerm_apply,Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem bc (e u v : ℂ) :
    step c e u false true * step c e v true false =
      Matrix.diagonal (fun i : Fin c.s =>
        sinh (i.val*c.eta 0) * sinh (e/2+c.eta 0-i.val*c.eta 0)) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases he : i=k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hz : i.val=0
    · simp [b,hz]
    let j : Fin c.s := ⟨i.val-1,by omega⟩
    have hj : i.val=j.val+1 := by simp [j];omega
    rw [sum_eq_single j]
    · rw [b,lower,ite_eq_left hj,ite_eq_left hj,hj]
      push_cast
      ring_nf
    · intro l _ hl
      rw [b,ite_eq_right (by exact fun h => hl (Fin.ext (by omega)) : ¬i.val=l.val+1),zero_mul]
    simp
  rw [ite_eq_right he]
  refine sum_eq_zero fun l _ => ?_
  rw [b,lower]
  split_ifs <;> first | omega | simp

theorem cb (e u v : ℂ) :
    step c e u true false * step c e v false true =
      Matrix.diagonal (fun i : Fin c.s =>
        sinh (e/2-i.val*c.eta 0) * sinh (i.val*c.eta 0+c.eta 0)) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases he : i=k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hz : i.val+1=c.s
    · have ht : i.val*c.eta 0+c.eta 0=c.s*c.eta 0 := by
        rw [← show (i.val:ℂ)+1=c.s by exact_mod_cast hz]
        ring
      rw [ht,c.last_zero,mul_zero]
      refine sum_eq_zero fun l _ => ?_
      rw [lower,ite_eq_right (by omega : ¬l.val=i.val+1),zero_mul]
    let j : Fin c.s := ⟨i.val+1,by omega⟩
    have hj : j.val=i.val+1 := rfl
    rw [sum_eq_single j]
    · rw [lower,b,ite_eq_left hj,ite_eq_left hj,hj]
      push_cast
      ring_nf
    · intro l _ hl
      rw [lower,ite_eq_right (by exact fun h => hl (Fin.ext h) : ¬l.val=i.val+1),zero_mul]
    simp
  rw [ite_eq_right he]
  refine sum_eq_zero fun l _ => ?_
  rw [lower,b]
  split_ifs <;> first | omega | simp

#print axioms bc
#print axioms cb
end XXZ.StringsIX.Highest.Ends
end

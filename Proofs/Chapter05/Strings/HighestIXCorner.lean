import StringsIX.HighestIXRatio
import StringsIX.HighestIXLast

/-! First column of the interior identity, for every input in the
symmetric spin space. No generic spectral or variation assumption. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def basis (a b : ℕ) := List.replicate a false ++ List.replicate b true

def entry (e v : ℂ) (a b : ℕ) :=
  word c e false (basis a b) v

def factor (e v : ℂ) :=
  sinh (v+((c.s:ℂ)-1)*c.eta 0) * sinh (v+e/2)

theorem first_column (hp : c.p.Coprime c.s) (e v : ℂ) {a b j : ℕ}
    (hs : a+b+2=c.s) (hj : j+1<c.s) (i : Fin c.s) :
    Spin.p (c.eta 0) (j+1) * entry c e v (a+1) (b+1) (j+1) i c.topHeight =
    (Spin.p (c.eta 0) (b+1) * factor c e v) *
      entry c e (v+c.eta 0) a b j i c.topHeight := by
  rw [entry,entry,basis,basis,strip,strip,seg_next]
  have he : v+((a+1:ℕ):ℂ)*c.eta 0 = v+c.eta 0+a*c.eta 0 := by push_cast;ring
  have ht : v+((a+1:ℕ):ℂ)*c.eta 0+b*c.eta 0 = v+((c.s:ℂ)-1)*c.eta 0 := by
    rw [← show ((a:ℂ)+b+2) = (c.s:ℂ) by exact_mod_cast hs]
    push_cast
    ring
  rw [ht,he]
  simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
  split
  · rename_i h
    have t := reduce_up c hp e v hs (j:=j-b) (by omega) i
    rw [show b+(j-b)+1=j+1 by omega] at t
    unfold factor
    linear_combination
      seg (c.eta 0) (v+c.eta 0+a*c.eta 0) b * sinh (v+((c.s:ℂ)-1)*c.eta 0) * t
  rw [mul_zero,mul_zero]

#print axioms first_column
end XXZ.StringsIX.Highest.Ends
end

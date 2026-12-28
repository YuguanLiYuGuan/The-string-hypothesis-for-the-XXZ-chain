import StringsIX.HighestIXOriginal
import StringsIX.HighestIXInput

/-! The interior restriction at a root of unity. Only one raising
relation is needed since all columns of height zero are known.
There is no generic-parameter continuation or cyclicity premise. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable {c : Resonance.Model} {T U : Family c}

theorem agrees.mul {k : Fin c.s} (h : agrees c T U k)
    {a b : ℕ} (hs : a+b+2=c.s) (j : ℕ) (M : Mat c.s) (i : Fin c.s) :
    (M * T a b j) i k = (M * U a b j) i k := by
  simp only [Matrix.mul_apply,h a b hs]

theorem agrees.advance {k l : Fin c.s} (hp : c.p.Coprime c.s) (hl : l.val=k.val+1)
    {e v : ℂ}
    (hT : ∀ a b, a+b+2=c.s → satisfies c e v (q c^a) (T a b) (tail c T a b))
    (hU : ∀ a b, a+b+2=c.s → satisfies c e v (q c^a) (U a b) (tail c U a b))
    (h : agrees c T U k) : agrees c T U l := by
  intro a b hs j i
  have hh : (Z c * tail c T a b j) i k = (Z c * tail c U a b j) i k := by
    by_cases hb : b=0
    · simp [tail,hb]
    simp only [tail,ite_eq_right hb,mul_smul_comm,Matrix.smul_apply,
      h.mul (show a+1+(b-1)+2=c.s by omega)]
  have eq : (q c^j • (T a b j * B c)) i k = (q c^j • (U a b j * B c)) i k := by
    rw [hT a b hs j,hU a b hs j]
    simp only [rhs,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,hh,h.mul hs]
  have ht := next_column hp hl (T a b j) i
  have hu := next_column hp hl (U a b j) i
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,ht.1,hu.1] at eq
  exact mul_right_cancel₀ ht.2 (mul_left_cancel₀ (pow_ne_zero _ (q_ne c)) eq)

theorem interior_columns (hp : c.p.Coprime c.s) (e v : ℂ) (k : Fin c.s) :
    agrees c (original c e v) (smaller c e v) k := by
  obtain ⟨j,hj⟩ := k
  induction j with
  | zero => exact first c hp e v
  | succ j ih =>
    exact agrees.advance (k:=⟨j,by omega⟩) hp rfl
      (fun a b hs => original_law c hp e v hs)
      (fun a b _ => smaller_law c e v a b) (ih (by omega))

theorem interior (hp : c.p.Coprime c.s) (e v : ℂ) {a b : ℕ} (hs : a+b+2=c.s) (j : ℕ) :
    Spin.p (c.eta 0) (j+1) • entry c e v (a+1) (b+1) (j+1) =
    (Spin.p (c.eta 0) (b+1) * factor c e v) • entry c e (v+c.eta 0) a b j := by
  ext i k
  exact interior_columns hp e v k a b hs j i

#print axioms agrees.advance
#print axioms interior_columns
#print axioms interior
end XXZ.StringsIX.Highest.Ends
end

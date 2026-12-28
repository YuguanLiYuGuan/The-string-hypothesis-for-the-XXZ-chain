import StringsIX.HighestIXFormula
import StringsIX.ReturnIXSimilarity

/-! Exactly at η = iπp/s all off-diagonal transitions from the
interior to either endpoint vanish. No cancellation of a
possibly zero sinh factor is needed for the diagonal. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem f_ne (hp : c.p.Coprime c.s) {j : ℕ} (hj : j < c.s) :
    f (c.eta 0) j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  have hi' := mem_range.mp hi
  exact c.midWeight_ne hp ⟨i,by omega⟩

theorem f_zero : f (c.eta 0) c.s = 0 := by
  have he := f_next (c.eta 0) (c.s-1)
  rw [Nat.sub_add_cancel c.hs,Spin.p,c.last_zero,mul_zero] at he
  exact he

theorem interior_zero (hp : c.p.Coprime c.s) {j : ℕ} (hj : 0 < j) (hs : j < c.s)
    (d v : ℂ) : paths (c.eta 0) d c.s v j = 0 := by
  have h := cleared (c.eta 0) d c.s (c.s-j) j v (by omega)
  rw [f_zero,zero_mul,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (f_ne c hp (by omega)) (f_ne c hp hs))

theorem once (x : ℂ) :
    seg (c.eta 0) (x+c.eta 0) c.s = c.phase * seg (c.eta 0) x c.s := by
  have hh := c.hs
  have h := seg_next (c.eta 0) (x+c.eta 0) (c.s-1)
  rw [Nat.sub_add_cancel hh, show x+c.eta 0+((c.s-1:ℕ):ℂ)*c.eta 0 =
      x+c.s*c.eta 0 by rw [Nat.cast_sub hh]; push_cast; ring,
    c.orbit,AnnalsGibbs.Inversion.Reorder.Fusion.Ends.sinh_period] at h
  have e := seg_first (c.eta 0) x (c.s-1)
  rw [Nat.sub_add_cancel hh] at e
  rw [h,e,Resonance.Model.phase]
  ring

theorem move (x : ℂ) (i : ℕ) :
    seg (c.eta 0) (x+i*c.eta 0) c.s = c.phase^i * seg (c.eta 0) x c.s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show x+((i+1:ℕ):ℂ)*c.eta 0=x+i*c.eta 0+c.eta 0 by push_cast; ring,once,ih,pow_succ]
    ring

theorem back (x : ℂ) (i : ℕ) :
    seg (c.eta 0) (x-i*c.eta 0) c.s = c.phase^i * seg (c.eta 0) x c.s := by
  have h := move c (x-i*c.eta 0) i
  rw [sub_add_cancel] at h
  conv_rhs => rw [h,← mul_assoc,← mul_pow,c.phase_sq,one_pow,one_mul]

#print axioms interior_zero
#print axioms move
#print axioms back
end XXZ.StringsIX.Highest.Ends
end

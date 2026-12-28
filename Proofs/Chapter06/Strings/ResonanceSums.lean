import StringsIX.OpSegFinite
import StringsIX.ResonanceScalar

/-! Lemma 5.4, separating the two end terms of the actual finite sums.
q, h denote the arrays at w and v, k the arrays at w-κ. In particular
v s = ω q 0 and v (s+1) = ω q 1 by the shift by a full period. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open XXZ.AnnalsGibbs.Inversion
open XXZ.StringsIX.Segment
variable {q v h k : ℕ → ℂ} {ω : ℂ} {s : ℕ}

theorem split_first (h : ℕ → ℂ) (hs : 1 ≤ s) (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0)
    {qp : ℂ} (hqp : q s = ω * qp) :
    F q h 0 s * q 1 = ω * h 0 * qp + F q h 1 s * q 0 := by
  have e := F_add q h (Nat.zero_le 1) hs
  rw [F_edge h h0 h1] at e
  rw [mul_comm _ (q 1), ← e,hqp]
  ring

theorem split_last (k : ℕ → ℂ) (hs : 1 ≤ s) (ho : ω^2=1)
    (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0)
    (hv : v s = ω * q 0) (hv' : v (s+1) = ω * q 1) :
    F v k 0 (s+1) * q 0 = ω * k s * v 0 + F v k 0 s * q 1 := by
  have hn : ω ≠ 0 := fun e => by simp [e] at ho
  have e := F_add v k (Nat.zero_le s) (Nat.le_succ s)
  rw [F_edge k (by rw [hv]; exact mul_ne_zero hn h0)
                (by rw [hv']; exact mul_ne_zero hn h1),hv,hv'] at e
  linear_combination -ω*e + (F v k 0 s * q 1 - F v k 0 (s+1) * q 0)*ho

theorem initial (hs : 1 ≤ s) (ho : ω^2=1) (hh : h 0 ≠ 0)
    (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0) (hv : q s = ω * q 0) (hv' : q (s+1) = ω * q 1) :
    (F q h 0 (s+1) - F q h 1 s) / (ω * h 0) = 1 + h s / h 0 := by
  have hn : ω ≠ 0 := fun e => by simp [e] at ho
  rw [period h0 (split_first h hs h0 h1 hv) (split_last h hs ho h0 h1 hv hv')]
  field_simp
  <;> ring

theorem shifted_sums (hs : 1 ≤ s) (ho : ω^2=1) (hh : h 0 ≠ 0)
    (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0)
    (hv : v s = ω * q 0) (hv' : v (s+1) = ω * q 1)
    {qp M r : ℂ} (hqp : q s = ω * qp)
    (hm : M*r = ω*(F v k 0 (s+1)-F v k 1 s)/h 0) :
    F q h 0 s * M * r =
      F q h 0 s * (k s / h 0) * (v 0 / q 0) + F v k 0 s * (qp / q 0) +
        (ω/h 0) * (F v k 0 s * F q h 1 s - F q h 0 s * F v k 1 s) :=
  eliminate ho h0 hh (split_first h hs h0 h1 hqp) (split_last k hs ho h0 h1 hv hv') hm

#print axioms split_first
#print axioms split_last
#print axioms initial
#print axioms shifted_sums
end XXZ.StringsIX.Resonance
end

import XXZ.PhaseFourGAngleEntryTail

/-! Step 69, step69_sum_alt.md §§4–5. Induction along the actual
suffix. At a tie the entries before the two final rows have zero
weight. The two cross terms in the final pair are both included. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles
open ScatteringPair

variable {α z : ℝ} {s i k : ℕ} {q : ScatteringPair} {w : Pair} {e : ℕ → Entry}

def Realizes (e : ℕ → Entry) (s i : ℕ) (z : ℝ) (k : ℕ) (q : ScatteringPair) :=
  tailT e s i = (q.sums s z).T ∧
  tailValue e s i (q.sums s z).M = predicted s z k q

theorem Realizes.flip (h : Realizes e s i z k q) (hq : q.Valid s z)
    (hz : 0 < z) (hs : 0 < s) (hk : q.A+q.B ≤ k+2) :
    Realizes e s i z k q.flip := by
  rw [Realizes,flip_sums,predicted_flip hq hz hs hk]
  exact h

theorem Realizes.unflip (h : Realizes e s i z k q.flip) (hq : q.Valid s z)
    (hz : 0 < z) (hs : 0 < s) (hk : q.A+q.B ≤ k+2) :
    Realizes e s i z k q := by
  rw [Realizes,flip_sums,predicted_flip hq hz hs hk] at h
  exact h

theorem Realizes.step (h : Realizes e s (i+1) z k (q.next s z)) (hq : q.Valid s z)
    (hz : 0 < z) (hs : 0 < s) (hi : i < s) (hlt : q.B < q.A)
    (he : e i = ordinaryEntry q s z) : Realizes e s i z (k+1) q := by
  have hu := ordinaryEntry_sums hq hz hlt
  have hv := h.2
  rw [hu.1] at hv
  constructor
  · rw [tailT_step e (show i < s+2 by omega),he,h.1,hu.2]
    ring
  · rw [tailValue_step e (show i < s+2 by omega),he,h.1,hv,
      ordinaryEntry_contribution hq hz hs hlt,predicted_left hlt]

theorem Realizes.skip (h : Realizes e s (i+1) z k q)
    (hi : i < s) (ht : q.A = q.B) (he : (e i).r = 0) :
    Realizes e s i z (k+1) q := by
  constructor
  · rw [tailT_step e (show i < s+2 by omega),he,mul_zero,zero_add,h.1]
  · rw [tailValue_step e (show i < s+2 by omega),he,mul_zero,sub_zero,h.2,
      predicted_tie ht,predicted_tie ht]
    simp [Entry.contribution,he]

theorem last_scaled (hq : q.Valid s z) (hs : 0 < s) (hz : 0 < z) :
    2*sinh (s*z)*scatteringLast (s*z) q.u q.v z =
      2*sinh (s*z-z)*(q.last.a-q.last.b)^2*sinh z^3 := by
  have hu : 0 < (q.u:ℝ) := Nat.cast_pos.mpr hq.hu
  have hv : 0 < (q.v:ℝ) := Nat.cast_pos.mpr hq.hv
  have hy := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hs) hz)
  have h1 : 2*adjCoeff q.u q.v = q.last.a := by
    simp only [adjCoeff,EndRows.a,last]
    field_simp
    ring
  have h2 : 2*adjCoeff q.v q.u = q.last.b := by
    simp only [adjCoeff,EndRows.b,last,add_comm (q.v:ℝ) q.u]
    field_simp
    ring
  rw [scatteringLast,h1,h2]
  field_simp

theorem terminal_realizes (m : Matches α s z w q) (hz : 0 < z)
    (hw : state α s = w) (he : q.A = q.B) :
    Realizes (actualEntry α s z) s s z 0 q := by
  have hs : 0 < s := Nat.cast_pos.mp m.spos
  have hA := (m.valid.tie he).1
  have hB := (m.valid.tie he).2
  have hL := m.actual_end_left hz hw he
  have hR := m.actual_end_right hz hw he
  constructor
  · rw [tailT,suffix_end,Finset.sum_insert (by simp : s ∉ ({s+1}:Finset ℕ)),Finset.sum_singleton,
      hL,hR,m.valid.last_sums he]
    simp only [recursionEntry,ScatteringPair.flip,EndRows.sums,last,hA,hB,Nat.cast_one,one_mul]
    ring
  · rw [tailValue_end,hL,hR,predicted_tie he,hA,Nat.cast_one,one_mul,last_scaled m.valid hs hz]
    change _ = q.last.contribution (q.M s z 0) (sinh z) (cosh z) + _
    simp only [sums,recursionEntry,ScatteringPair.flip,Entry.cross,EndRows.contribution,
      last,hA,hB,Nat.cast_one,one_mul,m.sign]
    ring

theorem realizes_suffix (hz : 0 < z) (m : Matches α s z w q)
    (hw : state α i = w) (ht : i+k=s) (hk : q.A+q.B ≤ k+2) :
    Realizes (actualEntry α s z) s i z k q := by
  induction k generalizing i w q with
  | zero =>
    have ha := m.valid.ha
    have hb := m.valid.hb
    have hi : i=s := by omega
    subst i
    exact terminal_realizes m hz hw (by omega)
  | succ k ih =>
    have hi : i<s := by omega
    have hs : 0<s := by omega
    have hn : state α (i+1)=w.advance α := by rw [state, hw]
    rcases lt_trichotomy q.B q.A with h|h|h
    · rw [Pair.advance,ite_eq_left (m.order.mp h)] at hn
      have hb := m.valid.hb
      have hu : (q.next s z).A + (q.next s z).B ≤ k+2 := by
        simp only [ScatteringPair.next]
        omega
      exact (ih (m.left h) hn (by omega) hu).step m.valid hz hs hi h (m.actual_left hz hw hi h)
    · have he : q.A=q.B := h.symm
      obtain ⟨ha,hb⟩ := m.valid.tie he
      have h1 : ¬ w.b α < w.a α := fun h' => (m.order.mpr h').ne h
      have h2 : ¬ w.a α < w.b α := fun h' => (m.order'.mpr h').ne he
      rw [Pair.advance,ite_eq_right h1,ite_eq_right h2] at hn
      exact (ih m hn (by omega) (by omega)).skip hi he (m.actual_tie hw hi he)
    · rw [Pair.advance,ite_eq_right (not_lt.mpr (m.order'.mp h).le),ite_eq_left (m.order'.mp h)] at hn
      have ha := m.valid.ha
      have hu : (q.flip.next s z).A+(q.flip.next s z).B≤k+2 := by
        simp only [ScatteringPair.next,ScatteringPair.flip]
        omega
      have hv := ih (m.right h) hn (by omega)
        (by simp only [ScatteringPair.flip,ScatteringPair.next]; omega)
      have hx := hv.unflip (m.valid.flip.next h) hz hs hu
      have hy := hx.step m.valid.flip hz hs hi h (m.actual_right hz hw hi h)
      exact hy.unflip m.valid hz hs hk

end XXZ.Step70.Angles.StringAngles

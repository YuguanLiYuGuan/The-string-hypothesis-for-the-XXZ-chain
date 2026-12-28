import XXZ.PhaseFourGAngleEntrySum

/-! Step 69, step69_sum_alt.md §§4–5. The recursive expression for a
suffix consists of H and the nonderivative sum multiplied by 2Y. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

open ScatteringPair

def predicted (s : ℕ) (z : ℝ) (k : ℕ) (q : ScatteringPair) :=
  Hsum s z k q + 2*sinh (s*z) * scatteringRemainderTail (s*z) z k q.u q.v q.A q.B

variable {s p k : ℕ} {z : ℝ} {q : ScatteringPair}

theorem predicted_tie (he : q.A = q.B) (s : ℕ) (z : ℝ) (k : ℕ) :
    predicted s z k q = q.lastContribution s z +
      2*sinh (s*z) * scatteringLast (s*z) q.u q.v (q.A*z) := by
  cases k <;> simp [predicted,Hsum,scatteringRemainderTail,he]

theorem predicted_left (hlt : q.B < q.A) (s : ℕ) (z : ℝ) (k : ℕ) :
    predicted s z (k+1) q = (q.row z).contribution (q.sums s z) +
      2*sinh (s*z)*scatteringOrdinary (s*z) q.u q.v (q.A*z) (q.B*z) +
      predicted s z k (q.next s z) := by
  simp only [predicted,Hsum,scatteringRemainderTail,ite_eq_left hlt,ScatteringPair.next]
  ring

theorem predicted_right (hlt : q.A < q.B) (s : ℕ) (z : ℝ) (k : ℕ) :
    predicted s z (k+1) q = (q.flip.row z).contribution (q.flip.sums s z) +
      2*sinh (s*z)*scatteringOrdinary (s*z) q.v q.u (q.B*z) (q.A*z) +
      predicted s z k (q.flip.next s z) := by
  simp only [predicted,Hsum,scatteringRemainderTail,ite_eq_right (not_lt.mpr hlt.le),
    ite_eq_left hlt,ScatteringPair.next,ScatteringPair.flip]
  ring

theorem predicted_stable (hq : q.Valid s z) (hk : q.A+q.B ≤ k+2) :
    predicted s z (k+1) q = predicted s z k q := by
  have ha := hq.ha
  have hb := hq.hb
  induction k generalizing q with
  | zero =>
    have he : q.A = q.B := by omega
    rw [predicted_tie he,predicted_tie he]
  | succ k ih =>
    rcases lt_trichotomy q.B q.A with h|h|h
    · have hn := hq.next h
      have h₁ := ih hn (by simp only [ScatteringPair.next]; omega) hn.ha hn.hb
      rw [predicted_left h,predicted_left h,h₁]
    · rw [predicted_tie h.symm,predicted_tie h.symm]
    · have hn := hq.flip.next h
      have h₁ := ih hn (by simp only [ScatteringPair.next,ScatteringPair.flip]; omega) hn.ha hn.hb
      rw [predicted_right h,predicted_right h,h₁]

theorem predicted_flip (hq : q.Valid s z) (hz : 0 < z) (hs : 0 < s) (hk : q.A+q.B ≤ k+2) :
    predicted s z k q.flip = predicted s z k q := by
  have hk' : q.flip.A+q.flip.B ≤ k+2 := (add_comm _ _).trans_le hk
  have hH : Hsum s z k q.flip = Hsum s z k q := by
    have h1 := hq.flip.Hsum_eq hz k hk'
    rw [flip_sums] at h1
    linarith [hq.Hsum_eq hz k hk]
  have hy := mul_pos (Nat.cast_pos.mpr hs) hz
  rw [predicted,predicted,hH,
    scatteringRemainderTail_eq hy hz hq.flip.ha hq.flip.hb hq.flip.hu hq.flip.hv k hk',
    scatteringRemainderTail_eq hy hz hq.ha hq.hb hq.hu hq.hv k hk]
  simp only [ScatteringPair.flip,quadraticTail_swap z k q.v q.u q.B q.A,
    adjSquare_swap q.v q.u]

theorem ordinaryEntry_data (hq : q.Valid s z) :
    let e := ordinaryEntry q s z
    e.D = (q.row z).D ∧ e.D' = (q.row z).D' ∧ e.t = (q.row z).t ∧
      e.t' = (q.row z).t' ∧ e.r = (q.row z).r := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simp only [ordinaryEntry,recursionEntry,row,t,left_zero]
  · have h := (((q.left_deriv z).sinh).const_mul q.σ).deriv
    rw [left_zero] at h
    change -(q.u:ℝ)*cosh (q.A*z) = deriv (fun x => q.σ*sinh (q.left z x)) 0
    rw [h]
    linear_combination (q.u:ℝ)*cosh (q.A*z)*hq.sign
  · simp only [ordinaryEntry,recursionEntry,row,ScatteringPair.r,left_zero,right_zero]

theorem ordinaryEntry_sums (hq : q.Valid s z) (hz : 0 < z) (hlt : q.B < q.A) :
    let e := ordinaryEntry q s z
    ((q.next s z).sums s z).M = (q.sums s z).M - e.D*e.r ∧
    ((q.next s z).sums s z).T = (q.sums s z).T - e.t*e.r := by
  obtain ⟨hD,_,ht,_,hr⟩ := ordinaryEntry_data hq
  dsimp only
  rw [hq.sums_next hlt hz,hD,ht,hr]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 550000 in
theorem ordinaryEntry_contribution (hq : q.Valid s z) (hz : 0 < z) (hs : 0 < s)
    (hlt : q.B < q.A) :
    (ordinaryEntry q s z).contribution (q.sums s z).M ((q.next s z).sums s z).T =
      (q.row z).contribution (q.sums s z) +
        2*sinh (s*z)*scatteringOrdinary (s*z) q.u q.v (q.A*z) (q.B*z) := by
  let e := ordinaryEntry q s z
  have hY := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hs) hz)
  have hc : 2*e.b*e.r*(e.t*e.r + 2*((q.next s z).sums s z).T) =
      2*sinh (s*z)*scatteringOrdinary (s*z) q.u q.v (q.A*z) (q.B*z) := by
    have hT : ((q.next s z).sums s z).T = scatteringT ((q.u:ℝ)+q.v) q.v
        (q.A*z-q.B*z) (q.B*z) q.σ := by
      simp only [sums,ScatteringPair.T,left_zero,right_zero,ScatteringPair.next,
        Nat.cast_sub hlt.le,Nat.cast_add,sub_mul]
    rw [hT,← scatteringOrdinary_signed _ _ _ _ _ hq.sign]
    simp only [e,ordinaryEntry,recursionEntry]
    field_simp
  obtain ⟨hD,hD',ht,ht',hr⟩ := ordinaryEntry_data hq
  rw [Entry.contribution]
  refine congrArg₂ (· + ·) ?_ hc
  rw [hq.sums_next hlt hz,hD,hD',ht,ht',hr]
  rfl

end XXZ.Step70.Angles.StringAngles

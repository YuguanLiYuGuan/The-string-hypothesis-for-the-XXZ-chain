import XXZ.PhaseFourGAngleEntryInduction

/-! Steps 69–70. Identify the finite ordered sum with the expression
obtained by summing the Euclidean recursion. This closes the rational
identity for the determinant integral and hence its irrational limit. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles
open ScatteringPair

variable {p s : ℕ} {z : ℝ}

theorem tailValue_start (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    tailValue (actualEntry ((p:ℝ)/s) s z) s 0 (4*sinh (s*z)) =
      predicted s z (s-2) (ScatteringPair.start s z p) := by
  have m := matches_start hp hs hr z
  have hk : (ScatteringPair.start s z p).A+(ScatteringPair.start s z p).B ≤ s-2+2 := by
    simp only [ScatteringPair.start]
    omega
  have h := (realizes_suffix (i:=0) (k:=s) hz m rfl (by omega) (by omega)).2
  have hM : (initialSums ((s-p:ℕ)*z) (p*z)).M = 4*sinh (s*z) := by
    simp only [initialSums,Nat.cast_sub hs.le,sub_mul,sub_add_cancel]
  rw [ScatteringPair.start_sums hs,hM] at h
  have h1 := predicted_stable m.valid hk
  have h2 := predicted_stable m.valid (k:=s-2+1) (by omega)
  rw [show s-2+1+1=s by omega] at h2
  exact h.trans (h2.trans h1)

theorem scatteringQuotient_eq_row (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    scatteringQuotient p s z = rowQuotient p s z := by
  have hY := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  rw [rowQuotient_tail hp hs hz,tailValue_start hp hs hr hz,scatteringQuotient,predicted]
  simp only [scatteringRemainder,ScatteringPair.start]
  rw [add_div, mul_div_cancel_left₀ _ (show 2*sinh (s*z) ≠ 0 by positivity),add_assoc]

end StringAngles
open StringAngles


theorem scatteringIntegral_eq_rationalDetValue {p s : ℕ} (hp : 0 < p) (hs : p < s)
    (hr : Nat.Coprime p s) : scatteringIntegral p s = rationalDetValue p s :=
  scatteringIntegral_eq_of_rows hp hs hr fun _ hz => scatteringQuotient_eq_row hp hs hr hz

theorem rationalDetValue_eq_G {p s : ℕ} (hp : 0 < p) (hs : p < s)
    (hr : Nat.Coprime p s) : rationalDetValue p s = G ((p:ℝ)/s) :=
  (scatteringIntegral_eq_rationalDetValue hp hs hr).symm.trans (G_scattering_integral hp hs hr).2

theorem detIntegral_G {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α :=
  detIntegral_G_of_scattering hα hi fun _ _ hp _ hr =>
    scatteringIntegral_eq_rationalDetValue hp (by omega) hr

end XXZ.Step70.Angles


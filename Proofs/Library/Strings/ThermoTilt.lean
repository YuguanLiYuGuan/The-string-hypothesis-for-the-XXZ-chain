import StringsIX.ThermoEvents
import StringsIX.ThermoLaw
import StringsIX.ThermoPress

/-! Detecting a possible pair of subgradients. The test field varies
on the scale 1/n, while the cut cost is uniform. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Product Step61.Site.Fusion.Spin.Pass Bethe XXZ.StringsIX.Thermo Real Finset
variable {b Δ z C a x d K T : ℝ} {n : ℕ}
set_option maxHeartbeats 1400000

theorem tilt_estimate
    (h : ∀ y, pressure b Δ z - z*a ≤ pressure b Δ y - y*a)
    (hc : 16*size b z Δ ≤ C)
    (hc' : 16*size b (z+K/n) Δ ≤ C)
    (hn : 0 < n) (w : Word n) :
    spinLaw b Δ (z+K/n) n w ≤ spinLaw b Δ z n w *
      exp (2*uniformCost C + K*(moment w/n-a)) := by
  have h₁ := (abs_le.mp ((pressure_rate b Δ _ hc).2 n hn)).2
  have h₂ := (abs_le.mp ((pressure_rate b Δ _ hc').2 n hn)).1
  have hs := mul_le_mul_of_nonneg_right (h (z+K/n)) (Nat.cast_nonneg (α:=ℝ) n)
  have he : K/n*a*n = K*a := by field_simp
  have he' : K/n*moment w = K*(moment w/n) := by ring
  rw [prob_change b Δ z,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (prob_pos _ _ _ _ _).le
  rw [Real.exp_le_exp]
  linarith only [h₁,h₂,hs,he,he']

def low (n : ℕ) (x : ℝ) := univ.filter (fun w : Word n => moment w/n ≤ x)

theorem low_lower
    (h : ∀ y, pressure b Δ z - z*a ≤ pressure b Δ y - y*a)
    (hc : 16*size b z Δ ≤ C) (hc' : 16*size b (z+(-K)/n) Δ ≤ C)
    (hn : 0 < n) (hk : 0 < K) (he : exp (2*uniformCost C-K*(x-a)) ≤ 1/2) :
    (1/2)/exp (2*uniformCost C+K*(a+1/2)) ≤ event (spinLaw b Δ z n) (low n x) := by
  have hp := law_control b Δ z hc
  have hq := law_control b Δ _ hc'
  refine event_lower (hp.nonneg n) (hp.total n) (hq.total n) (exp_pos _) ?_ ?_
  · intro w _
    refine (tilt_estimate h hc hc' hn w).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hp.nonneg _ _))
    have hm : -(1/2) ≤ moment w/n := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold moment
      linarith [Nat.cast_nonneg (α:=ℝ) (numberDown w)]
    nlinarith
  · intro w hw
    have hx : x < moment w/n := by simpa [low] using hw
    refine (tilt_estimate h hc hc' hn w).trans
      (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ?_).trans he) (hp.nonneg _ _))
    nlinarith

theorem low_upper
    (h : ∀ y, pressure b Δ z - z*d ≤ pressure b Δ y - y*d)
    (hc : 16*size b z Δ ≤ C) (hc' : 16*size b (z+T/n) Δ ≤ C)
    (hn : 0 < n) (ht : 0 < T) (x : ℝ) :
    event (spinLaw b Δ (z+T/n) n) (low n x) ≤ exp (2*uniformCost C-T*(d-x)) := by
  have hp := law_control b Δ z hc
  refine event_upper (hp.nonneg n) (hp.total n) (exp_pos _).le ?_
  intro w hw
  have hx : moment w/n ≤ x := (mem_filter.mp hw).2
  refine (tilt_estimate h hc hc' hn w).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hp.nonneg _ _))
  nlinarith

#print axioms tilt_estimate
#print axioms low_lower
#print axioms low_upper
end XXZ.AnnalsGibbs.Gibbs.Bond
end

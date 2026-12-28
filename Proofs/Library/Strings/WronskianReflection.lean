import StringsIX.WronskianNormalize
import StringsIX.WronskianBound
import AnnalsGibbs.QWeights

/-! The reflection zeros follow from the actual even Q polynomial
and the two boundary factors, also for singular Bethe roots. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex AnnalsGibbs
variable {L N M : ℕ} {p : Fin (N+1) → ℂ} {q : Fin (M+1) → ℂ}
  {η z : ℂ} {g h : ℝ} {τ : ℂ → ℂ}
set_option maxHeartbeats 1200000

theorem ends_plus (q : Fin (M+1) → ℂ) {u : ℂ} (hu : sinh (2*u) = 0) :
    ends q (2*u+η) = ends q (2*u-η) := by
  have hh : sinh ((2*u+η)/2)^2 = sinh ((2*u-η)/2)^2 := by
    rw [show (2*u+η)/2 = u+η/2 by ring,show (2*u-η)/2 = u-η/2 by ring,
      sinh_add,sinh_sub]
    rw [sinh_two_mul,mul_eq_zero,mul_eq_zero,or_iff_right two_ne_zero] at hu
    rcases hu with hu|hu <;> rw [hu] <;> ring
  simp only [ends,hh]

theorem open_vanish (p : Fin (N+1) → ℂ) (q : Fin (M+1) → ℂ) (η : ℂ) (g h : ℝ)
    (u : ℂ) (hu : sinh (2*u) = 0) :
    W (ends p) (ends q) (B η g h) (fun x => B η g h (-x)) η u = 0 := by
  have hb : B η g h (-u) = B η g h u := by
    simp only [B,Q.ends,Q.boundary,sinh_neg,cosh_neg]
    rw [sinh_two_mul,mul_eq_zero,mul_eq_zero,or_iff_right two_ne_zero] at hu
    rcases hu with hu|hu <;> rw [hu] <;> ring
  rw [W,ends_plus p hu,ends_plus q hu,hb,sub_self]

def Hit (F : ℂ → ℂ) := ∃ x, F x ≠ 0

theorem per_hit (hp : p ≠ 0) (r : ℂ) : Hit (fun u => per p (2*u+r)) := by
  by_contra ha
  apply hp
  apply (Q.hyperbolic 0).periodic_indep 0 N (fun _ => 0) 1
  funext w
  change per p w = 0
  by_contra h
  exact ha ⟨(w-r)/2,by simpa only [show 2*((w-r)/2)+r = w by ring] using h⟩

theorem ends_hit (hp : p ≠ 0) (r : ℂ) : Hit (fun u => ends p (2*u+r)) := by
  by_contra ha
  apply hp
  apply (Q.hyperbolic 0).open_indep 0 N (fun _ => 0) 0 0
  funext w
  change ends p w = 0
  by_contra h
  exact ha ⟨(w-r)/2,by simpa only [show 2*((w-r)/2)+r = w by ring] using h⟩

#print axioms open_vanish
#print axioms per_hit
#print axioms ends_hit
end XXZ.StringsIX.Wronskian
end

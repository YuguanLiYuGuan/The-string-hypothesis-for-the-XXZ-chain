import StringsIX.SourceIXAnalytic
import StringsIX.SourceIXCommon

/-! For each fixed number of thermal pairs, one neighborhood works for all spectral parameters at once. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


theorem near_regular :
    ∀ᶠ y : ℂ in 𝓝 0, sinh (rapid c 0-rapid c y+c.eta 0) ≠ 0 ∧
    sinh (rapid c 0-rapid c y)^2-sinh (c.eta 0)^2 ≠ 0 := by
  have h : sinh (c.eta 0) ≠ 0 := by
    rw [←shift_eta]
    exact shift_nonzero c
  refine Filter.Eventually.and ?_ ?_
  · apply ContinuousAt.eventually_ne
    · unfold rapid
      fun_prop
    simpa using h
  · apply ContinuousAt.eventually_ne
    · unfold rapid
      fun_prop
    simp [h]

theorem fundamental {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ y : ℂ, column c z p y (a.line p) =
        column c z p y (a.line p) (distinguished c n) • a.line p := by
  filter_upwards [selected a] with p hp y
  funext i
  refine (regular c z p (a.line p) i).eqOn_of_preconnected_of_eventuallyEq
    ((regular c z p (a.line p) (distinguished c n)).mul
      (analyticOnNhd_const (v := a.line p i))) isPreconnected_univ
      (Set.mem_univ (0:ℂ)) ?_ (Set.mem_univ y)
  filter_upwards [near_regular c] with t ht
  exact congrFun (hp t ht.1 ht.2) i

#print axioms near_regular
#print axioms fundamental
end XXZ.StringsIX.Highest.Exchange
end

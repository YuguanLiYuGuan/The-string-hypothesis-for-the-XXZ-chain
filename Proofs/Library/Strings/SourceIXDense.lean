import StringsIX.SourceIXStart

/-! Remove the apparent singularities at zeros of the bulk factor. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction

theorem near_bulk (b : Variables n) (m : ℕ) (l : List (Sites n)) (t : ℂ) :
    ∀ᶠ y in 𝓝[≠] t, bulk (c.eta 0) (along c b y) l m ≠ 0 := by
  induction l with
  | nil => simp [bulk]
  | cons i l ih =>
    let r := ColumnTrace.shift (weights c) b i / 2
    let s (y : ℂ) := sinh (r + y + m * c.eta 0)
    have ha : AnalyticOnNhd ℂ s Set.univ :=
      fun _ _ => Complex.analyticAt_sinh.comp (f:=fun y => r + y + m * c.eta 0)
        ((analyticAt_const.add analyticAt_id).add analyticAt_const)
    have hs : ∀ᶠ y in 𝓝[≠] t, s y ≠ 0 := by
      rcases (ha t (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
      · have he : s =ᶠ[𝓝 t] fun _ => (0:ℂ) := h
        have h0 := ha.eqOn_of_preconnected_of_eventuallyEq
          (analyticOnNhd_const (v:=(0:ℂ))) isPreconnected_univ
          (Set.mem_univ t) he (Set.mem_univ (c.eta 0 - r - m*c.eta 0))
        have hn : sinh (c.eta 0) ≠ 0 := by rw [←shift_eta];exact shift_nonzero c
        exact False.elim (hn (by
          change sinh (r+(c.eta 0-r-m*c.eta 0)+m*c.eta 0) = 0 at h0
          convert h0 using 2
          ring))
      exact h
    filter_upwards [hs,ih] with y h1 h2
    exact mul_ne_zero h1 h2

theorem regular_pass (m : ℕ) (b : Variables n) (l : List (Sites n)) (f : Aux (Sites n))
    (k : ℕ) (x : Sites n → Bool) (y : ℂ) :
    AnalyticAt ℂ (fun t => Step61.Site.Fusion.pass m (c.eta 0)
      (along c b t) l f k x) y := by
  have hd (i : Sites n) (r : ℕ) :
      AnalyticAt ℂ (fun t => sinh (along c b t i+r*c.eta 0)) y :=
    Complex.analyticAt_sinh.comp (f:=fun t => along c b t i+r*c.eta 0)
      ((analyticAt_const.add analyticAt_id).add analyticAt_const)
  induction l generalizing k x with
  | nil => exact analyticAt_const
  | cons i l ih =>
    simp only [Step61.Site.Fusion.pass,Step61.Site.Fusion.gate]
    split_ifs <;> first
      | exact ((hd i _).mul (ih _ _)).add (analyticAt_const.mul (ih _ _))
      | exact ((hd i _).mul (ih _ _)).add analyticAt_const

#print axioms near_bulk
#print axioms regular_pass
end XXZ.StringsIX.Highest.Join
end

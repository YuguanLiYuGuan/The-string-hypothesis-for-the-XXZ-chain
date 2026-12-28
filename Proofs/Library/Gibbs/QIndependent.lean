import AnnalsGibbs.QBoundary

/-! Linear independence of the periodic homogeneous monomials and
open powers used in Lemma 2.1. Only local behaviour at zero is needed. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q

variable {s c τ : ℂ → ℂ} {η z : ℂ}

/-- Read off the constant coefficient, remove one factor of s on a
punctured neighbourhood, and repeat. -/
theorem independent_powers (hs : AnalyticAt ℂ s 0) (hc : AnalyticAt ℂ c 0)
    (hz : s 0 = 0) (hn : c 0 ≠ 0) (hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), s w ≠ 0)
    (M : ℕ) (q : Fin (M+1) → ℂ)
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      (∑ j : Fin (M+1), s w ^ j.val * c w ^ (M - j.val) * q j) = 0) : q = 0 := by
  induction M with
  | zero =>
    obtain ⟨w,hw⟩ := he.exists
    funext j
    rw [show j = 0 from @Subsingleton.elim (Fin 1) _ j 0]
    simpa using hw
  | succ M ih =>
    have ha : AnalyticAt ℂ
        (fun w => ∑ j : Fin (M+2), s w ^ j.val * c w ^ (M+1 - j.val) * q j) 0 := by
      apply Finset.analyticAt_fun_sum
      intro j _
      exact ((hs.pow _).mul (hc.pow _)).mul analyticAt_const
    have h0 := (ha.frequently_zero_iff_eventually_zero.mp he.frequently).self_of_nhds
    rw [Fin.sum_univ_succ] at h0
    have hq : q 0 = 0 := by
      simp only [hz,Fin.val_zero,pow_zero,tsub_zero,one_mul,Fin.val_succ,
        zero_pow (Nat.succ_ne_zero _),zero_mul,Finset.sum_const_zero,add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hn)
    have htail : (fun j : Fin (M+1) => q j.succ) = 0 := by
      apply ih
      filter_upwards [he,hp] with w hw hne
      rw [Fin.sum_univ_succ,hq,mul_zero,zero_add] at hw
      apply (mul_eq_zero.mp (show s w * _ = 0 from ?_)).resolve_left hne
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hw
      rw [Fin.val_succ,Nat.succ_sub_succ_eq_sub,pow_succ]
      ring
    funext j
    exact Fin.cases hq (fun k => congrFun htail k) j

theorem periodic_independent (hs : AnalyticAt ℂ s 0) (hc : AnalyticAt ℂ c 0)
    (hz : s 0 = 0) (hn : c 0 ≠ 0) (hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), s w ≠ 0)
    (L M : ℕ) (q : Fin (M+1) → ℂ)
    (he : (periodic L M s c τ η z).eval q = 0) : q = 0 := by
  apply independent_powers hs hc hz hn hp M q
  exact .of_forall fun w => by
    simpa [Equation.eval,periodic,dotProduct,mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
      using congrFun he (2*w)

theorem open_independent (hs : AnalyticAt ℂ s 0) (hz : s 0 = 0)
    (hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), s w ≠ 0)
    (L M : ℕ) (g h : ℝ) (q : Fin (M+1) → ℂ)
    (he : (openEnds L M s c τ η g h).eval q = 0) : q = 0 := by
  apply independent_powers (s := fun w => s w ^ 2) (c := fun _ => 1)
    (hs.pow 2) analyticAt_const (by simp [hz]) one_ne_zero
    (hp.mono fun w hw => pow_ne_zero 2 hw) M q
  exact .of_forall fun w => by
    simpa [Equation.eval,openEnds,dotProduct,mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
      using congrFun he (2*w)

end XXZ.AnnalsGibbs.Q

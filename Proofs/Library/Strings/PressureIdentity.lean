import StringsIX.PressureMatch

/-! Analytic continuation of the pressure from the two equations in §4.
K = convolution with s in the adjacent rows. T = convolution in row 1 at x = 0.
`column` is the order-n expansion coming from n temperature pairs, and
`axis` is the expansion of the infinite-system solution. -/
noncomputable section
namespace XXZ.StringsIX.Column
open Complex
variable {ι : Type*} {p P : ℝ → ℂ} {X : ℕ → ι → ℝ → ℂ} {Y : ι → ℝ → ℂ}

theorem correction (u v g Δ e : ℂ)
    (ha : 2*(Real.pi:ℂ)*g*(u+v) = Δ) (he : e = 4*(Real.pi:ℂ)*g*u) :
    2*(Real.pi:ℂ)*g*(u-v) = e-Δ := by
  rw [he,← ha]
  ring

theorem pressure (K : (ι → ℂ) →+ (ι → ℂ)) (T : (ι → ℂ) → ℂ)
    (source : ι → ℂ) (Δ e : ℂ)
    (hp : AnalyticOnNhd ℝ p Set.univ) (hP : AnalyticOnNhd ℝ P Set.univ)
    (hz : p 0 = P 0)
    (hx : ∀ n i, AnalyticAt ℝ (X n i) 0)
    (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hslit : ∀ i, 1 + exp (Y i 0) ∈ slitPlane)
    (h0 : ∀ n i, X n i 0 = Y i 0)
    (hb : ∀ n m, 0 < m → m ≤ n → Bounded (order (X n) m - order Y m))
    (column : ∀ n m, 0 < m → m ≤ n →
      order (X n) m = K (logOrder (X n) m) + if m = 1 then source else 0)
    (axis : ∀ m, 0 < m → order Y m = K (logOrder Y m) + if m = 1 then source else 0)
    (absorb : ∀ u, Bounded u → u = K (fun i => q (Y i 0)*u i) → u = 0)
    (leading : ∀ n, 0 < n →
        iteratedDeriv n p 0 + (if n=1 then Δ else 0) =
        T (logOrder (X n) n) - (if n=1 then e-Δ else 0))
    (thermo : ∀ n, 0 < n →
        iteratedDeriv n P 0 = T (logOrder Y n) - (if n=1 then e else 0)) :
    p = P := by
  apply XXZ.AnnalsGibbs.Distinct.Taylor.unique hp hP
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa only [iteratedDeriv_zero] using hz
  have ha : logOrder (X n) n = logOrder Y n := by
    apply (agreement K (hx n) hy (fun i => by rw [h0]; exact hslit i) (h0 n)
      (hb n) _ _ n le_rfl).2
    · intro m hm hmn
      rw [column n m hm hmn,axis m hm,add_sub_add_right_eq_sub,map_sub]
    · intro u hu he
      apply absorb u hu
      simpa only [h0] using he
  have he := leading n hn
  rw [ha] at he
  rw [thermo n hn]
  by_cases hn1 : n = 1
  · rw [ite_eq_left hn1,ite_eq_left hn1] at he
    rw [ite_eq_left hn1]
    suffices ht : iteratedDeriv n p 0 + Δ = T (logOrder Y n) - e + Δ by exact add_right_cancel ht
    exact he.trans (by ring)
  · simpa only [ite_eq_right hn1, add_zero,sub_zero] using he

#print axioms correction
#print axioms pressure
end XXZ.StringsIX.Column
end

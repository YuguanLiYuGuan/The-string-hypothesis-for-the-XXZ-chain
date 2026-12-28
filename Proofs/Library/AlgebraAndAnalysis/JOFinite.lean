import XXZ.Paper93BHRSmall

/-!
# Proposition 3.7 for the actual coordinates, including short lengths

An input solving the equation in the original chart determines the same
R, f and H in the group equation. For n < m, HR.short_groups already
provides the five simultaneous estimates for every zero of that equation.
We apply it to this particular encoded point.
-/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.HR
open Step37 FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step65.Orbits.Rational

/-- Identification at every length, for any admissible correction polynomial. -/
theorem encoded_zero {n m k d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k * m ≤ n)
    {w : Normal n m k 0} {x : Param n m k 0} (hc : output w d (angle d m, x) = baseOffset n)
    {U : ℂ[X]} (hu : U.degree < m) (he : Corrects m d U) :
    let s : Shape := ⟨n, m, k, d, hm, hd, hk⟩
    let y := encodeInput w d U x
    s.Φ y = 0 ∧ s.R y = Chart.monic x.1 ∧ s.F y = centerPolynomial x.2.1 ∧
      s.H y = harm w d U x := by
  have hz : target (n := n) 0 = baseOffset n := by
    have h := basePoly_eval (n := n) 0
    rw [map_zero, map_zero, zero_add] at h
    exact h.symm
  have h := output_site hm hd hk (Nat.zero_le k) hu he w x
  exact ⟨target_inj n (h.symm.trans (hc.trans hz.symm)),
    Chart.encoded (by omega : 0 < m) hk (Nat.zero_le k) hu w d x⟩

/-- In the short range, the constant is uniform over all chart inputs
and remains valid for the point encoded by any admissible correction. -/
theorem short_encoded {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, 1 ≤ n → n < m → ∀ (hk : k * m ≤ n)
      {w : Normal n m k 0} {x : Param n m k 0}, output w d (angle d m, x) = baseOffset n →
      ∀ {U : ℂ[X]}, U.degree < m → Corrects m d U →
      let s : Shape := ⟨n, m, k, d, hm, hd, hk⟩
      let y := encodeInput w d U x
      s.Φ y = 0 ∧ s.R y = Chart.monic x.1 ∧ s.F y = centerPolynomial x.2.1 ∧
        s.H y = harm w d U x ∧ groupEstimates s y (Real.exp (C*n*Real.log (2*n))) := by
  obtain ⟨C, hC, h⟩ := short_groups hd h₀ h₁
  refine ⟨C, hC, ?_⟩
  intro n k hn hs hk w x hc U hu he
  let s : Shape := ⟨n, m, k, d, hm, hd, hk⟩
  obtain ⟨hz, hR, hF, hH⟩ := encoded_zero hm hd hk hc hu he
  exact ⟨hz, hR, hF, hH, (h s rfl rfl hn hs (encodeInput w d U x) hz).2⟩

/-- The same point has the specified R and f and satisfies all five bounds. -/
theorem short_estimates {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, 1 ≤ n → n < m → ∀ (hk : k * m ≤ n)
      {w : Normal n m k 0} {x : Param n m k 0}, output w d (angle d m, x) = baseOffset n →
      ∃ y : Step61.Limit.Point n, let s : Shape := ⟨n, m, k, d, hm, hd, hk⟩
        s.Φ y = 0 ∧ s.R y = Chart.monic x.1 ∧ s.F y = centerPolynomial x.2.1 ∧
          groupEstimates s y (Real.exp (C*n*Real.log (2*n))) := by
  obtain ⟨C, hC, h⟩ := short_encoded hm hd h₀ h₁
  obtain ⟨U, hu, he⟩ := correction hm hd
  refine ⟨C, hC, ?_⟩
  intro n k hn hs hk w x hc
  obtain ⟨hz, hR, hF, _, hG⟩ := h hn hs hk hc hu he
  exact ⟨encodeInput w d U x, hz, hR, hF, hG⟩

end XXZ.Paper93B.HR
end

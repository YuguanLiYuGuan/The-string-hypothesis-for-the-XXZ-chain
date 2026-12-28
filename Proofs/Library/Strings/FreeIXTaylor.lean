import StringsIX.FreeIXOdd

/-! The midline of Proposition 5.6. The matching still needed here is
between finite column coefficients and the proposed equilibrium formula.
No uniform limit in the number of temperature pairs is an input. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open MeasureTheory Filter Set Complex Finset
open AnnalsGibbs Model Resonance.Opp.Primitive Highest
open scoped Topology
set_option maxHeartbeats 900000
variable {c : Model} {z : ℝ} {x : ℝ} {W : ℝ → ℝ → ℝ} {m : ℕ}

def atMid (c : Model) (x : ℝ) := c.returnModel (Primitive.shift Real.pi x)

theorem atMid_line (c : Model) (hx : x ≠ 0) : (atMid c x).w.im = Real.pi := by
  have hre : (Primitive.shift Real.pi x).re ≠ 0 := by simpa [Primitive.shift] using hx
  rw [atMid,returnModel_w c hre]
  simp [Primitive.shift]

theorem odd_taylor (hs : c.strip) (hx : x ≠ 0)
    (hc : BergamaschiChen (linkTemperature 0 z (Real.cos c.t)))
    (v : Highest.Branch (atMid c x) z m) (w : Highest.Branch (atMid c x) (-z) m) :
    v.coefficient - w.coefficient = iteratedDeriv m (fun t => returns c t z x) 0 := by
  have hp : 0 < Real.pi/(c.s:ℝ) := div_pos Real.pi_pos (by exact_mod_cast c.hs)
  have hu : (x:ℂ) ∈ band (Real.pi/c.s) := ⟨hx,by simpa using hp⟩
  exact tendsto_nhds_unique (v.odd_trace w hs.1 (atMid_line c hx)) (highest_limit hs hu hc m)

theorem from_column_coefficients (hs : c.strip)
    (hc : ∀ t : ℝ, BergamaschiChen (linkTemperature t z (Real.cos c.t)))
    (hw : ∀ t, Integrable (W t))
    (ha : ∀ x : ℝ, x ≠ 0 → AnalyticOnNhd ℝ
        (fun t => Odd.value (c.s/2) (W t) x) Set.univ)
    (hcoef : ∀ (x : ℝ), x ≠ 0 → ∀ (m : ℕ) (v : Highest.Branch (atMid c x) z m)
        (w : Highest.Branch (atMid c x) (-z) m),
      v.coefficient - w.coefficient =
        iteratedDeriv m (fun t => Odd.value (c.s/2) (W t) x) 0)
    (b : ℝ) {u : ℂ} (hu : u ∈ band (Real.pi/c.s)) :
    returns c b z u = Odd.value (c.s/2) (W b) u := by
  apply from_highest_coefficients hs hc hw ha _ b hu
  intro x hx m
  obtain ⟨v⟩ := Highest.branch_exists (atMid c x) z hs.1 (atMid_line c hx) m
  obtain ⟨w⟩ := Highest.branch_exists (atMid c x) (-z) hs.1 (atMid_line c hx) m
  rw [← hcoef x hx m v w]
  exact v.odd_trace w hs.1 (atMid_line c hx)

#print axioms atMid_line
#print axioms odd_taylor
#print axioms from_column_coefficients
end XXZ.StringsIX.Resonance.Opp.Absolute
end

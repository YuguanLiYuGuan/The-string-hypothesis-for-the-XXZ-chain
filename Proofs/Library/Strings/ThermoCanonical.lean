import StringsIX.ThermoExact

/-! Canonical part of Theorem A(iii), all end fields and all twists.
The minimization identity holds also without differentiability. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product
open scoped Topology
set_option maxHeartbeats 1400000
variable {L : ℕ} {C : ℝ} {K H : Physical L}

theorem log_sector_order {m : ℕ} (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H)
    (h : LocalCut K H C) (hp : 0 < sectorZ m K) :
    |Real.log (sectorZ m H) - Real.log (sectorZ m K)| ≤ uniformCost C := by
  obtain ⟨hu,hl⟩ := sector_order m hK hH h
  have he := Real.exp_pos (uniformCost C)
  have hp' := pos_of_mul_pos_right (hp.trans_le hl) he.le
  have ha := Real.log_le_log hp' hu
  have hb := Real.log_le_log hp hl
  rw [Real.log_mul he.ne' hp.ne',Real.log_exp] at ha
  rw [Real.log_mul he.ne' hp'.ne',Real.log_exp] at hb
  exact abs_le.mpr (by constructor <;> linarith)

variable (b Δ gL gR φ : ℝ) (periodic : Bool) {m : ℕ → ℕ} {ν z : ℝ}

def canonical (b Δ gL gR φ : ℝ) (periodic : Bool) (m : ℕ → ℕ) (n : ℕ) :=
  Real.log (sectorZ (m n) (exponent b 0 Δ gL gR φ periodic n)) / n

theorem canonical_minimum (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν)) :
    ∃ z : ℝ, Tendsto (canonical b Δ gL gR φ periodic m) atTop
        (𝓝 (pressure b Δ z - z*(ν-1/2))) ∧
      ∀ u : ℝ, pressure b Δ z - z*(ν-1/2) ≤ pressure b Δ u - u*(ν-1/2) := by
  obtain ⟨z,hz,he⟩ := fixed_exists b Δ hν hν' ht
  refine ⟨z,?_,he⟩
  refine bounded_correction (f:=fun n => Real.log (sectorZ (m n) (freeExponent b 0 Δ n)))
    (g:=fun n => Real.log (sectorZ (m n) (exponent b 0 Δ gL gR φ periodic n)))
    (C:=uniformCost (bound b 0 Δ gL gR)) hz ?_
  filter_upwards [fixed_positive b Δ (interior_of_limit hν hν' ht)] with n hn
  exact log_sector_order (free_self _ _ _ _) (exponent_self _ _ _ _ _ _ _ _)
    (boundary_local b 0 Δ gL gR φ periodic n le_rfl) hn

theorem sector_limit (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν))
    (h : HasDerivAt (pressure b Δ) (ν-1/2) z) :
    Tendsto (canonical b Δ gL gR φ periodic m) atTop (𝓝 (pressure b Δ z - z*(ν-1/2))) := by
  obtain ⟨u,hu,hm⟩ := canonical_minimum b Δ gL gR φ periodic hν hν' ht
  rwa [le_antisymm (StringsIX.Thermo.support (pressure_convex b Δ) h u) (hm z)]

#print axioms log_sector_order
#print axioms canonical_minimum
#print axioms sector_limit
end XXZ.AnnalsGibbs.Gibbs.Bond
end

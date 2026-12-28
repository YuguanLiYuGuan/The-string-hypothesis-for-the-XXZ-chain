import StringsIX.ThermoCosh
import AnnalsGibbs.ClaudeTBAResp

/-! Proposition 4.6. The pressure in this file is the limit of the actual
finite-chain free energies. The two terminal species share a total density. -/

namespace XXZ.ANU.Section4

open MeasureTheory XXZ.AnnalsGibbs XXZ.AnnalsGibbs.TBA.Plane
open scoped Real Topology

variable {α b z ν : ℝ} {N : ℕ∞} {J : ℕ}

/-- The physical value for every angle, including the one-row table. -/
theorem easyPlane_pressure_zero (h0 : 0 < α) (h : α ≤ 1/2) (z : ℝ) :
    Gibbs.Bond.pressure 0 (Real.cos (π * α)) z = Pr α 0 z :=
  (Gibbs.Bond.pressure_at_zero _ z).trans (Pr_zero h0 h z).symm

/-- The terminal expression in (4.27) only needs a local field comparison. -/
theorem easyPlane_terminal_of_pressure (hC : Complete α J)
    (hp : Gibbs.Bond.pressure b (Real.cos (π * α)) =ᶠ[𝓝 z] fun w => Pr α b w) :
    HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α)))
      (((row α J).u + (row α J).v) / 2 * ∫ x, (tot α b z J).fn x *
        (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) z :=
  (prop_4_6_P hC b z).2.congr_of_eventuallyEq hp

/-- Both equations of (4.27) for a finite table at b = 0, with no sign restriction on z. -/
theorem easyPlane_terminal_zero (hC : Complete α J) (z : ℝ) :
    Gibbs.Bond.pressure 0 (Real.cos (π * α)) z =
      conv (sP α) (fun x => hP α z 1 (lP0 α z 1 + (dev α 0 z 1).fn x)) 0 ∧
    HasDerivAt (Gibbs.Bond.pressure 0 (Real.cos (π * α)))
      (((row α J).u + (row α J).v) / 2 * ∫ x, (tot α 0 z J).fn x *
        (thp α z J (lE α 0 z J x) + thm α z J (lE α 0 z J x) - 1)) z := by
  have hp := easyPlane_pressure_zero hC.pos hC.le_half
  exact ⟨by rw [hp z, Pr, zero_mul, sub_zero],
    easyPlane_terminal_of_pressure hC (Filter.Eventually.of_forall hp)⟩

/-- The b derivative requires a temperature neighbourhood, independently of the z derivative. -/
theorem easyPlane_temperature_of_pressure (hL : IsLen α N) (hz : N = ⊤ → z ≤ 0)
    (hp : (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) =ᶠ[𝓝 b]
      fun t => Pr α t z) :
    HasDerivAt (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) (-enE N α b z) b :=
  (variational hL b hz).deriv_b.congr_of_eventuallyEq hp

/-- The physical variational inequality and the equality case in (4.34). -/
theorem easyPlane_variational_of_pressure (hL : IsLen α N) (hz : N = ⊤ → z ≤ 0)
    (hp : Gibbs.Bond.pressure b (Real.cos (π * α)) z = Pr α b z)
    {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (hc : Competitor α N T ρ τ) :
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) ≤
      Gibbs.Bond.pressure b (Real.cos (π * α)) z ∧
    (entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) =
      Gibbs.Bond.pressure b (Real.cos (π * α)) z ↔
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] TE α b z j ∧
        ρ j =ᵐ[volume] rhoE N α b z j ∧ ((j:ℕ∞) = N → τ =ᵐ[volume] tauE N α b z)) := by
  have hv := variational hL b hz
  rw [hp]
  exact ⟨hv.le T ρ τ hc, hv.eq_iff T ρ τ hc⟩

theorem easyPlane_variational_zero (hL : IsLen α N) (hz : N = ⊤ → z ≤ 0)
    {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (hc : Competitor α N T ρ τ) :
    entS N T ρ τ + z * (nuS α N ρ τ - 1/2) ≤ Gibbs.Bond.pressure 0 (Real.cos (π * α)) z ∧
    (entS N T ρ τ + z * (nuS α N ρ τ - 1/2) = Gibbs.Bond.pressure 0 (Real.cos (π * α)) z ↔
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] TE α 0 z j ∧
        ρ j =ᵐ[volume] rhoE N α 0 z j ∧ ((j:ℕ∞) = N → τ =ᵐ[volume] tauE N α 0 z)) := by
  simpa only [zero_mul, sub_zero] using easyPlane_variational_of_pressure hL hz
    (easyPlane_pressure_zero hL.pos hL.le_half z) hc

/-- Select z from the physical derivative and identify the two terminal
mass contributions, retaining all species when the table is infinite. -/
theorem easyPlane_field_of_pressure (hL : IsLen α N)
    (hp : ∀ w, Gibbs.Bond.pressure b (Real.cos (π * α)) w = Pr α b w)
    (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α))) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α))) (ν - 1/2) z →
      nuE N α b z = ν ∧ Gibbs.Bond.pressure b (Real.cos (π * α)) z =
        entE N α b z - b * enE N α b z + z * (ν - 1/2) := by
  rw [show Gibbs.Bond.pressure b (Real.cos (π * α)) = fun w => Pr α b w from funext hp]
  refine ⟨exists_unique_field hL b hν hhalf, ?_⟩
  intro z hz hd
  have hv := variational hL b (z := z) (fun _ => hz)
  have he : nuE N α b z = ν := by linarith [hv.deriv_z.unique hd]
  exact ⟨he, by simpa only [he] using hv.value⟩

theorem easyPlane_field_zero (hL : IsLen α N) (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure 0 (Real.cos (π * α))) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure 0 (Real.cos (π * α))) (ν - 1/2) z →
      nuE N α 0 z = ν ∧ Gibbs.Bond.pressure 0 (Real.cos (π * α)) z =
        entE N α 0 z + z * (ν - 1/2) := by
  simpa only [zero_mul, sub_zero] using
    easyPlane_field_of_pressure hL (easyPlane_pressure_zero hL.pos hL.le_half) hν hhalf

#print axioms easyPlane_pressure_zero
#print axioms easyPlane_terminal_of_pressure
#print axioms easyPlane_terminal_zero
#print axioms easyPlane_temperature_of_pressure
#print axioms easyPlane_variational_of_pressure
#print axioms easyPlane_variational_zero
#print axioms easyPlane_field_of_pressure
#print axioms easyPlane_field_zero

end XXZ.ANU.Section4

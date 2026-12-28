import AFRIrrational
import Bridge.Uncond

/-! Annals 2ceadfc, 08_easyplane.tex:673–681.
Use Bridge.Uncond to identify both derivatives with those of the Gibbs
pressure. No family of solutions parametrized by b and z is assumed. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-- Physical pressure, derivatives in b and z, and the particle-number sum. -/
theorem equilibrium_pressure_and_mass {α b z : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hz : z ≤ 0)
    {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = pressP α b z l ∧
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (numP α (rhoP α z l T) - 1/2) z ∧
    HasDerivAt (fun x => Gibbs.Bond.pressure x (Real.cos (π * α)) z)
      (-enerP α (rhoP α z l T)) b ∧
    HasSum (fun j : {j // Listed α j} => (entry α j).u * ∫ x, rhoP α z l T j x)
      (1/2 + deriv (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y) z) ∧
    Gibbs.Bond.pressure b (Real.cos (π * α)) z =
      entrP α T (rhoP α z l T) - b * enerP α (rhoP α z l T) + z * (numP α (rhoP α z l T) - 1/2) := by
  have hv := Plane.variational (isLen_len h0 h) b (z := z) (fun _ => hz)
  obtain ⟨hc, hν, he, hs, -⟩ := equil_functionals h0 h hS
  have hp := Bridge.pressure_easyPlane h0 h
  have hd : HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (numP α (rhoP α z l T) - 1/2) z := by
    rw [hν]
    exact hv.deriv_z.congr_of_eventuallyEq (Eventually.of_forall (hp b))
  refine ⟨(hp b z).trans (pressP_eq h0 h hS).symm, hd, ?_, ?_, ?_⟩
  · rw [he]
    exact hv.deriv_b.congr_of_eventuallyEq (Eventually.of_forall fun x => hp x z)
  · rw [hd.deriv, add_comm (1/2 : ℝ), sub_add_cancel]
    exact (particle_number_energy h0 h hc).1.hasSum
  · rw [hp b z, hs, he, hν]
    exact hv.value

/-- The full weighted particle numbers converge to the mass at the
limiting irrational angle. -/
theorem irrational_mass_limit {α b z : ℝ} (h0 : 0 < α) (h : α < 1/2)
    (hi : Irrational α) (hz : z ≤ 0) {a : ℕ → ℝ}
    (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
    {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) b z (l n) (T n) (H n))
    {l₀ T₀ H₀ : ℕ → ℝ → ℝ} (hS₀ : Equil α b z l₀ T₀ H₀) :
    Tendsto (fun n => numP (a n) (rhoP (a n) z (l n) (T n))) atTop
      (𝓝 (1/2 + deriv (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y) z)) ∧
    HasSum (fun j : {j // Listed α j} => (entry α j).u * ∫ x, rhoP α z l₀ T₀ j x)
      (1/2 + deriv (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y) z) := by
  have hsum := (equilibrium_pressure_and_mass h0 h.le hz hS₀).2.2.2.1
  refine ⟨?_, hsum⟩
  rw [← hsum.tsum_eq]
  exact ((irrational_pressure_limit h0 h.le hi ha0 ha2 ha tendsto_const_nhds
    tendsto_const_nhds hS hS₀).2.2 (fun _ => hz)).1

#print axioms equilibrium_pressure_and_mass
#print axioms irrational_mass_limit
end XXZ.AnnalsGibbs.TBA.Main
end

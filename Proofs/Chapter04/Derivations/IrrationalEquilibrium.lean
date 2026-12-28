import AFOIrrExist
import AFOIrrSlope

/-! Proposition 4.11. Existence, uniqueness, all row limits and conservation of
mass for the physical pressure. For each irrational angle the trial families
satisfy the energy identity and the equality criterion of the variational principle. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology Real ENNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Main
open Plane Plane.IrrCompact

theorem irrational_solution_by_compactness {α : ℝ} (h0 : 0 < α) (h : α < 1/2)
    (hi : Irrational α) (b z : ℝ) :
    ∃ (l T H : ℕ → ℝ → ℝ) (C : ℝ), Equil α b z l T H ∧ CompetesP α T (rhoP α z l T) ∧
      (∀ j, 1 ≤ j → Reached α (j+1) ∧
        (∀ x, |l j x - l0P α z j| ≤ C) ∧
        eLpNorm (fun x => l j x - l0P α z j) 2 volume ≤ ENNReal.ofReal C) ∧
      (∀ l' T' H', Equil α b z l' T' H' → ∀ j, 1 ≤ j → l' j = l j ∧ T' j = T j ∧ H' j = H j) ∧
      Gibbs.Bond.pressure b (Real.cos (π * α)) z = pressP α b z l := by
  obtain ⟨l,T,H,C,hs,hc,a,hq,ha,-⟩ := irrational_exists_by_compactness h0 h hi b z
  have hL := inf_of_irrational h0 h.le hi
  refine ⟨l,T,H,C,hs,(equil_functionals h0 h.le hs).1,hc,?_,?_⟩
  · intro l' T' H' hs' j hj
    have hr : (j:ℕ∞) ≤ len α := by rw [← hL.eq_len]; exact le_top
    obtain ⟨a1,a2,a3⟩ := hs.eq_lib h0 h.le hj hr
    obtain ⟨b1,b2,b3⟩ := hs'.eq_lib h0 h.le hj hr
    exact ⟨b1.trans a1.symm,b2.trans a2.symm,b3.trans a3.symm⟩
  · rw [pressP_eq h0 h.le hs]
    exact physical_pressure hL (fun n => (hq n).1) (fun n => (hq n).2.1.le)
      (fun n => (hq n).2.2) ha b z

theorem irrational_physical_limit {α b z : ℝ} (h0 : 0 < α) (h : α < 1/2)
    (hi : Irrational α) (hz : z ≤ 0)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (hq : ∀ n, ¬ Irrational (a n)) (ha : Tendsto a atTop (𝓝 α))
    {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) b z (l n) (T n) (H n))
    {l₀ T₀ H₀ : ℕ → ℝ → ℝ} (hS₀ : Equil α b z l₀ T₀ H₀) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = pressP α b z l₀ ∧
    Tendsto (fun n => pressP (a n) b z (l n)) atTop (𝓝 (pressP α b z l₀)) ∧
    Tendsto (fun n => numP (a n) (rhoP (a n) z (l n) (T n))) atTop (𝓝 (numP α (rhoP α z l₀ T₀))) ∧
    Tendsto (fun n => enerP (a n) (rhoP (a n) z (l n) (T n))) atTop (𝓝 (enerP α (rhoP α z l₀ T₀))) ∧
    HasSum (fun j : {j // Listed α j} => (entry α j).u * ∫ x, rhoP α z l₀ T₀ j x)
      (1/2 + deriv (Gibbs.Bond.pressure b (Real.cos (π * α))) z) ∧
    HasDerivAt (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) (-enerP α (rhoP α z l₀ T₀)) b := by
  have hL := inf_of_irrational h0 h.le hi
  have hn (n : ℕ) := equil_functionals (ha0 n) (ha2 n) (hS n)
  obtain ⟨hc,hν,he,-⟩ := equil_functionals h0 h.le hS₀
  rw [← hL.eq_len] at hν he
  obtain ⟨dz,db⟩ := physical_derivatives hL ha0 ha2 hq ha b hz
  rw [pressP_eq h0 h.le hS₀,hν,he]
  refine ⟨physical_pressure hL ha0 ha2 hq ha b z, ?_, ?_, ?_, ?_, db⟩
  · simp only [pressP_eq (ha0 _) (ha2 _) (hS _)]
    exact pressure_limit hL ha0 ha2 ha b z
  · simp only [(hn _).2.1]
    exact mass_limit hL ha0 ha2 ha b hz
  · simp only [(hn _).2.2.1]
    exact energy_limit hL ha0 ha2 ha b z
  · rw [dz.deriv, add_comm (1/2 : ℝ), sub_add_cancel, ← hν]
    exact (particle_number_energy h0 h.le hc).1.hasSum

#print axioms irrational_solution_by_compactness
#print axioms irrational_physical_limit
end XXZ.AnnalsGibbs.TBA.Main
end

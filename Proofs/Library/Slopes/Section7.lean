import ANU.Section4Field
import ANU.Section4Plane
import AnnalsGibbs.ClaudeTBAThm71

/-! Theorem 7.1 for the Section 4 equilibrium densities. The kernel and
solution parameters are instantiated. Uniqueness of the convergent scalar
sum identifies exactly the pressure input still needed in (7.7). -/

namespace XXZ.ANU.Section7

open MeasureTheory XXZ.AnnalsGibbs XXZ.AnnalsGibbs.TBA
open scoped Real

section Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) {b Δ z ν : ℝ}

/-- For any b, the canonical solution satisfies both equations, convergence,
the class equivalences and uniqueness. The last scalar sum fixes P uniquely. -/
theorem axis_scattering (hz : z ≤ 0) (b : ℝ) :
    ScatteringAxis μ M.S.s M.a (Axis.Bk M) M.g b z (M.l z b) (M.T z b) ∧
    ∀ P : ℝ, Axis.Coupled μ M.a (Axis.Bk M) M.g b z P (M.T z b)
      (Axis.rho (M.l z b) (M.T z b)) ↔ P = M.P z b := by
  have hs := M.scattering hz (M.nonlinear z b) (M.linear z b)
  have hp : pressureTBA μ M.S.s M.a M.g b (M.l z b) = M.P z b := by
    unfold pressureTBA conv
    rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution]
    rfl
  have he := hs.equilibrium
  rw [hp] at he
  refine ⟨hs, fun P => ⟨fun h => ?_, fun h => h.symm ▸ he⟩⟩
  exact add_right_cancel (h.pressure.unique he.pressure)

/-- At the field selected by the physical derivative, the same particle rows
enter (4.7) and all three coupled equations. -/
theorem axis_at_density (hM : M.Tails)
    (hp : ∀ w, Gibbs.Bond.pressure b Δ w = M.P w b)
    (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure b Δ) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure b Δ) (ν - 1/2) z →
      HasSum (fun n : ℕ => ((n:ℝ) + 1) * ∫ x, Axis.rho (M.l z b) (M.T z b) (n+1) x ∂μ) ν ∧
      Axis.Coupled μ M.a (Axis.Bk M) M.g b z (Gibbs.Bond.pressure b Δ z)
        (M.T z b) (Axis.rho (M.l z b) (M.T z b)) := by
  have hf := Section4.field_of_pressure hM hp hν hhalf
  exact ⟨hf.1, fun w hw hd =>
    ⟨(hf.2 w hw hd).1, ((axis_scattering M hw b).2 _).2 (hp w)⟩⟩

/-- Theorem 7.1 on the line at b = 0, including (7.7) for the physical pressure. -/
theorem isotropic_zero (hz : z ≤ 0) :
    ScatteringAxis volume lineModel.S.s lineModel.a (Axis.Bk lineModel) 1 0 z
      (lineModel.l z 0) (lineModel.T z 0) ∧
    Axis.Coupled volume lineModel.a (Axis.Bk lineModel) 1 0 z (Gibbs.Bond.pressure 0 1 z)
      (lineModel.T z 0) (Axis.rho (lineModel.l z 0) (lineModel.T z 0)) :=
  ⟨(axis_scattering lineModel hz 0).1,
    ((axis_scattering lineModel hz 0).2 _).2 (Section4.isotropic_pressure_zero z)⟩

/-- Theorem 7.1 on the circle at b = 0. -/
theorem easyAxis_zero (hΔ : 1 < Δ) (hz : z ≤ 0) :
    let M := circleModel Δ hΔ
    ScatteringAxis volume M.S.s M.a (Axis.Bk M) M.g 0 z (M.l z 0) (M.T z 0) ∧
    Axis.Coupled volume M.a (Axis.Bk M) M.g 0 z (Gibbs.Bond.pressure 0 Δ z)
      (M.T z 0) (Axis.rho (M.l z 0) (M.T z 0)) :=
  ⟨(axis_scattering (circleModel Δ hΔ) hz 0).1,
    ((axis_scattering (circleModel Δ hΔ) hz 0).2 _).2 (Section4.easyAxis_pressure_zero hΔ z)⟩

end Axis

section Plane

open XXZ.AnnalsGibbs.TBA.Plane

variable {α b z ν : ℝ} {N : ℕ∞}

/-- Fixed table, including both species on the terminal row. All sums retain
the signs and convergence statements of the scattering theorem. -/
theorem plane_scattering (hL : IsLen α N) (hz : z ≤ 0) (b : ℝ) :
    ScatteringPlane α N (Species.a α) (Species.B α) b z ∧
    ∀ P : ℝ, HasSum (fun j : Sp N => j.1.sg α * ∫ x, j.1.a α x *
      Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j x))) (P + z / 2) ↔
      P = Pr α b z := by
  have hs := Plane.scattering hL b hz
  refine ⟨hs, fun P => ⟨fun h => add_right_cancel (h.unique hs.pressure), ?_⟩⟩
  rintro rfl
  exact hs.pressure

theorem plane_at_density (hL : IsLen α N)
    (hp : ∀ w, Gibbs.Bond.pressure b (Real.cos (π * α)) w = Pr α b w)
    (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α))) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α))) (ν - 1/2) z →
      nuE N α b z = ν ∧ ScatteringPlane α N (Species.a α) (Species.B α) b z ∧
      HasSum (fun j : Sp N => j.1.sg α * ∫ x, j.1.a α x *
        Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j x)))
        (Gibbs.Bond.pressure b (Real.cos (π * α)) z + z / 2) := by
  have hf := Section4.easyPlane_field_of_pressure hL hp hν hhalf
  refine ⟨hf.1, fun w hw hd => ?_⟩
  have hs := plane_scattering hL hw b
  exact ⟨(hf.2 w hw hd).1, hs.1, (hs.2 _).2 (hp w)⟩

/-- Theorem 7.1 at b = 0 for all rational and irrational angles in the range. -/
theorem easyPlane_zero (h0 : 0 < α) (h : α ≤ 1/2) (hz : z ≤ 0) :
    ScatteringPlane α (len α) (Species.a α) (Species.B α) 0 z ∧
    HasSum (fun j : Sp (len α) => j.1.sg α * ∫ x, j.1.a α x *
      Real.log (1 + Real.exp (-ellD (TS α 0 z) (rS (len α) α 0 z) j x)))
      (Gibbs.Bond.pressure 0 (Real.cos (π * α)) z + z / 2) := by
  have hs := plane_scattering (isLen_len h0 h) hz 0
  exact ⟨hs.1, (hs.2 _).2 (Section4.easyPlane_pressure_zero h0 h z)⟩

end Plane

#print axioms axis_scattering
#print axioms axis_at_density
#print axioms isotropic_zero
#print axioms easyAxis_zero
#print axioms plane_scattering
#print axioms plane_at_density
#print axioms easyPlane_zero

end XXZ.ANU.Section7

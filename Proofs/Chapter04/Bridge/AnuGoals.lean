import Bridge.Uncond
import Bridge.Press
import Bridge.Column
import Bridge.ColumnP
import AnnalsGibbs.ClaudeTBAThm71

/-!
Goals of the ANU account in their notation, from the declarations of the bridge and of the library: the pressure as a function and
the finite-chain inputs of the ordinary column.  The goals are displayed in their files `notes/REQUESTS.md`, section "Requests for
independent verification of the reported revision", group P, and `notes/PREMISES.md`, sections "Remaining implications" and
"Proposition 4.6", in the state of 2026-12-26.  Groups R and E are in `AnuGoals2.lean`.

* `p_isotropic`, `p_easyAxis`, `p_easyPlane`: the three displayed targets, p = P for all real b and z.  `press_eq` is the equality
  with `Chain.press`, and `p_analytic` the analyticity on the real temperature line.
* `isotropic_energy`, `easyAxis_energy`, `easyPlane_energy`, `easyPlane_terminal`: p_b = -e and (4.27) for the physical pressure
  at all real b and z.
* `isotropic_coupled`, `easyAxis_coupled`, `easyPlane_coupled`: (7.7) with the physical pressure on the left, z ≤ 0.
* `goal_isotropic`, `goal_easyAxis`, `goal_easyPlane`: the finite-chain inputs displayed in `PREMISES.md`.

There is no premise about the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Anu
open Distinct.ColumnTrace

/-! ### Group P -/

/-- REQUESTS.md, P, first target. -/
theorem p_isotropic : ∀ b z : ℝ, Gibbs.Bond.pressure b 1 z = lineModel.P z b := fun b z => by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (lineModel.l z b) := fun b => by
    rw [← hs]; exact lineModel.nonlinear z b
  rw [← Bridge.press_eq, Bridge.pressure_isotropic hl b, ← hs]
  exact lineModel.pressure_eq (lineModel.nonlinear z b)

/-- REQUESTS.md, P, second target. -/
theorem p_easyAxis : ∀ Δ : ℝ, ∀ hΔ : 1 < Δ, ∀ b z : ℝ, Gibbs.Bond.pressure b Δ z = (circleModel Δ hΔ).P z b := fun Δ hΔ b z => by
  rw [← Bridge.press_eq, Bridge.pressure_easyAxis hΔ (l := fun b => (circleModel Δ hΔ).l z b)
    (fun b => (circleModel Δ hΔ).nonlinear z b) b]
  exact (circleModel Δ hΔ).pressure_eq ((circleModel Δ hΔ).nonlinear z b)

/-- REQUESTS.md, P, third target. -/
theorem p_easyPlane : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ∀ b z : ℝ, Gibbs.Bond.pressure b (Real.cos (π * α)) z = Plane.Pr α b z :=
  fun _ h0 h b z => Bridge.pressure_easyPlane h0 h b z

/-- REQUESTS.md, P: the pressure of the library and the one of `StringsIX.ThermoPress`.  For the partition functions at finite
length see `Bridge.Zp_partition`. -/
theorem press_eq : ∀ Δ b z : ℝ, Chain.press Δ b z = Gibbs.Bond.pressure b Δ z := Bridge.press_eq

/-- PREMISES.md, "For either global conclusion": analyticity on the whole temperature line, for every real Δ and z. -/
theorem p_analytic (Δ z : ℝ) : AnalyticOnNhd ℝ (fun b => Gibbs.Bond.pressure b Δ z) univ := by
  simpa only [Bridge.press_eq] using Bridge.pressure_analytic Δ z

/-- p_b = -e at Δ = 1 for all real b and z; the statement of `Section4Interval.isotropic_energy` without a condition on b. -/
theorem isotropic_energy (b z : ℝ) : HasDerivAt (fun t => Gibbs.Bond.pressure t 1 z) (-lineModel.en z b) b := by
  rw [show (fun t => Gibbs.Bond.pressure t 1 z) = lineModel.P z from funext fun t => p_isotropic t z]
  exact lineModel.hasDerivAt_P lineTails z b

/-- p_b = -e for Δ > 1. -/
theorem easyAxis_energy {Δ : ℝ} (hΔ : 1 < Δ) (b z : ℝ) :
    HasDerivAt (fun t => Gibbs.Bond.pressure t Δ z) (-(circleModel Δ hΔ).en z b) b := by
  rw [show (fun t => Gibbs.Bond.pressure t Δ z) = (circleModel Δ hΔ).P z from funext fun t => p_easyAxis Δ hΔ t z]
  exact (circleModel Δ hΔ).hasDerivAt_P (circleTails hΔ) z b

/-- p_b = -e for Δ = cos πα, 0 < α ≤ 1/2, with the table of length N; z ≤ 0 if the table is infinite. -/
theorem easyPlane_energy {α : ℝ} {N : ℕ∞} (hl : Plane.IsLen α N) (b : ℝ) {z : ℝ} (hz : N = ⊤ → z ≤ 0) :
    HasDerivAt (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) (-Plane.enE N α b z) b := by
  rw [show (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) = fun t => Plane.Pr α t z from
    funext fun t => p_easyPlane α hl.pos hl.le_half t z]
  exact (Plane.variational hl b hz).deriv_b

/-- (4.27) for the physical pressure on a complete table, for all real b and z. -/
theorem easyPlane_terminal {α : ℝ} {J : ℕ} (hC : Plane.Complete α J) (b z : ℝ) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = Plane.Pr α b z ∧
    HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α)))
      (((Plane.row α J).u + (Plane.row α J).v) / 2 * ∫ x, (Plane.tot α b z J).fn x *
        (Plane.thp α z J (Plane.lE α b z J x) + Plane.thm α z J (Plane.lE α b z J x) - 1)) z := by
  refine ⟨p_easyPlane α hC.pos hC.le_half b z, ?_⟩
  rw [show Gibbs.Bond.pressure b (Real.cos (π * α)) = fun z => Plane.Pr α b z from
    funext fun z => p_easyPlane α hC.pos hC.le_half b z]
  exact (Plane.prop_4_6_P hC b z).2

/-- INDEPENDENT_REVIEW.md, (7.7), "Missing upstream: P": (7.5)-(7.7) with the physical pressure at Δ = 1, for all b and z ≤ 0. -/
theorem isotropic_coupled {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    Axis.Coupled volume lineModel.a (Axis.Bk lineModel) 1 b z (Gibbs.Bond.pressure b 1 z) (lineModel.T z b)
      (Axis.rho (lineModel.l z b) (lineModel.T z b)) := by
  rw [p_isotropic, ← lineModel.pressure_eq (lineModel.nonlinear z b)]
  exact (lineModel.scattering hz (lineModel.nonlinear z b) (lineModel.linear z b)).equilibrium

/-- The same for Δ > 1. -/
theorem easyAxis_coupled {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    let M := circleModel Δ hΔ
    Axis.Coupled volume M.a (Axis.Bk M) M.g b z (Gibbs.Bond.pressure b Δ z) (M.T z b) (Axis.rho (M.l z b) (M.T z b)) := by
  intro M
  rw [p_easyAxis Δ hΔ, ← (circleModel Δ hΔ).pressure_eq ((circleModel Δ hΔ).nonlinear z b)]
  exact ((circleModel Δ hΔ).scattering hz ((circleModel Δ hΔ).nonlinear z b) ((circleModel Δ hΔ).linear z b)).equilibrium

/-- (7.7) with the physical pressure for 0 < α ≤ 1/2, for all b and z ≤ 0; both terminal types are indices of the sum. -/
theorem easyPlane_coupled {α : ℝ} {N : ℕ∞} (hL : Plane.IsLen α N) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    HasSum (fun j : Plane.Sp N => j.1.sg α * ∫ x, j.1.a α x *
      Real.log (1 + Real.exp (-Plane.ellD (Plane.TS α b z) (Plane.rS N α b z) j x)))
      (Gibbs.Bond.pressure b (Real.cos (π * α)) z + z / 2) := by
  rw [p_easyPlane α hL.pos hL.le_half]
  exact (Plane.scattering hL b hz).pressure

/-! ### PREMISES.md, "Remaining implications" and "Proposition 4.6" -/

section Column
open Charge.Grid.Cumulant (eigenvalue leading weights weights_iso weights_massive weights_easy)
open Plane Plane.Src

private theorem eigenvalue_eq {Δ : ℝ} (hΔ : 0 ≤ Δ) {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (h : weights Δ = W)
    (z : ℝ) (n : ℕ) : eigenvalue hΔ z n = leading hW hw z n := by
  subst h; rfl

/-- PREMISES.md, "Remaining implications", Δ = 1. -/
theorem goal_isotropic (z : ℝ) {n : ℕ} (hn : 1 ≤ n) : ∃ (ρ : ℝ) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ),
    Column.ChainData Raw.phiR 1 z (fun _ : Fin n => 1) (fun _ => 0) (fun D y => D + |y.re|) ρ T Tr ∧
    eigenvalue (by norm_num : (0:ℝ) ≤ 1) z n =ᶠ[𝓝 0]
      (fun β => Column.LamV Raw.phiR Complex.I (fun _ => 1) (fun _ => 0) Tr (fun i => 2 * Complex.I * β i)) := by
  obtain ⟨ρ, h⟩ := Bridge.chainData_isotropic z hn
  refine ⟨ρ, _, _, h, Eventually.of_forall fun β => ?_⟩
  rw [eigenvalue_eq _ Physical.linear Complex.I_ne_zero weights_iso]
  exact (Bridge.LamV_leading Physical.linear Complex.I_ne_zero z n β).symm

/-- PREMISES.md, "Remaining implications", Δ > 1. -/
theorem goal_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hΔ0 : 0 ≤ Δ) {t : ℝ} (ht : t = Real.arcosh Δ) (z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (ρ : ℝ) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ),
    Column.ChainData Raw.phiT t z (fun _ : Fin n => 1) (fun _ => 0) (fun D _ => Real.exp (D * t / 2)) ρ T Tr ∧
    (∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) ∧
    eigenvalue hΔ0 z n =ᶠ[𝓝 0] (fun β => Column.LamV Raw.phiT (t * Complex.I) (fun _ => 1) (fun _ => 0) Tr
      (fun i => 2 * Complex.I * Real.sinh t * β i)) := by
  subst ht
  have h0 := Real.arcosh_pos hΔ
  obtain ⟨ρ, h, hp⟩ := Bridge.chainData_easyAxis h0 z hn
  refine ⟨ρ, _, _, h, fun lam _ D _ y => hp lam D y, Eventually.of_forall fun β => ?_⟩
  rw [eigenvalue_eq _ (Physical.sin _) (Bridge.trig_ne h0) (weights_massive hΔ), ← Bridge.LamV_leading, Bridge.sη_circle]
  change Column.LamV _ (Complex.I * _) _ _ _ _ = _
  rw [mul_comm Complex.I]
  congr 1
  funext i; ring

/-- PREMISES.md, "Proposition 4.6": a complete table at a rational angle 0 < α ≤ 1/2. -/
theorem goal_easyPlane {α : ℝ} {J p : ℕ} (hC : Complete α J) (hp : dimD α J * α = p) (hΔ0 : 0 ≤ Real.cos (π * α)) (z : ℝ)
    (n : ℕ) : ∃ (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ),
    FusionP α J p z (fun _ : Fin n => 1) (fun _ => 0) U T Tr ∧
    eigenvalue hΔ0 z n =ᶠ[𝓝 0] (fun β => LamP α (fun _ => 1) (fun _ => 0) Tr
      (fun i => 2 * Complex.I * Real.sin (π * α) * β i)) := by
  obtain ⟨a, h1, h2, h3⟩ := Bridge.angle_of hC hp
  obtain ⟨U, h⟩ := Bridge.fusionP a h2.symm h3 z n
  rw [h1] at h
  refine ⟨U, _, _, h, Eventually.of_forall fun β => ?_⟩
  have h4 := hC.pos
  have h5 := hC.le_half
  have h6 := Real.pi_pos
  have h7 : 0 < π * α := by positivity
  have h8 : π * α ≤ π := by nlinarith
  have hw : weights (Real.cos (π * α)) = Q.hyperbolic a.t := by
    rw [weights_easy (lt_of_le_of_ne (Real.cos_le_one _) fun e => ?_), Real.arccos_cos h7.le h8, h3]
    exact h7.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 e)
  rw [eigenvalue_eq _ (Physical.sinh a.t) a.nonzero hw]
  exact (Bridge.LamP_leading (Physical.sinh a.t) a.nonzero z n h3 β).symm
end Column

#print axioms p_isotropic
#print axioms p_easyAxis
#print axioms p_easyPlane
#print axioms press_eq
#print axioms p_analytic
#print axioms isotropic_energy
#print axioms easyAxis_energy
#print axioms easyPlane_energy
#print axioms easyPlane_terminal
#print axioms isotropic_coupled
#print axioms easyAxis_coupled
#print axioms easyPlane_coupled
#print axioms goal_isotropic
#print axioms goal_easyAxis
#print axioms goal_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge.Anu
end

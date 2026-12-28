import Bridge.StepsAxisCol
import Bridge.Uncond

/-!
The Taylor coefficients of the column with n temperature pairs for Δ ≥ 1 (07_thermal.tex:88-109, 05_column.tex:49-58).

The displacements are λ_i = 2igβ_i with g = 1 (Δ = 1) and g = sinh t, t = arcosh Δ (Δ > 1).  `coeff_isotropic`,
`coeff_easyAxis`: the coefficient of β_1⋯β_n in δl_j(x) is the one of the solution l_j(x; b) of (4.2), (4.4) at
b = β_1 + ⋯ + β_n, and the coefficient in log Λ is the one of P(b) + bΔ, with P from (4.8), and also the one of p(b,z) + bΔ, the
first line of (3.19).  `derivs_isotropic`, `derivs_easyAxis`: p and P have the same derivatives of every order at b = 0.  The
equality p = P for all real b is `Bridge.pressure_isotropic`, `Bridge.pressure_easyAxis`.

`family_line`, `family_circ` give the relations (4.12) of every column of `StepsAxisCol.lean` as relations between holomorphic
functions of the displacements.  There is no premise on the columns.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Column (Family dl LamV)
open Raw (phiR phiT)
open Taylor

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {z : ℝ}

/-- If L(β) and the solution l(b) - l⁰ of (4.2) at b = β_1 + ⋯ + β_n have the same derivatives at β = 0 of order at most one in
each variable, then the mixed derivative of L_j(x) is the n-th derivative of l_j(x; b) - l_j⁰ at b = 0. -/
theorem coeff_row {n : ℕ} {L : (Fin n → ℂ) → (ℕ × X) →ᵇ ℂ}
    (hL : Null n fun β => L β - (M.table z).cbsol (4 * π * M.g * ∑ i, β i)) {l : ℝ → ℕ → X → ℝ}
    (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b)) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    mixed n (fun β => L β (j, x)) = (iteratedDeriv n (fun b => l b j x - lref z j) 0 : ℝ) := by
  let A : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ (j, x)
  have h1 : ∀ᶠ b : ℂ in 𝓝 0, DifferentiableAt ℂ (fun b : ℂ => A ((M.table z).cbsol (4 * π * M.g * b))) b := by
    have h2 : Differentiable ℂ fun b : ℂ => 4 * π * M.g * b := differentiable_id.const_mul _
    filter_upwards [(h2.continuous.tendsto' 0 0 (mul_zero _)).eventually
      ((M.table z).isOpen_domain.mem_nhds (M.table z).zero_mem_domain)] with b hb
    exact A.differentiableAt.comp b (((M.table z).cbsol_holomorphic.differentiableAt
      ((M.table z).isOpen_domain.mem_nhds hb)).comp b h2.differentiableAt)
  have h3 : Reg n fun β : Fin n → ℂ => A ((M.table z).cbsol (4 * π * M.g * ∑ i, β i)) := by
    refine Reg.of_differentiable ?_
    have h4 : Differentiable ℂ fun β : Fin n → ℂ => ∑ i, β i := Differentiable.fun_sum fun i _ => differentiable_apply i
    filter_upwards [(h4.continuous.tendsto' 0 0 (by simp)).eventually h1] with β hβ
    exact DifferentiableAt.comp (g := fun b : ℂ => A ((M.table z).cbsol (4 * π * M.g * b)))
      (f := fun β : Fin n → ℂ => ∑ i, β i) β hβ h4.differentiableAt
  have h5 : ∀ b, l b j x - lref z j = (M.table z).sol (M.β b) (j, x) := fun b => by
    rw [M.nonlinear_unique (hl b) hj x, Model.l, add_sub_cancel_left]
  refine (Taylor.mixed_eq (F := fun β => A (L β)) ((hL.clm A).congr (Eventually.of_forall fun β => map_sub A _ _)) h3).trans ?_
  rw [mixed_sum fun b : ℂ => A ((M.table z).cbsol (4 * π * M.g * b))]
  refine iteratedDeriv_of_restrict h1 (fun b => ?_) ?_
  · rw [h5, Table.ofReal_sol, Model.β]
    change (M.table z).csol _ _ = _
    congr 1; push_cast; ring
  · simp only [h5]
    have h6 : AnalyticAt ℝ (fun b => (M.table z).sol (M.β b)) 0 := M.analytic_u z 0 (mem_univ _)
    exact (((BoundedContinuousFunction.evalCLM ℝ (j, x) : ((ℕ × X) →ᵇ ℝ) →L[ℝ] ℝ).analyticAt _).comp h6).contDiffAt
end General

/-! ### The families of the columns -/

section Columns
variable {z : ℝ} {n : ℕ} {k : Fin n → ℕ} {c : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

/-- The relations (4.12) of a column at Δ = 1 as relations between holomorphic functions of the displacements. -/
theorem family_line (h : ColLine z k c T Tr) : ∃ r l h e ρ, Family lineModel z k c (fun lam => Complex.log
    (LamV phiR Complex.I k c Tr lam)) r l h e ρ ∧
      ∀ lam ∈ ball 0 r, ∀ j, 1 ≤ j → ∀ x : ℝ, l lam (j, x) = dl phiR Complex.I k c z Tr j lam x := by
  obtain ⟨ρ, H⟩ := chain_isotropic h
  obtain ⟨U, -, F, hA⟩ := Column.fusionData_isotropic one_pos H
  exact Column.family_isotropic h.dims F hA

/-- The same for Δ > 1, on the circle ℝ/2πℤ. -/
theorem family_circ {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) : ∃ r l h e ρ,
    Family (circleModel Δ hΔ) z k (fun ν => (c ν : Circ)) (fun lam => Complex.log
      (LamV phiT (Real.arcosh Δ * Complex.I) k c Tr lam)) r l h e ρ ∧
      ∀ lam ∈ ball 0 r, ∀ j, 1 ≤ j → ∀ x : ℝ, l lam (j, (x : Circ)) =
        dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x := by
  obtain ⟨⟨ρ, H⟩, hp⟩ := chain_easyAxis h
  obtain ⟨U, -, F, hA⟩ := Column.fusionData_easyAxis (Real.arcosh_pos hΔ) H fun lam _ D _ y => hp lam D y
  exact Column.family_easyAxis hΔ h.dims F (fun lam _ D _ y => hp lam D y) hA
end Columns

/-! ### Temperature pairs -/

theorem near_zero {n : ℕ} (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), (fun i => a * β i) ∈ ball (0 : Fin n → ℂ) r := by
  have h1 : Continuous fun β : Fin n → ℂ => fun i => a * β i := by fun_prop
  exact (h1.tendsto' 0 0 (by funext i; simp)).eventually (ball_mem_nhds _ hr)

theorem deriv_sub {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (c : ℝ) : iteratedDeriv n (fun b => f b - c) 0 = iteratedDeriv n f 0 := by
  have h1 : (fun b => f b - c) = fun b => -c + f b := by funext b; ring
  rw [h1, iteratedDeriv_const_add (by omega)]

/-- **The Taylor coefficients for n temperature pairs, Δ = 1** (07_thermal.tex:88-107, 05_column.tex:49-58), λ_i = 2iβ_i, n ≥ 1.
Let l(b) be the solution of (4.2), (4.4) and P(b) its pressure (4.8).  At β = 0 the derivative ∂_{β_1}⋯∂_{β_n} of δl_j(x) is the
n-th derivative of l_j(x; b) at b = 0, and that of log Λ is the n-th derivative of P(b) + bΔ and also the one of p(b,z) + bΔ. -/
theorem coeff_isotropic {z : ℝ} {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j, 1 ≤ j → ∀ x : ℝ, mixed n (fun β : Fin n → ℂ => dl phiR Complex.I (fun _ => 1) (fun _ => 0) z
        (redT n (colT Physical.linear Complex.I_ne_zero z n)) j (fun i => 2 * Complex.I * β i) x) =
      (iteratedDeriv n (fun b => l b j x) 0 : ℝ)) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiR Complex.I (fun _ => 1) (fun _ => 0)
        (redT n (colT Physical.linear Complex.I_ne_zero z n)) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) + b) 0 : ℝ) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiR Complex.I (fun _ => 1) (fun _ => 0)
        (redT n (colT Physical.linear Complex.I_ne_zero z n)) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => Chain.press 1 b z + b) 0 : ℝ) := by
  have h0 := ColLine.thermal (z := z) hn
  refine ⟨fun j hj x => ?_, ?_⟩
  · obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_line h0
    have h1 := coeff_row F.null_l_h.1 (l := l) (by rw [line_kernels.1]; exact hl) hj x
    rw [deriv_sub hn] at h1
    rw [← h1]
    refine mixed_congr ((near_zero (2 * Complex.I) F.pos).mono fun β hβ => ?_)
    have e1 : (fun i => 2 * Complex.I * (lineModel.g : ℂ) * β i) = fun i => 2 * Complex.I * β i := by
      funext i; rw [line_kernels.2.2]; simp
    beta_reduce
    rw [e1]
    exact (hF _ hβ j hj x).symm
  · obtain ⟨ρ, H⟩ := chain_isotropic h0
    obtain ⟨U, -, F, hA⟩ := Column.fusionData_isotropic one_pos H
    have h2 := Column.taylor_isotropic F hA hl
    refine ⟨h2, h2.trans ?_⟩
    simp only [pressure_isotropic hl]

/-- **The Taylor coefficients for n temperature pairs, Δ > 1**, with t = arcosh Δ, g = sinh t and λ_i = 2igβ_i. -/
theorem coeff_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j, 1 ≤ j → ∀ x : ℝ, mixed n (fun β : Fin n → ℂ => dl phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) z
        (redT n (colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n)) j
        (fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i) x) =
      (iteratedDeriv n (fun b => l b j (x : Circ)) 0 : ℝ)) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (redT n (colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n))
        fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) =
      (iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (Real.sinh (Real.arcosh Δ)) b (l b) + b * Δ) 0 : ℝ) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (redT n (colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n))
        fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) =
      (iteratedDeriv n (fun b => Chain.press Δ b z + b * Δ) 0 : ℝ) := by
  have h0 := ColCirc.thermal (hΔ := hΔ) (z := z) hn
  refine ⟨fun j hj x => ?_, ?_⟩
  · obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_circ h0
    have h1 := coeff_row (Family.null_l_h (M := circleModel Δ hΔ) F).1 (l := l) hl hj (x : Circ)
    rw [deriv_sub hn] at h1
    rw [← h1]
    exact mixed_congr ((near_zero (2 * Complex.I * Real.sinh (Real.arcosh Δ)) F.pos).mono fun β hβ => (hF _ hβ j hj x).symm)
  · obtain ⟨⟨ρ, H⟩, hp⟩ := chain_easyAxis h0
    obtain ⟨U, -, F, hA⟩ := Column.fusionData_easyAxis (Real.arcosh_pos hΔ) H fun lam _ D _ y => hp lam D y
    have h2 := Column.taylor_easyAxis hΔ F (fun lam _ D _ y => hp lam D y) hA hl
    refine ⟨h2, h2.trans ?_⟩
    simp only [pressure_easyAxis hΔ hl]

/-- **All derivatives of p and P at b = 0 agree, Δ = 1** (07_thermal.tex:107-109). -/
theorem derivs_isotropic {z : ℝ} {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (n : ℕ) :
    iteratedDeriv n (fun b => Chain.press 1 b z) 0 = iteratedDeriv n (fun b => pressureTBA volume
      (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b)) 0 := by
  simp only [pressure_isotropic hl]

/-- **All derivatives of p and P at b = 0 agree, Δ > 1.** -/
theorem derivs_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (n : ℕ) :
    iteratedDeriv n (fun b => Chain.press Δ b z) 0 = iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b)) 0 := by
  simp only [pressure_easyAxis hΔ hl]

#print axioms coeff_isotropic
#print axioms coeff_easyAxis
#print axioms derivs_isotropic
#print axioms derivs_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

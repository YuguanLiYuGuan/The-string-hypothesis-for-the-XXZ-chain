import AnnalsGibbs.ClaudeTBATayB
import AnnalsGibbs.ClaudeTBATayR
import AnnalsGibbs.ClaudeTBAGapA2
import AnnalsGibbs.ClaudeTBAHot

/-!
The Taylor coefficients of the pressure at b = 0 for Δ = 1 and Δ > 1 (07_thermal.tex:88-109).

For n temperature pairs with displacements λ_i = 2igβ_i let Λ(β) be the leading eigenvalue of (3.20), given by the fused
transfer eigenvalues with the properties `Column.FusionData`, holomorphic in λ at every point.  Then the mixed derivative of log Λ
at β = 0 is the n-th derivative of P(b) + bΔ at b = 0, where P is the function (4.8) of the solution of the integral equations
(4.2), (4.4).  With (3.19) this gives the equality of all derivatives of p and P at b = 0, and by real analyticity p = P for every
real b.

The function log Λ - (P + bΔ)(β_1 + ⋯ + β_n) is the sum of (s * (δh - δh_TBA)_1)(0), which is in the ideal by
`Table.null_sub_pairs`, and of functions of one β_i, which have zero derivative because (s * R_1)(0) = b(e_* - Δ).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA
open Taylor

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Model
variable (M : Model X μ)

/-- The function (4.8) for complex b: log(2 cosh(z/2)) + (s * (h_1 - h_1⁰))(0) - b e_*. -/
def Pc (z : ℝ) (b : ℂ) : ℂ :=
  (Real.log (2 * Real.cosh (z/2)) : ℝ) + M.S.evalC 1 0 ((M.table z).cincr (4 * π * M.g * b)) - b * M.eStar

theorem half_soft_lref (z : ℝ) : soft (lref z 1) / 2 = Real.log (2 * Real.cosh (z/2)) := by
  rw [soft_lref z le_rfl, chi_two]; ring

theorem Pc_ofReal (z b : ℝ) : M.Pc z b = M.P z b := by
  have hβ : (4 * π * M.g * (b:ℂ) : ℂ) = ((M.β b : ℝ) : ℂ) := by unfold β; push_cast; ring
  have h1 : ∀ y : X, (M.table z).cincr ((M.β b : ℝ) : ℂ) (1, y) = ((M.h z b 1 y - soft (lref z 1) : ℝ) : ℂ) := fun y => by
    change tsoft (((M.table z).l0 (1, y) : ℝ) + (M.table z).csol ((M.β b : ℝ) : ℂ) (1, y)) - soft ((M.table z).l0 (1, y)) = _
    rw [← Table.ofReal_sol, ← Complex.ofReal_add, tsoft_ofReal, ← Complex.ofReal_sub]
    have h2 : (M.table z).l0 (1, y) = lref z 1 := lΩ_succ z 0 y
    rw [h2]; rfl
  have h3 : M.S.evalC 1 0 ((M.table z).cincr ((M.β b : ℝ) : ℂ)) = ((M.S.cv (M.h z b 1) 0 - soft (lref z 1) / 2 : ℝ) : ℂ) := by
    rw [M.S.evalC_apply]
    simp only [h1]
    rw [← M.S.cv_const, ← M.S.cv_sub (M.h_bm z b 1) (BM.const _)]
    exact integral_complex_ofReal
  unfold Pc P
  rw [hβ, h3, half_soft_lref]
  push_cast
  ring

theorem Pc_diff (z : ℝ) : ∀ᶠ b in 𝓝 0, DifferentiableAt ℂ (M.Pc z) b := by
  have hc : Differentiable ℂ fun b : ℂ => 4 * π * M.g * b := differentiable_id.const_mul _
  have h1 : ∀ᶠ b : ℂ in 𝓝 0, 4 * π * M.g * b ∈ (M.table z).domain :=
    (hc.continuous.tendsto' 0 0 (mul_zero _)).eventually ((M.table z).isOpen_domain.mem_nhds (M.table z).zero_mem_domain)
  filter_upwards [h1] with b hb
  have h2 : DifferentiableAt ℂ (fun b : ℂ => (M.table z).cincr (4 * π * M.g * b)) b :=
    DifferentiableAt.comp (g := (M.table z).cincr) (f := fun b : ℂ => 4 * π * M.g * b) b
      ((M.table z).cincr_holomorphic.differentiableAt ((M.table z).isOpen_domain.mem_nhds hb)) hc.differentiableAt
  exact (((M.S.evalC 1 0).differentiableAt.comp b h2).const_add _).sub (differentiableAt_id.mul_const _)

end Model
end General

/-- Real and complex derivatives at 0 of a real function f that is the restriction of a function holomorphic near 0. -/
theorem iteratedDeriv_of_restrict {n : ℕ} {f : ℝ → ℝ} {g : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z)
    (hf : ∀ x : ℝ, g x = f x) (hd : ContDiffAt ℝ n f 0) : iteratedDeriv n g 0 = (iteratedDeriv n f 0 : ℝ) := by
  rw [← iteratedDeriv_ofReal h, ← mixed_sum, ← mixed_sum]
  simp only [hf]
  have h1 : Reg n fun β : Fin n → ℝ => f (∑ i, β i) := by
    simpa only [zero_add] using Reg.comp_sum (c := 0) hd
  exact mixed_clm Complex.ofRealCLM h1

namespace Column

section Pressure
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ}
variable {z : ℝ} {n : ℕ} {logΛ : (Fin n → ℂ) → ℂ} {r : ℝ} {l h : (Fin n → ℂ) → (ℕ × X) →ᵇ ℂ}
  {e : Fin n → ℂ → (ℕ × X) →ᵇ ℂ} {ρ : Fin n → ℂ → ℂ}

/-- For n temperature pairs the increments l(λ) = δl and h(λ) = δh at λ_i = 2igβ_i have at β = 0 the derivatives, of order at most
one in each variable, of the increments l(b) - l⁰ and h(l(b)) - h(l⁰) of the integral equation (4.2) at b = β_1 + ⋯ + β_n. -/
theorem Family.null_l_h (F : Family M z (fun _ : Fin n => 1) (fun _ => 0) logΛ r l h e ρ) :
    Null n (fun β : Fin n → ℂ => l (fun i => 2 * Complex.I * M.g * β i) - (M.table z).cbsol (4 * π * M.g * ∑ i, β i)) ∧
    Null n (fun β : Fin n → ℂ => h (fun i => 2 * Complex.I * M.g * β i) - (M.table z).cincr (4 * π * M.g * ∑ i, β i)) := by
  have hlam : Differentiable ℂ fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i :=
    differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  have hin : ∀ᶠ β : Fin n → ℂ in 𝓝 0, (fun i => 2 * Complex.I * M.g * β i) ∈ ball (0 : Fin n → ℂ) r :=
    (hlam.continuous.tendsto' 0 0 (by funext i; simp)).eventually (ball_mem_nhds 0 F.pos)
  have hσ : ∀ p : ℕ × X, ‖(4 * π * M.g * ((M.table z).σ p : ℝ) : ℂ)‖ ≤
      ‖(4 * π * M.g : ℂ)‖ * M.σΩ_bm.exists_nonneg.choose := fun p => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (M.σΩ_bm.exists_nonneg.choose_spec.2 p) (norm_nonneg _)
  have hσc : Continuous fun p : ℕ × X => (4 * π * M.g * ((M.table z).σ p : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (M.table z).σ_cont)
  refine (M.table z).null_sub_pairs (K := M.S.op) (fun _ _ => rfl) (e := fun i τ => e i (2 * Complex.I * M.g * τ))
    (e' := toB fun p => (4 * π * M.g * ((M.table z).σ p : ℝ) : ℂ)) ?_ ?_ ?_ ?_ (fun i => ?_) (fun i => ?_)
    fun ω => toB_apply hσc hσ ω
  · filter_upwards [hin] with β hβ
    exact DifferentiableAt.comp (g := l) (f := fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i) β
      (F.l_hol.differentiableAt (isOpen_ball.mem_nhds hβ)) hlam.differentiableAt
  · have : (fun i => 2 * Complex.I * M.g * (0 : Fin n → ℂ) i) = 0 := by funext i; simp
    rw [this, F.l_zero]
  · filter_upwards [hin] with β hβ ω using F.h_eq _ hβ ω
  · filter_upwards [hin] with β hβ using F.elim _ hβ
  · rw [mul_zero, F.e_zero]
  · have h1 : HasDerivAt (fun τ : ℂ => 2 * Complex.I * M.g * τ) (2 * Complex.I * M.g) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * M.g : ℂ)
    have h2 : HasDerivAt (e i) (deriv (e i) 0) (2 * Complex.I * M.g * 0) := by rw [mul_zero]; exact (F.e_diff i).hasDerivAt
    refine (h2.scomp (0:ℂ) h1).congr_deriv ?_
    ext p
    rw [toB_apply hσc hσ, smul_apply, F.e_deriv]
    change _ = 4 * π * M.g * ((M.σΩ p : ℝ) : ℂ)
    unfold Model.σΩ src
    split_ifs
    · rw [zero_sub, M.S.even, smul_eq_mul]
      linear_combination (-(4 * π * M.g * (M.S.s p.2 : ℝ) : ℂ)) * Complex.I_mul_I
    · simp

/-- log Λ(2igβ) - [P(b) + 2πg a_2(0) b] at b = β_1 + ⋯ + β_n is in the ideal; here (s * R_1)(0) = b(e_* - 2πg a_2(0)) is used. -/
theorem Family.null_logΛ (F : Family M z (fun _ : Fin n => 1) (fun _ => 0) logΛ r l h e ρ) :
    Null n fun β : Fin n → ℂ => logΛ (fun i => 2 * Complex.I * M.g * β i) -
      (M.Pc z (∑ i, β i) + (∑ i, β i) * (2 * π * M.g * M.a 2 0 : ℝ)) := by
  have hlam : Continuous fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hin : ∀ᶠ β : Fin n → ℂ in 𝓝 0, (fun i => 2 * Complex.I * M.g * β i) ∈ ball (0 : Fin n → ℂ) r :=
    (hlam.tendsto' 0 0 (by funext i; simp)).eventually (ball_mem_nhds 0 F.pos)
  have h1 := F.null_l_h.2.clm (M.S.evalC 1 0)
  have h2 : Null n fun β : Fin n → ℂ => (0:ℂ) + ∑ i, (ρ i (2 * Complex.I * M.g * β i) +
      β i * ((M.eStar - 2 * π * M.g * M.a 2 0 : ℝ) : ℂ)) := by
    refine Null.single (e := fun i τ => ρ i (2 * Complex.I * M.g * τ) + τ * ((M.eStar - 2 * π * M.g * M.a 2 0 : ℝ) : ℂ))
      (fun i => ?_) (by simp [F.ρ_zero])
    have h3 : HasDerivAt (fun τ : ℂ => 2 * Complex.I * M.g * τ) (2 * Complex.I * M.g) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * M.g : ℂ)
    have h4 := F.ρ_deriv i
    have h5 : HasDerivAt (ρ i) (π * Complex.I * (M.S.cv (fun y => M.a 1 y - M.a (1 + 2) y) 0 : ℝ)) (2 * Complex.I * M.g * 0) := by
      rw [mul_zero]; exact h4
    have h6 := (h5.scomp (0:ℂ) h3).add ((hasDerivAt_id (0:ℂ)).mul_const ((M.eStar - 2 * π * M.g * M.a 2 0 : ℝ) : ℂ))
    refine h6.congr_deriv ?_
    rw [← M.thermal_source, smul_eq_mul]
    push_cast
    linear_combination (2 * π * M.g * (M.S.cv (fun y => M.a 1 y - M.a 3 y) 0 : ℝ) : ℂ) * Complex.I_mul_I
  refine (h1.add h2).congr ?_
  filter_upwards [hin] with β hβ
  rw [F.value _ hβ, map_sub, zero_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold Model.Pc
  push_cast
  ring

/-- **The Taylor coefficients of log Λ** for n temperature pairs: the mixed derivative in β_1, …, β_n at β = 0 is the n-th
derivative of P(b) + 2πg a_2(0) b at b = 0. -/
theorem Family.mixed_logΛ (F : Family M z (fun _ : Fin n => 1) (fun _ => 0) logΛ r l h e ρ) :
    mixed n (fun β : Fin n → ℂ => logΛ fun i => 2 * Complex.I * M.g * β i) =
      (iteratedDeriv n (fun b => M.P z b + b * (2 * π * M.g * M.a 2 0)) 0 : ℝ) := by
  have h1 : ∀ᶠ b : ℂ in 𝓝 0, DifferentiableAt ℂ (fun b : ℂ => M.Pc z b + b * (2 * π * M.g * M.a 2 0 : ℝ)) b :=
    (M.Pc_diff z).mono fun b hb => hb.add (differentiableAt_id.mul_const _)
  have h2 : Reg n fun β : Fin n → ℂ => M.Pc z (∑ i, β i) + (∑ i, β i) * (2 * π * M.g * M.a 2 0 : ℝ) := by
    refine Reg.of_differentiable ?_
    have h3 : Differentiable ℂ fun β : Fin n → ℂ => ∑ i, β i := Differentiable.fun_sum fun i _ => differentiable_apply i
    filter_upwards [(h3.continuous.tendsto' 0 0 (by simp)).eventually h1] with β hβ
    exact DifferentiableAt.comp (g := fun b : ℂ => M.Pc z b + b * (2 * π * M.g * M.a 2 0 : ℝ))
      (f := fun β : Fin n → ℂ => ∑ i, β i) β hβ h3.differentiableAt
  rw [mixed_eq F.null_logΛ h2, mixed_sum (fun b : ℂ => M.Pc z b + b * (2 * π * M.g * M.a 2 0 : ℝ))]
  refine iteratedDeriv_of_restrict h1 (fun x => ?_) ?_
  · rw [M.Pc_ofReal]; push_cast; ring
  · exact ((M.analytic_P z 0 (mem_univ _)).add (analyticAt_id.mul analyticAt_const)).contDiffAt

end Pressure

/-! ### Δ = 1 and Δ > 1 -/

section Models
open Raw
variable {z : ℝ} {n : ℕ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

/-- **The Taylor coefficients of the pressure, Δ = 1** (07_thermal.tex:88-107).  Let 𝒯_D be the fused transfer eigenvalues of n
temperature pairs, of dimension 2 and centre 0, at the field z, with reduced eigenvalues holomorphic in the displacements at every
point, and let Λ be the leading eigenvalue (3.20) at the displacements λ_i = 2iβ_i.  Let l(b) be the solution of (4.2), (4.4) and
P(b) its pressure (4.8).  Then ∂_{β_1} ⋯ ∂_{β_n} log Λ at β = 0 is the n-th derivative of P(b) + b at b = 0. -/
theorem taylor_isotropic (H : FusionData phiR 1 z (fun _ => 1) (fun _ => 0) U T Tr)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) :
    mixed n (fun β : Fin n → ℂ =>
        Complex.log (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) + b) 0 : ℝ) := by
  obtain ⟨r, l', h, e, ρ, F, -⟩ := family_isotropic (fun _ => le_rfl) H hA
  have h1 := F.mixed_logΛ
  obtain ⟨hs, ha, hg⟩ := line_kernels
  rw [← hs, ← hg] at hl
  rw [← hs, ← ha]
  have h2 : (fun b => pressureTBA volume lineModel.S.s lineModel.a 1 b (l b) + b) =
      fun b => lineModel.P z b + b * (2 * π * lineModel.g * lineModel.a 2 0) := by
    funext b; rw [delta_line, mul_one, ← lineModel.pressure_eq (hl b), hg]
  rw [h2, ← h1]
  simp only [hg, Complex.ofReal_one, mul_one]

/-- **The Taylor coefficients of the pressure, Δ > 1**, with t = arcosh Δ, g = sinh t and the 2π-periodic eigenvalues. -/
theorem taylor_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (H : FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) U T Tr)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) :
    mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) Tr
        fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) =
      (iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (Real.sinh (Real.arcosh Δ)) b (l b) + b * Δ) 0 : ℝ) := by
  obtain ⟨r, l', h, e, ρ, F, -⟩ := family_easyAxis hΔ (fun _ => le_rfl) H hp hA
  have h1 := Family.mixed_logΛ (M := circleModel Δ hΔ) F
  have h2 : (fun b => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l b) + b * Δ) =
      fun b => (circleModel Δ hΔ).P z b + b * (2 * π * (circleModel Δ hΔ).g * (circleModel Δ hΔ).a 2 0) := by
    funext b; rw [delta_circle hΔ, ← (circleModel Δ hΔ).pressure_eq (hl b)]; rfl
  rw [h2, ← h1]
  rfl

end Models
end Column

/-! ### The pressure for all real b -/

theorem iteratedDeriv_cancel {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (c : ℝ) {n : ℕ}
    (h : iteratedDeriv n (fun b => f b + b * c) 0 = iteratedDeriv n (fun b => g b + b * c) 0) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have hc : ContDiffAt ℝ n (fun b : ℝ => b * c) 0 := contDiffAt_id.mul contDiffAt_const
  have h1 := iteratedDeriv_fun_add (n := n) (x := (0:ℝ)) hf.contDiffAt hc
  have h2 := iteratedDeriv_fun_add (n := n) (x := (0:ℝ)) hg.contDiffAt hc
  rw [h1, h2] at h
  exact add_right_cancel h

namespace Column
open Raw

section All
variable {z : ℝ} {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ} {p : ℝ → ℝ}

/-- **P and p have the same derivatives at b = 0, Δ = 1** (07_thermal.tex:88-107).  For every n ≥ 1 let the fused transfer
eigenvalues of n temperature pairs be given, holomorphic in the displacements at every point, and let the first line of (3.19)
hold: ∂_{β_1} ⋯ ∂_{β_n} log Λ at β = 0 is the n-th derivative of p(b) + b at b = 0.  If p is real analytic at 0 with
p(0) = log(2 cosh(z/2)), then all its derivatives at b = 0 are those of the function P of (4.8). -/
theorem derivatives_isotropic (H : ∀ n, 1 ≤ n → FusionData phiR 1 z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n)) (hp : AnalyticAt ℝ p 0)
    (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => p b + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (n : ℕ) :
    iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b)) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := Chain.pressure_zero_model lineModel (l := l 0) (z := z) (by rw [line_kernels.1]; exact hl 0)
    rw [line_kernels.1, line_kernels.2.1] at h1
    rw [iteratedDeriv_zero, iteratedDeriv_zero, h0]
    exact h1.symm
  · have h1 := (hC n hn).symm.trans (taylor_isotropic (H n hn) (hA n hn) hl)
    refine iteratedDeriv_cancel hp ((pressure_of_taylor_isotropic hl).1 0 (mem_univ _)) 1 ?_
    simp only [mul_one]
    exact Complex.ofReal_injective h1

/-- **P and p have the same derivatives at b = 0, Δ > 1**, with t = arcosh Δ, g = sinh t and the 2π-periodic eigenvalues. -/
theorem derivatives_easyAxis {Δ : ℝ} (hΔ : 1 < Δ)
    (H : ∀ n, 1 ≤ n → FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ U n, ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n)) (hp : AnalyticAt ℝ p 0)
    (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (Tr n) fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => p b + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (n : ℕ) :
    iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b)) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iteratedDeriv_zero, iteratedDeriv_zero, h0]
    exact (Chain.pressure_zero_model (circleModel Δ hΔ) (hl 0)).symm
  · have h1 := (hC n hn).symm.trans (taylor_easyAxis hΔ (H n hn) (hT n hn) (hA n hn) hl)
    exact iteratedDeriv_cancel hp ((pressure_of_taylor_easyAxis hΔ hl).1 0 (mem_univ _)) Δ (Complex.ofReal_injective h1)

/-- **p = P for every real b, Δ = 1** (07_thermal.tex:107-109), under the conditions of `derivatives_isotropic`, for p real
analytic on ℝ. -/
theorem pressure_isotropic (H : ∀ n, 1 ≤ n → FusionData phiR 1 z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n)) (hp : AnalyticOnNhd ℝ p univ)
    (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => p b + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    p b = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) :=
  (pressure_of_taylor_isotropic hl).2 p hp (derivatives_isotropic H hA (hp 0 (mem_univ _)) h0 hC hl) b

/-- **p = P for every real b, Δ > 1**, under the conditions of `derivatives_easyAxis`, for p real analytic on ℝ. -/
theorem pressure_easyAxis {Δ : ℝ} (hΔ : 1 < Δ)
    (H : ∀ n, 1 ≤ n → FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ U n, ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n)) (hp : AnalyticOnNhd ℝ p univ)
    (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (Tr n) fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => p b + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    p b = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b) :=
  (pressure_of_taylor_easyAxis hΔ hl).2 p hp (derivatives_easyAxis hΔ H hT hA (hp 0 (mem_univ _)) h0 hC hl) b

end All
end Column

namespace Chain
open Raw Column
variable {J : ℝ} (h hL hR φ : ℝ) (per : Bool) {z : ℝ} {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {p : ℝ → ℝ}

/-- The limit of L⁻¹ log Z_L at b = 0 is log(2 cosh(z/2)). -/
theorem limit_zero {Δ : ℝ} (hlim : ∀ b, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p b))) :
    p 0 = Real.log (2 * Real.cosh (z/2)) :=
  tendsto_nhds_unique (hlim 0) (tendsto_const_nhds.congr fun n => (freeE_zero J h hL hR φ per Δ z n).symm)

/-- **The free energy per site at Δ = 1 from (3.19).**  Let L⁻¹ log Z_L converge to p(b), real analytic in b, and let the first
line of (3.19) hold for p and the leading eigenvalue Λ of n temperature pairs, n ≥ 1, whose fused transfer eigenvalues satisfy
`FusionData` and are holomorphic in the displacements at every point.  Then L⁻¹ log Z_L converges for every real b to the
function P(b) of (4.8). -/
theorem freeE_of_cumulant_isotropic (H : ∀ n, 1 ≤ n → FusionData phiR 1 z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => p b + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b))) := by
  rw [← pressure_isotropic H hA hp (limit_zero h hL hR φ per hlim) hC hl b]; exact hlim b

/-- **The free energy per site for Δ > 1 from (3.19)**, with t = arcosh Δ, g = sinh t and the 2π-periodic eigenvalues. -/
theorem freeE_of_cumulant_easyAxis {Δ : ℝ} (hΔ : 1 < Δ)
    (H : ∀ n, 1 ≤ n → FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ U n, ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (Tr n) fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => p b + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b))) := by
  rw [← pressure_easyAxis hΔ H hT hA hp (limit_zero h hL hR φ per hlim) hC hl b]; exact hlim b

end Chain

#print axioms Column.Family.null_l_h
#print axioms Column.Family.mixed_logΛ
#print axioms Column.taylor_isotropic
#print axioms Column.taylor_easyAxis
#print axioms Column.derivatives_isotropic
#print axioms Column.derivatives_easyAxis
#print axioms Column.pressure_isotropic
#print axioms Column.pressure_easyAxis
#print axioms Chain.freeE_of_cumulant_isotropic
#print axioms Chain.freeE_of_cumulant_easyAxis
end XXZ.AnnalsGibbs.TBA
end

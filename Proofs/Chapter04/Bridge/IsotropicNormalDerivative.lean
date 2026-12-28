import Bridge.StepsAxisTay
import Bridge.AxisSplitThm

/-!
The column with an extra pair and (4.14) for Δ ≥ 1 (07_thermal.tex:111-149, 05_column.tex:49-58, 04_inversion.tex:19-27,362-376).

The extra pair has the dimension k + 1 ≥ 2, the real centre x₀ with x₀ ≠ 0 (Δ = 1) or sin(x₀/2) ≠ 0 (Δ > 1), and the displacement
λ; the n ≥ 0 temperature pairs have the displacements 2igβ_i, g = 1 or g = sinh t, t = arcosh Δ.  There is no premise on the
columns.

* `respond_isotropic`, `respond_easyAxis`: ∂_λδl at λ = 0 satisfies V = 𝒦(qV) + iπf with f = -2e_k s(x₀ - ·).
* `respond_coeff_isotropic`, `respond_coeff_easyAxis`: the coefficients of δl and of ∂_λδl at zero displacements are those of l(b)
  and of the bounded solution u(b) of u = 𝒦(q(b)u) + iπf.
* `pair_coeff_isotropic`, `pair_coeff_easyAxis`: the coefficients of ∂_λ log Λ are those of d_{k+1}(x₀; b, z), the second line of
  (3.19), and those of iπf_{k+1}(x₀; b), f_{k+1} = s * (a_k - a_{k+2}) - 2s * H_k; d_{k+1} = iπf_{k+1} for all real b.
* `axisX_isotropic`, `axisX_easyAxis`: (4.14) for the functions d_D and I_D of the finite chains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Column (Family KOpC disp qfam dl LamV)
open Raw (phiR phiT)
open Taylor
open Inv (ID edge0 edgeD offLines NormalLine NormalCirc)
open Axis (lineHeights circHeights)

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {z : ℝ}

variable {n k₀ : ℕ} {x₀ : X} {logΛ : (Fin (n+1) → ℂ) → ℂ} {r : ℝ} {l h : (Fin (n+1) → ℂ) → (ℕ × X) →ᵇ ℂ}
  {e : Fin (n+1) → ℂ → (ℕ × X) →ᵇ ℂ} {ρ : Fin (n+1) → ℂ → ℂ}

/-- The response of a family with an additional pair at every point of row and rapidity: for small β the derivative V of δl in the
displacement of the additional pair satisfies V = 𝒦(qV) + iπf, f = -2e_k s(x₀ - ·), q = h'(l⁰ + δl), and
∂_λ log Λ = (s * q_1V_1)(0) + iπ(s * (a_k - a_{k+2}))(x₀). -/
theorem pair_eq (F : Family M z (Fin.cons k₀ fun _ : Fin n => 1) (Fin.cons x₀ fun _ => 0) logΛ r l h e ρ) :
    ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), (∀ᶠ s in 𝓝 (0:ℂ), disp M.g (Fin.cons s β : Fin (n+1) → ℂ) ∈ ball 0 r) ∧
      ∃ V : (ℕ × X) →ᵇ ℂ, (∀ p, HasDerivAt (fun s => l (disp M.g (Fin.cons s β)) p) (V p) 0) ∧
        (∀ j, 1 ≤ j → ∀ x, V (j, x) =
          KOpC μ M.S.s (fun i y => cfill (lref z i + l (disp M.g (Fin.cons 0 β)) (i, y)) * V (i, y)) j x +
            if j = k₀ then -(2 * π * Complex.I * (M.S.s (x₀ - x) : ℝ)) else 0) ∧
        HasDerivAt (fun s => logΛ (disp M.g (Fin.cons s β)))
          (M.S.cv (fun y => cfill (lref z 1 + l (disp M.g (Fin.cons 0 β)) (1, y)) * V (1, y)) 0 +
            π * Complex.I * (M.S.cv (fun y => M.a k₀ y - M.a (k₀ + 2) y) x₀ : ℝ)) 0 := by
  filter_upwards [near F.ev, F.deriv_rel, F.response_eq, F.logΛ_reg.2.1] with β h1 h2 h3 h4
  set V := d1 (fun w => l (disp M.g w)) β with hV
  have h5 : ∀ i, 1 ≤ i → ∀ y, (qfam M z l β * V) (i, y) =
      cfill (lref z i + l (disp M.g (Fin.cons 0 β)) (i, y)) * V (i, y) := fun i hi y => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [mul_apply, F.qfam_apply, tfill_eq_cfill (F.in_strip h1.self_of_nhds _).le, Model.lΩ_succ]
  refine ⟨h1, V, fun p => hasDerivAt_eval h2.1 p, fun j hj x => ?_, ?_⟩
  · have h6 := congrArg (fun f : (ℕ × X) →ᵇ ℂ => f (j, x)) h3.1
    refine h6.trans ?_
    rw [add_apply, M.S.op_row _ h5 hj, F.e_deriv 0]
    rfl
  · refine h4.hasDerivAt.congr_deriv (h3.2.trans ?_)
    rw [M.S.evalC_apply, (F.ρ_deriv 0).deriv]
    congr 2
    funext y
    exact h5 1 le_rfl y

/-- The coefficients of the response: the mixed derivative of δl at zero displacements, once in the displacement of the additional
pair and once in every β_i, is the n-th derivative at b = 0 of the solution u(b) of u = 𝒦(q(b)u) + iπf. -/
theorem pair_coeff (F : Family M z (Fin.cons k₀ fun _ : Fin n => 1) (Fin.cons x₀ fun _ => 0) logΛ r l h e ρ)
    {u : ℝ → (ℕ × X) →ᵇ ℂ} (hu : ∀ b, AnalyticAt ℝ u b)
    (hu1 : ∀ b, u b = M.S.op ((M.table z).cqB (M.β b) * u b) + deriv (e 0) 0) (p : ℕ × X) :
    mixed (n+1) (fun w : Fin (n+1) → ℂ => l (disp M.g w) p) = iteratedDeriv n (fun b => u b p) 0 := by
  have rV : Reg (n+1) fun w : Fin (n+1) → ℂ => l (disp M.g w) := Reg.of_differentiable F.l_diff
  set Q : (Fin n → ℝ) → (ℕ × X) →ᵇ ℂ := fun β => qfam M z l fun i => (β i : ℂ) with hQd
  set v : (Fin n → ℝ) → (ℕ × X) →ᵇ ℂ := fun β => d1 (fun w : Fin (n+1) → ℂ => l (disp M.g w)) fun i => (β i : ℂ) with hvd
  have rQ : Reg n Q := F.qfam_reg.restrict
  have rv : Reg n v := rV.der.restrict
  have ru : Reg n fun β : Fin n → ℝ => u (∑ i, β i) := by
    have h1 := Reg.comp_sum (n := n) (g := u) (c := 0) (hu 0).contDiffAt
    simpa only [zero_add] using h1
  have nQ : Null n fun β : Fin n → ℝ => Q β - (M.table z).cqB (M.β (∑ i, β i)) := by
    refine F.qfam_null.restrict.congr (Eventually.of_forall fun β => ?_)
    have h2 : ((M.β 1 : ℝ) : ℂ) * ∑ i, (β i : ℂ) = (M.β (∑ i, β i) : ℝ) := by unfold Model.β; push_cast; ring
    beta_reduce
    rw [h2]
  let K : ((ℕ × X) →ᵇ ℂ) →L[ℝ] ((ℕ × X) →ᵇ ℂ) := M.S.op.restrictScalars ℝ
  have nW : Null n fun β => v β - u (∑ i, β i) := by
    refine Null.core K (q := Q 0) (fun w hw => (M.table z).eq_zero_of_linear (K := M.S.op) (fun _ _ => rfl)
      (fun p => by change ‖qfam M z l _ p‖ ≤ 1; rw [F.qfam_apply]; exact norm_tfill_le _) w hw)
      (rv.sub ru) rQ rfl ((nQ.mul_right ru).clm K) ?_
    filter_upwards [tendsto_ofReal.eventually F.response_eq] with β hβ
    have h1 : v β = M.S.op (Q β * v β) + deriv (e 0) 0 := hβ.1
    change v β - u (∑ i, β i) = M.S.op (Q β * (v β - u (∑ i, β i))) +
      M.S.op ((Q β - (M.table z).cqB (M.β (∑ i, β i))) * u (∑ i, β i))
    conv_lhs => rw [h1, hu1 (∑ i, β i)]
    rw [← map_add, add_sub_add_right_eq_sub, ← map_sub]
    congr 1
    ring
  let A : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ p
  let B : ((ℕ × X) →ᵇ ℂ) →L[ℝ] ℂ := A.restrictScalars ℝ
  have h1 : mixed (n+1) (fun w : Fin (n+1) → ℂ => l (disp M.g w) p) = B (mixed n v) :=
    (mixed_clm A rV).trans (congrArg A (mixed_ofReal rV.der).symm)
  rw [h1, Taylor.mixed_eq nW ru, ← mixed_clm B ru]
  exact mixed_sum fun b => u b p

/-- The equation u = 𝒦(q(b)u) + iπf at a real b, row by row, with q = h'(l(b)) for the solution l(b) of (4.2), (4.4). -/
theorem curve_row {l : ℝ → ℕ → X → ℝ} (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b)) {k : ℕ} {f u : (ℕ × X) →ᵇ ℂ}
    (hf : ∀ p, f p = if p.1 = k then -(2 * π * Complex.I * (M.S.s (x₀ - p.2) : ℝ)) else 0) {b : ℝ}
    (hu : u = M.S.op ((M.table z).cqB (M.β b) * u) + f) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    u (j, x) = KOpC μ M.S.s (fun i y => (fill (l b i y) : ℂ) * u (i, y)) j x +
      if j = k then -(2 * π * Complex.I * (M.S.s (x₀ - x) : ℝ)) else 0 := by
  refine (congrArg (fun f : (ℕ × X) →ᵇ ℂ => f (j, x)) hu).trans ?_
  rw [add_apply, M.S.op_row _ (h := fun i y => (fill (l b i y) : ℂ) * u (i, y)) (fun i hi y => ?_) hj, hf]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [mul_apply, Table.cqB_apply, Table.cq_real, M.table_q, M.nonlinear_unique (hl b) hi y]
  rfl
end General

/-! ### An extra pair -/

section Pair
open AxisPair ExtraAxis AxPass
variable {z x₀ : ℝ} {k : ℕ}

section Isotropic
local notation "δ𝐥[" A "]" => dl phiR Complex.I (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) z (pairR A)
local notation "𝚲[" A "]" => LamV phiR Complex.I (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (pairR A)

/-- **The response equation of the column with an extra pair, Δ = 1** (07_thermal.tex:111-117).  Let V be the derivative of δl in
the displacement λ of the extra pair of dimension k + 1 at x₀ ≠ 0, at λ = 0 and displacements 2iβ_i of n ≥ 0 temperature pairs, β
near 0.  Then V = 𝒦(qV) + iπf with f = -2e_k s(x₀ - ·) and q = h'(l⁰ + δl), V is bounded, and
∂_λ log Λ = (s * q_1V_1)(0) + iπ(s * (a_k - a_{k+2}))(x₀). -/
theorem respond_isotropic (hk : 1 ≤ k) (hx : x₀ ≠ 0) {n : ℕ} (A : PairLine Q.rational n k z x₀) :
    ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), ∃ q V : ℕ → ℝ → ℂ, (∃ C, ∀ j x, ‖V j x‖ ≤ C) ∧ (∀ j, Continuous (V j)) ∧
      (∀ j, 1 ≤ j → ∀ x : ℝ, q j x = cfill (lref z j + δ𝐥[A] j (disp 1 (Fin.cons 0 β)) x) ∧
        HasDerivAt (fun s : ℂ => δ𝐥[A] j (disp 1 (Fin.cons s β)) x) (V j x) 0 ∧
        V j x = KOpC volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun i y => q i y * V i y) j x +
          if j = k then -(2 * π * Complex.I * (1 / (4 * Real.cosh (π * (x₀ - x) / 2)) : ℝ)) else 0) ∧
      HasDerivAt (fun s : ℂ => Complex.log (𝚲[A] (disp 1 (Fin.cons s β))))
        (lineModel.S.cv (fun y => q 1 y * V 1 y) 0 +
          π * Complex.I * (lineModel.S.cv (fun y => lineModel.a k y - lineModel.a (k+2) y) x₀ : ℝ)) 0 := by
  obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_line (ColLine.pair (z := z) hk hx A)
  filter_upwards [pair_eq F] with β ⟨h1, V, h2, h3, h4⟩
  rw [line_kernels.2.2] at h1 h2 h3 h4
  have h5 : ∀ j, 1 ≤ j → ∀ x : ℝ, l' (disp 1 (Fin.cons 0 β)) (j, x) = δ𝐥[A] j (disp 1 (Fin.cons 0 β)) x :=
    fun j hj x => hF _ h1.self_of_nhds j hj x
  refine ⟨fun j x => cfill (lref z j + l' (disp 1 (Fin.cons 0 β)) (j, x)), fun j x => V (j, x),
    ⟨‖V‖, fun j x => V.norm_coe_le_norm _⟩, fun j => V.continuous.comp (by fun_prop),
    fun j hj x => ⟨congrArg (fun w => cfill (lref z j + w)) (h5 j hj x), ?_, ?_⟩, h4⟩
  · exact (h2 (j, x)).congr_of_eventuallyEq (h1.mono fun s hs => (hF _ hs j hj x).symm)
  · have h6 := h3 j hj x
    rw [line_kernels.1] at h6
    exact h6

/-- **The Taylor coefficients of the response, Δ = 1** (07_thermal.tex:111-127).  Let l(b) be the solution of (4.2), (4.4).  For
every real b let u(b) be the bounded solution of u = 𝒦(q(b)u) + iπf, q(b) = h'(l(b)), f = -2e_k s(x₀ - ·); it is real analytic in
b.  For every number n of temperature pairs, at zero displacements: with the extra pair at λ = 0 the coefficients of δl_j(x) are
those of l_j(x; b) - l_j⁰, and the coefficients of ∂_λδl_j(x) are those of u_j(x; b). -/
theorem respond_coeff_isotropic {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (hk : 1 ≤ k) (hx : x₀ ≠ 0) :
    ∃ u : ℝ → ℕ → ℝ → ℂ, (∀ b, (∃ C, ∀ j x, ‖u b j x‖ ≤ C) ∧ (∀ j, Continuous (u b j)) ∧ ∀ j, 1 ≤ j → ∀ x,
        u b j x = KOpC volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun i y => (fill (l b i y) : ℂ) * u b i y) j x +
          if j = k then -(2 * π * Complex.I * (1 / (4 * Real.cosh (π * (x₀ - x) / 2)) : ℝ)) else 0) ∧
      (∀ j x, AnalyticOnNhd ℝ (fun b => u b j x) univ) ∧
      ∀ n (A : PairLine Q.rational n k z x₀) j, 1 ≤ j → ∀ x : ℝ,
        mixed n (fun β : Fin n → ℂ => δ𝐥[A] j (disp 1 (Fin.cons 0 β)) x) =
          (iteratedDeriv n (fun b => l b j x - lref z j) 0 : ℝ) ∧
        mixed (n+1) (fun w : Fin (n+1) → ℂ => δ𝐥[A] j (disp 1 w) x) = iteratedDeriv n (fun b => u b j x) 0 := by
  have hl' : ∀ b, NonlinearTBA volume lineModel.S.s lineModel.g b z (l b) := by rw [line_kernels.1]; exact hl
  obtain ⟨A₀⟩ := exists_pair_isotropic z hk hx 0
  obtain ⟨r₀, l₀, h₀, e₀, ρ₀, F₀, -⟩ := family_line (ColLine.pair (z := z) hk hx A₀)
  obtain ⟨u, hu, hu1, -⟩ := Column.response_curve lineModel z hk x₀ (f₀ := deriv (e₀ 0) 0) fun p => F₀.e_deriv 0 p
  refine ⟨fun b j x => u b (j, x), fun b => ⟨⟨‖u b‖, fun j x => (u b).norm_coe_le_norm _⟩,
    fun j => (u b).continuous.comp (by fun_prop), fun j hj x => ?_⟩, fun j x b _ => ?_, fun n A j hj x => ?_⟩
  · have h6 := curve_row hl' (x₀ := x₀) (fun p => F₀.e_deriv 0 p) (hu1 b) hj x
    rw [line_kernels.1] at h6
    exact h6
  · exact ((BoundedContinuousFunction.evalCLM ℝ (j, x) : ((ℕ × ℝ) →ᵇ ℂ) →L[ℝ] ℂ).analyticAt _).comp (hu b)
  · obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_line (ColLine.pair (z := z) hk hx A)
    have e1 : deriv (e 0) 0 = deriv (e₀ 0) 0 := by
      ext p; exact (F.e_deriv 0 p).trans (F₀.e_deriv 0 p).symm
    have e2 : ((lineModel.β 1 : ℝ) : ℂ) = 4 * π * lineModel.g := by unfold Model.β; push_cast; ring
    have h1 := F.l_null
    rw [e2] at h1
    have h2 := coeff_row h1 hl' hj x
    have h3 := pair_coeff F hu (by rw [e1]; exact hu1) (j, x)
    rw [line_kernels.2.2] at h2 h3
    have h4 := F.ev
    rw [line_kernels.2.2] at h4
    exact ⟨(mixed_congr ((tendsto_cons.eventually h4).mono fun β hβ => (hF _ hβ j hj x).symm)).trans h2,
      (mixed_congr (h4.mono fun w hw => (hF _ hw j hj x).symm)).trans h3⟩
/-- **The Taylor coefficients of ∂_λ log Λ, Δ = 1** (07_thermal.tex:126-133 and the second line of (3.19)): for every n they are
the n-th derivatives at b = 0 of d_{k+1}(x₀; b, z) and of iπf_{k+1}(x₀; b), f_{k+1} = s * (a_k - a_{k+2}) - 2s * H_k, where
d_{k+1} is the limit (3.12) and l, T, H are the solutions of (4.2)-(4.4); and d_{k+1} = iπf_{k+1} for all real b. -/
theorem pair_coeff_isotropic {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    (hk : 1 ≤ k) (hx : x₀ ≠ 0) :
    (∀ n (A : PairLine Q.rational n k z x₀),
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (𝚲[A] (disp 1 w))) = iteratedDeriv n (fun b => dRat b z (k+1) x₀) 0 ∧
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (𝚲[A] (disp 1 w))) =
        iteratedDeriv n (fun b => ((π * lineModel.fAx (holes (l b) (T b)) k x₀ : ℝ) : ℂ) * Complex.I) 0) ∧
    ∀ b, dRat b z (k+1) x₀ = ((π * lineModel.fAx (holes (l b) (T b)) k x₀ : ℝ) : ℂ) * Complex.I := by
  have h1 : ∀ b, dRat b z (k+1) x₀ = ((π * lineModel.fAx (holes (l b) (T b)) k x₀ : ℝ) : ℂ) * Complex.I := fun b => by
    have hR := PairAxis.respLine_dRat (D := k+1) (by omega) hx z
    have h2 := hR.im_eq hl hT hk b
    have h3 := hR.re_eq hl hT hk b
    refine Complex.ext ?_ ?_
    · rw [h3, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    · rw [h2, Complex.mul_I_im, Complex.ofReal_re]
  refine ⟨fun n A => ?_, h1⟩
  have hy : |(x₀:ℂ).im| < 1 := by simp
  have h2 := (mixed_isotropic A).trans (tendsto_nhds_unique (PairAxis.limit_isotropic hk hy (by simpa using hx) z A)
    (finiteRat_derivative hy (by simpa using hx) 0 z (by omega) n))
  refine ⟨h2, h2.trans ?_⟩
  simp only [h1]

/-- **(4.14), Δ = 1** (07_thermal.tex:134-149, 04_inversion.tex:19-27, 362-376), for all real b and z and D = n+1 ≥ 2.  For x ≠ 0
the function X_D = a_D + Im d_D(·; b, z)/π is 2s * (a_n - H_n) = (a_n - H_n)/C, and for x ≠ 0, |y| < 1 the function
I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh of (3.15) has the derivative ∂_yI_D = π(C_y/C)(a_n - H_n).  Every family I_D with
the data (3.16), harmonic for |y| < 1 with I_D(x,0) = 0 and ∂_yI_D(x,0) = πX_D(x) for x ≠ 0, satisfies this for all real x. -/
theorem axisX_isotropic {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b)) (b : ℝ) :
    (∀ n (x : ℝ), x ≠ 0 → lineModel.a (n+2) x + (dRat b z (n+2) x).im / π =
      2 * lineModel.S.cv (fun y => lineModel.a (n+1) y - holes (l b) (T b) (n+1) y) x) ∧
    (∀ n (x y : ℝ), x ≠ 0 → |y| < 1 → HasDerivAt
      (fun y : ℝ => ID (edge0 id 1 0 (n+2)) (edgeD id 1 0 (n+2)) (dRat b z (n+2)) (x + y * Complex.I))
      (π * conv volume (lineHeights.κ y) (fun u => lineModel.a (n+1) u - holes (l b) (T b) (n+1) u) x) y) ∧
    ∀ I : ℕ → ℝ → ℝ → ℝ, NormalLine (fun D x => dRat b z D x) I → lineHeights.Momentum (holes (l b) (T b)) I := by
  have h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → Column.RespLine z (D-1) x₀ fun b => dRat b z D x₀ :=
    fun D hD x₀ hx => PairAxis.respLine_dRat hD hx z
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (Axis.line_holes (hl b) (hT b) n).2
  have hM := lineHeights.IM_momentum hH
  refine ⟨fun n x hx => ?_, fun n x y hx hy => ?_,
    fun I hI => (Inv.momentum_isotropic (d := fun D b => dRat b z D) hl hT h3 hI).2⟩
  · refine (Column.XAx_of_im lineModel _ n x ((h3 (n+2) (by omega) x hx).im_eq hl hT (by omega) b)).trans ?_
    exact lineModel.XAx_eq (by omega) (hH n) x
  · refine (hM.deriv n x hy).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with y' hy'
    have h4 : (x + y' * Complex.I : ℂ) ∈ offLines 1 {0} := ⟨by simpa using hy', by simpa using hx⟩
    refine (Inv.ID_isotropic (d := fun D b => dRat b z D) hl hT (fun D hD => dRat_holomorphic b z hD) h3 n h4).trans ?_
    congr 1 <;> simp
end Isotropic

section EasyAxis
variable {Δ : ℝ} {hΔ : 1 < Δ}
local notation "δ𝐥[" A "]" => dl phiT (Real.arcosh Δ * Complex.I) (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) z (pairR A)
local notation "𝚲[" A "]" => LamV phiT (Real.arcosh Δ * Complex.I) (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (pairR A)
local notation "g" => Real.sinh (Real.arcosh Δ)

theorem family_pair (hΔ : 1 < Δ) (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) {n : ℕ}
    (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀) : ∃ r l h e ρ,
      Family (circleModel Δ hΔ) z (Fin.cons k fun _ : Fin n => 1) (Fin.cons (x₀ : Circ) fun _ => 0)
        (fun lam => Complex.log (𝚲[A] lam)) r l h e ρ ∧
      ∀ lam ∈ ball 0 r, ∀ j, 1 ≤ j → ∀ x : ℝ, l lam (j, (x : Circ)) = δ𝐥[A] j lam x := by
  have h1 := family_circ (ColCirc.pair (hΔ := hΔ) (z := z) hk hx A)
  have hc : (fun ν => (((Fin.cons x₀ fun _ => 0 : Fin (n+1) → ℝ) ν : ℝ) : Circ)) = Fin.cons (x₀ : Circ) fun _ => 0 := by
    funext ν
    refine Fin.cases rfl (fun i => ?_) ν
    simp
  rw [hc] at h1
  exact h1

/-- **The response equation of the column with an extra pair, Δ > 1**, on the circle ℝ/2πℤ, with t = arcosh Δ, g = sinh t and
the displacements 2igβ_i: the statement of `respond_isotropic` for sin(x₀/2) ≠ 0. -/
theorem respond_easyAxis (hΔ : 1 < Δ) (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) {n : ℕ}
    (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀) :
    ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), ∃ q V : ℕ → Circ → ℂ, (∃ C, ∀ j x, ‖V j x‖ ≤ C) ∧ (∀ j, Continuous (V j)) ∧
      (∀ j, 1 ≤ j → ∀ x : ℝ, q j x = cfill (lref z j + δ𝐥[A] j (disp g (Fin.cons 0 β)) x) ∧
        HasDerivAt (fun s : ℂ => δ𝐥[A] j (disp g (Fin.cons s β)) x) (V j x) 0 ∧
        V j x = KOpC volume (sCirc (Real.arcosh Δ)) (fun i y => q i y * V i y) j x +
          if j = k then -(2 * π * Complex.I * (sCirc (Real.arcosh Δ) (x₀ - x) : ℝ)) else 0) ∧
      HasDerivAt (fun s : ℂ => Complex.log (𝚲[A] (disp g (Fin.cons s β))))
        ((circleModel Δ hΔ).S.cv (fun y => q 1 y * V 1 y) 0 + π * Complex.I *
          ((circleModel Δ hΔ).S.cv (fun y => (circleModel Δ hΔ).a k y - (circleModel Δ hΔ).a (k+2) y) x₀ : ℝ)) 0 := by
  obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_pair hΔ hk hx A
  filter_upwards [pair_eq F] with β ⟨h1, V, h2, h3, h4⟩
  have h5 : ∀ j, 1 ≤ j → ∀ x : ℝ, l' (disp g (Fin.cons 0 β)) (j, (x : Circ)) = δ𝐥[A] j (disp g (Fin.cons 0 β)) x :=
    fun j hj x => hF _ h1.self_of_nhds j hj x
  exact ⟨fun j x => cfill (lref z j + l' (disp g (Fin.cons 0 β)) (j, x)), fun j x => V (j, x),
    ⟨‖V‖, fun j x => V.norm_coe_le_norm _⟩, fun j => V.continuous.comp (by fun_prop),
    fun j hj x => ⟨congrArg (fun w => cfill (lref z j + w)) (h5 j hj x),
      (h2 (j, (x : Circ))).congr_of_eventuallyEq (h1.mono fun s hs => (hF _ hs j hj x).symm), h3 j hj x⟩, h4⟩

/-- **The Taylor coefficients of the response, Δ > 1**: the statement of `respond_coeff_isotropic` on the circle ℝ/2πℤ. -/
theorem respond_coeff_easyAxis (hΔ : 1 < Δ) {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) g b z (l b)) (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) :
    ∃ u : ℝ → ℕ → Circ → ℂ, (∀ b, (∃ C, ∀ j x, ‖u b j x‖ ≤ C) ∧ (∀ j, Continuous (u b j)) ∧ ∀ j, 1 ≤ j → ∀ x,
        u b j x = KOpC volume (sCirc (Real.arcosh Δ)) (fun i y => (fill (l b i y) : ℂ) * u b i y) j x +
          if j = k then -(2 * π * Complex.I * (sCirc (Real.arcosh Δ) (x₀ - x) : ℝ)) else 0) ∧
      (∀ j x, AnalyticOnNhd ℝ (fun b => u b j x) univ) ∧
      ∀ n (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀) j, 1 ≤ j → ∀ x : ℝ,
        mixed n (fun β : Fin n → ℂ => δ𝐥[A] j (disp g (Fin.cons 0 β)) x) =
          (iteratedDeriv n (fun b => l b j (x : Circ) - lref z j) 0 : ℝ) ∧
        mixed (n+1) (fun w : Fin (n+1) → ℂ => δ𝐥[A] j (disp g w) x) = iteratedDeriv n (fun b => u b j x) 0 := by
  obtain ⟨A₀⟩ := exists_pair_easyAxis hΔ z hk hx 0
  obtain ⟨r₀, l₀, h₀, e₀, ρ₀, F₀, -⟩ := family_pair hΔ hk hx A₀
  obtain ⟨u, hu, hu1, -⟩ := Column.response_curve (circleModel Δ hΔ) z hk (x₀ : Circ) (f₀ := deriv (e₀ 0) 0)
    fun p => F₀.e_deriv 0 p
  refine ⟨fun b j x => u b (j, x), fun b => ⟨⟨‖u b‖, fun j x => (u b).norm_coe_le_norm _⟩,
    fun j => (u b).continuous.comp (by fun_prop), fun j hj x => curve_row (M := circleModel Δ hΔ) hl (x₀ := (x₀ : Circ))
      (fun p => F₀.e_deriv 0 p) (hu1 b) hj x⟩, fun j x b _ => ?_, fun n A j hj x => ?_⟩
  · exact ((BoundedContinuousFunction.evalCLM ℝ (j, x) : ((ℕ × Circ) →ᵇ ℂ) →L[ℝ] ℂ).analyticAt _).comp (hu b)
  · obtain ⟨r, l', h', e, ρ, F, hF⟩ := family_pair hΔ hk hx A
    have e1 : deriv (e 0) 0 = deriv (e₀ 0) 0 := by
      ext p; exact (F.e_deriv 0 p).trans (F₀.e_deriv 0 p).symm
    have e2 : (((circleModel Δ hΔ).β 1 : ℝ) : ℂ) = 4 * π * (circleModel Δ hΔ).g := by unfold Model.β; push_cast; ring
    have h1 := F.l_null
    rw [e2] at h1
    exact ⟨(mixed_congr ((tendsto_cons.eventually F.ev).mono fun β hβ => (hF _ hβ j hj x).symm)).trans
        (coeff_row (M := circleModel Δ hΔ) h1 hl hj (x : Circ)),
      (mixed_congr (F.ev.mono fun w hw => (hF _ hw j hj x).symm)).trans
        (pair_coeff F hu (by rw [e1]; exact hu1) (j, (x : Circ)))⟩

/-- **The Taylor coefficients of ∂_λ log Λ, Δ > 1**: the statement of `pair_coeff_isotropic` for sin(x₀/2) ≠ 0. -/
theorem pair_coeff_easyAxis {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) g b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) :
    (∀ n (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀),
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (𝚲[A] (disp g w))) =
        iteratedDeriv n (fun b => dSin hΔ b z (k+1) x₀) 0 ∧
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (𝚲[A] (disp g w))) =
        iteratedDeriv n (fun b => ((π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) k (x₀ : Circ) : ℝ) : ℂ) * Complex.I) 0) ∧
    ∀ b, dSin hΔ b z (k+1) x₀ = ((π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) k (x₀ : Circ) : ℝ) : ℂ) * Complex.I := by
  have h1 : ∀ b, dSin hΔ b z (k+1) x₀ =
      ((π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) k (x₀ : Circ) : ℝ) : ℂ) * Complex.I := fun b => by
    have hR := PairAxis.respCirc_half hΔ (D := k+1) (by omega) hx z
    have h2 := hR.im_eq hΔ hl hT hk b
    have h3 := hR.re_eq hΔ hl hT hk b
    refine Complex.ext ?_ ?_
    · rw [h3, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    · rw [h2, Complex.mul_I_im, Complex.ofReal_re]
  refine ⟨fun n A => ?_, h1⟩
  have hy : |(x₀:ℂ).im| < Real.arcosh Δ := by simpa using Real.arcosh_pos hΔ
  have h2 := (mixed_easyAxis (Real.arcosh_pos hΔ) A).trans (tendsto_nhds_unique
    (PairAxis.limit_easyAxis hΔ hk hy (by simpa using hx) z A) (finiteSin_derivative hΔ hy (by simpa using hx) 0 z (by omega) n))
  refine ⟨h2, h2.trans ?_⟩
  simp only [h1]

/-- **(4.14), Δ > 1**, with t = arcosh Δ, for all real b and z and D = n+1 ≥ 2: the statement of `axisX_isotropic` on the circle
ℝ/2πℤ, the first identity for sin(x/2) ≠ 0 and the others, as in (3.16), with the exceptional set πℤ. -/
theorem axisX_easyAxis {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) g b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) (b : ℝ) :
    (∀ n (x : ℝ), Real.sin (x/2) ≠ 0 → (circleModel Δ hΔ).a (n+2) (x : Circ) + (dSin hΔ b z (n+2) x).im / π =
      2 * (circleModel Δ hΔ).S.cv (fun y => (circleModel Δ hΔ).a (n+1) y - holes (l b) (T b) (n+1) y) (x : Circ)) ∧
    (∀ n (x y : ℝ), Real.sin x ≠ 0 → |y| < Real.arcosh Δ → HasDerivAt (fun y : ℝ =>
        ID (edge0 Complex.sin (Real.arcosh Δ) 0 (n+2)) (edgeD Complex.sin (Real.arcosh Δ) 0 (n+2)) (dSin hΔ b z (n+2))
          (x + y * Complex.I))
      (π * conv volume ((circHeights Δ hΔ).κ y)
        (fun u => (circleModel Δ hΔ).a (n+1) u - holes (l b) (T b) (n+1) u) (x : Circ)) y) ∧
    ∀ I : ℕ → Circ → ℝ → ℝ, NormalCirc Δ hΔ (fun D x => dSin hΔ b z D x) I →
      (circHeights Δ hΔ).Momentum (holes (l b) (T b)) I := by
  have h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → Column.RespCirc Δ z (D-1) x₀ fun b => dSin hΔ b z D x₀ :=
    fun D hD x₀ hx => PairAxis.respCirc_dSin hΔ hD hx z
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (Axis.Reg.of_circ (Axis.circ_holes hΔ (hl b) (hT b) n)).bm
  have hM := (circHeights Δ hΔ).IM_momentum hH
  refine ⟨fun n x hx => ?_, fun n x y hx hy => ?_,
    fun I hI => (Inv.momentum_easyAxis hΔ (d := fun D b => dSin hΔ b z D) hl hT h3 hI).2⟩
  · refine (Column.XAx_of_im (circleModel Δ hΔ) _ n x
      ((PairAxis.respCirc_half hΔ (D := n+2) (by omega) hx z).im_eq hΔ hl hT (by omega) b)).trans ?_
    exact (circleModel Δ hΔ).XAx_eq (by omega) (hH n) x
  · refine (hM.deriv n (x : Circ) hy).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with y' hy'
    have h4 : (x + y' * Complex.I : ℂ) ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} :=
      ⟨by simpa using hy', by simpa using hx⟩
    refine (Inv.ID_easyAxis hΔ (d := fun D b => dSin hΔ b z D) hl hT (fun D hD => dSin_holomorphic hΔ b z hD) h3 n h4).trans ?_
    congr 1 <;> simp
end EasyAxis
end Pair

#print axioms respond_isotropic
#print axioms respond_coeff_isotropic
#print axioms pair_coeff_isotropic
#print axioms axisX_isotropic
#print axioms respond_easyAxis
#print axioms respond_coeff_easyAxis
#print axioms pair_coeff_easyAxis
#print axioms axisX_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

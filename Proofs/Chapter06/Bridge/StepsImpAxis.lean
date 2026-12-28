import Bridge.StepsImp

/-!
(6.11), 13c_distinct.tex:110-119, for Δ ≥ 1: u = j, v = 1, φ_u = 0, σ_j = 1.

`row_isotropic` (Δ = 1) and `row_easyAxis` (Δ > 1) state both identities for all j ≥ 1 and all real b, z and x, with the
solutions l of (4.2) and T of (4.3) and the functions Z_d(y, b, z) of (6.7).

For n temperature pairs with displacements λ_i = 2𝗌(η)β_i the eigenvalues 𝒯_D of `Bridge.chainData` satisfy
e^{l_j(x)} 𝒯_1(x + (j+1)η) 𝒯_1(x - (j+1)η) = 𝒯_j(x) 𝒯_{j+2}(x) (`column_row`).  Up to functions whose derivatives of first order
in each β_i vanish at 0 (`Taylor.Null`), 𝒯_D/g_D^n is Z_D at the temperature β_1 + ⋯ + β_n by (6.8) (`ImpZ.extension`), and
e^{l_j} is the exponential of the solution l_j of (4.2) at b = β_1 + ⋯ + β_n (`eqv_exp`).  Hence all derivatives at b = 0 of
the two sides of (6.11) agree, and both sides are real analytic in b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Filter Set Metric MeasureTheory BoundedContinuousFunction
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open XXZ.AnnalsGibbs.TBA.Taylor XXZ.AnnalsGibbs.TBA.Column XXZ.AnnalsGibbs.TBA.Raw Distinct.ColumnTrace
open Distinct.ColumnTrace.Charge.Grid.Impurity (Z Z_atZero)
open ImpZ (Eqv extension factor_eq cancel_alg trace_eq)
open Distinct (Good gFactor)

/-! ### The row identity for the column -/

section Row
variable {ϕ : ℂ → ℂ} {t z : ℝ} {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ} {U : Set (ι → ℂ)}
  {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- e^{l_j(x)} 𝒯_1(x + (j+1)η) 𝒯_1(x - (j+1)η) = 𝒯_j(x) 𝒯_{j+2}(x) for the column, with l_j = l⁰_j + δl_j. -/
theorem column_row (H : FusionData ϕ t z k c U T Tr) (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t)
    {lam : ι → ℂ} (hl : lam ∈ U) (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    Complex.exp ((lref z j : ℝ) + dl ϕ (t * Complex.I) k c z Tr j lam x) *
        (T 1 lam (x + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (x - (j+1:ℕ) * (t * Complex.I))) =
      T j lam x * T (j+2) lam x := by
  have y0 : |(x:ℂ).im| ≤ t := by simpa using ht.le
  have hj2 : 1 ≤ j + 2 := by omega
  have h0 : el ϕ (t * Complex.I) k c Tr j lam x ≠ 0 := by
    unfold el
    rw [H.Tr_exp hd hz ht hl hj y0, H.Tr_exp hd hz ht hl hj2 y0]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (H.Tr_ne hd hz ht hj y0) (Complex.exp_ne_zero _))
      (mul_ne_zero (H.Tr_ne hd hz ht hj2 y0) (Complex.exp_ne_zero _))) (Finset.prod_ne_zero_iff.2 fun ν _ => ?_)
    have h1 := den_ne hz j (k ν) (c ν - x) (hS.im ν)
    have h2 := num_ne hz j (k ν) (c ν - x) (hS.im ν)
    rw [Complex.ofReal_sub] at h1 h2
    exact mul_ne_zero h2 (inv_ne_zero h1)
  have h3 := cancel_BP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j lam x
  have h4 := hS.denP_ne (c := c) hz j x
  unfold dl
  rw [add_sub_cancel, Complex.exp_log h0, H.first lam hl, H.first lam hl, H.reduced lam hl j hj,
    H.reduced lam hl (j+2) (by omega)]
  unfold el
  rw [prod_facB]
  have alg : ∀ {a b N D R₁ R₂ P Q : ℂ}, D ≠ 0 → P * Q * D = R₁ * R₂ * N → a * b * (N * D⁻¹) * (R₁ * R₂) = a * P * (b * Q) := by
    intro a b N D R₁ R₂ P Q h1 h2
    field_simp
    linear_combination -(a * b) * h2
  exact alg h4 h3

end Row

/-! ### The solution of (4.2) as a function of complex b near 0 -/

section Solution
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- e^{l_j(x)} for complex b near 0. -/
def expC (M : Model X μ) (z : ℝ) (j : ℕ) (x : X) (b : ℂ) : ℂ :=
  Complex.exp ((lref z j : ℝ) + (M.table z).cbsol (4 * π * M.g * b) (j, x))

variable (M : Model X μ) (z : ℝ) (j : ℕ) (x : X)

theorem expC_real (b : ℝ) : expC M z j x b = (Real.exp (M.l z b j x) : ℝ) := by
  have h : (4 * π * M.g * (b:ℂ) : ℂ) = ((M.β b : ℝ) : ℂ) := by unfold Model.β; push_cast; ring
  unfold expC Model.l
  rw [h, Table.cbsol_apply, ← Table.ofReal_sol, ← Complex.ofReal_add, ← Complex.ofReal_exp]

theorem expC_zero : expC M z j x 0 = (Real.exp (lref z j) : ℝ) := by
  unfold expC
  rw [mul_zero, Table.cbsol_zero, FunLike.coe_zero, Pi.zero_apply, add_zero, Complex.ofReal_exp]

theorem sol_near : ∀ᶠ b : ℂ in 𝓝 0, DifferentiableAt ℂ (fun b : ℂ => (M.table z).cbsol (4 * π * M.g * b) (j, x)) b := by
  have hc : Differentiable ℂ fun b : ℂ => 4 * π * M.g * b := differentiable_id.const_mul _
  have h1 : ∀ᶠ b : ℂ in 𝓝 0, 4 * π * M.g * b ∈ (M.table z).domain :=
    (hc.continuous.tendsto' 0 0 (mul_zero _)).eventually ((M.table z).isOpen_domain.mem_nhds (M.table z).zero_mem_domain)
  filter_upwards [h1] with b hb
  have h2 : DifferentiableAt ℂ (fun b : ℂ => (M.table z).cbsol (4 * π * M.g * b)) b :=
    DifferentiableAt.comp (g := (M.table z).cbsol) (f := fun b : ℂ => 4 * π * M.g * b) b
      ((M.table z).cbsol_holomorphic.differentiableAt ((M.table z).isOpen_domain.mem_nhds hb)) hc.differentiableAt
  exact ((evalCLM ℂ (β := ℂ) (j, x)).differentiableAt).comp b h2

theorem expC_analytic : AnalyticAt ℂ (expC M z j x) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [sol_near M z j x] with b hb
  exact (hb.const_add _).cexp

/-- If A - B is in the ideal and A and B are holomorphic near 0, then e^A - e^B is in the ideal. -/
theorem null_exp {n : ℕ} {A B : (Fin n → ℂ) → ℂ} (h : Null n fun β => A β - B β) (hA : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ A β)
    (hB : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ B β) : Null n fun β => Complex.exp (A β) - Complex.exp (B β) := by
  have hs : Differentiable ℂ (dslope Complex.exp 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    exact Complex.differentiable_exp.differentiableOn
  have h1 : Reg n fun β => Complex.exp (B β) * dslope Complex.exp 0 (A β - B β) := by
    refine Reg.of_differentiable ?_
    filter_upwards [hA, hB] with β h1 h2
    exact h2.cexp.mul (DifferentiableAt.comp (g := dslope Complex.exp 0) (f := fun β => A β - B β) β hs.differentiableAt
      (h1.sub h2))
  refine (h.mul_right h1).congr (Eventually.of_forall fun β => ?_)
  have h2 := sub_smul_dslope Complex.exp 0 (A β - B β)
  rw [sub_zero, Complex.exp_zero, smul_eq_mul] at h2
  have h3 : Complex.exp (A β) = Complex.exp (B β) * Complex.exp (A β - B β) := by rw [← Complex.exp_add]; congr 1; ring
  beta_reduce
  rw [h3]
  linear_combination Complex.exp (B β) * h2

variable {n : ℕ} {logΛ : (Fin n → ℂ) → ℂ} {r : ℝ} {l h : (Fin n → ℂ) → (ℕ × X) →ᵇ ℂ} {e : Fin n → ℂ → (ℕ × X) →ᵇ ℂ}
  {ρ : Fin n → ℂ → ℂ} {M z}

/-- For n temperature pairs with λ_i = 2igβ_i the function e^{l_j(x)} of the column has the same derivatives at 0 of order at most
one in each β_i as e^{l_j(x)} at b = β_1 + ⋯ + β_n. -/
theorem eqv_exp (F : Family M z (fun _ : Fin n => 1) (fun _ => 0) logΛ r l h e ρ) (j : ℕ) (x : X) :
    Eqv n (fun β => Complex.exp ((lref z j : ℝ) + l (fun i => 2 * Complex.I * M.g * β i) (j, x)))
      fun β => expC M z j x (∑ i, β i) := by
  have hlam : Differentiable ℂ fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i :=
    differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  have hin : ∀ᶠ β : Fin n → ℂ in 𝓝 0, (fun i => 2 * Complex.I * M.g * β i) ∈ ball (0 : Fin n → ℂ) r :=
    (hlam.continuous.tendsto' 0 0 (by funext i; simp)).eventually (ball_mem_nhds 0 F.pos)
  have hsum : Differentiable ℂ fun β : Fin n → ℂ => ∑ i, β i := Differentiable.fun_sum fun i _ => differentiable_apply i
  constructor
  · refine null_exp ((F.null_l_h.1.clm (evalCLM ℂ (β := ℂ) (j, x))).congr (Eventually.of_forall fun β => ?_)) ?_ ?_
    · beta_reduce
      rw [add_sub_add_left_eq_sub]; rfl
    · filter_upwards [hin] with β hβ
      have h1 : DifferentiableAt ℂ (fun β : Fin n → ℂ => l fun i => 2 * Complex.I * M.g * β i) β :=
        DifferentiableAt.comp (g := l) (f := fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i) β
          (F.l_hol.differentiableAt (isOpen_ball.mem_nhds hβ)) hlam.differentiableAt
      exact ((evalCLM ℂ (β := ℂ) (j, x)).differentiableAt.comp β h1).const_add _
    · filter_upwards [(hsum.continuous.tendsto' 0 0 (by simp)).eventually (sol_near M z j x)] with β hβ
      exact (DifferentiableAt.comp (g := fun b : ℂ => (M.table z).cbsol (4 * π * M.g * b) (j, x))
        (f := fun β : Fin n → ℂ => ∑ i, β i) β hβ hsum.differentiableAt).const_add _
  · simpa only [zero_add] using Reg.comp_sum (c := 0) ((expC_analytic M z j x).contDiffAt (n := n))

end Solution

/-! ### (6.11) for Δ ≥ 1 -/

section Core
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
variable {W : Q.Weights}

/-- The variables λ_i = 2𝗌(η)β_i of the column. -/
theorem colT_beta (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n D : ℕ) (y : ℂ) (β : Fin n → ℂ) :
    colT hW hw z n D (fun i => 2 * W.s W.η * β i) y = (thermal hW hw z n).q D y β := by
  unfold colT
  congr 1
  funext i
  exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hw)

/-- For n ≥ 1 temperature pairs: a function G of β with the derivatives of e^{l_j(x)} at b = β_1 + ⋯ + β_n, and with
G 𝒯_1(x + (j+1)η) 𝒯_1(x - (j+1)η) = 𝒯_j(x) 𝒯_{j+2}(x) near β = 0. -/
theorem column_eqv (hW : Physical W) (hw : W.s W.η ≠ 0) {M : Model X μ} {ϕ : ℂ → ℂ} {t z : ℝ} (ht : 0 < t)
    (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (hs : Small ϕ t) (hη : t * Complex.I = W.η)
    (hg : W.s W.η = Complex.I * M.g) {n : ℕ} {U : Set (Fin n → ℂ)}
    (H : FusionData ϕ t z (fun _ => 1) (fun _ => 0) U (colT hW hw z n) (redT n (colT hW hw z n)))
    {logΛ : (Fin n → ℂ) → ℂ} {r : ℝ} {l h : (Fin n → ℂ) → (ℕ × X) →ᵇ ℂ} {e : Fin n → ℂ → (ℕ × X) →ᵇ ℂ} {ρ : Fin n → ℂ → ℂ}
    (F : Family M z (fun _ : Fin n => 1) (fun _ => 0) logΛ r l h e ρ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) (p : X)
    (hF : ∀ lam ∈ ball (0 : Fin n → ℂ) r,
      l lam (j, p) = dl ϕ (t * Complex.I) (fun _ => 1) (fun _ => 0) z (redT n (colT hW hw z n)) j lam x) :
    ∃ G : (Fin n → ℂ) → ℂ, Eqv n G (fun β => expC M z j p (∑ i, β i)) ∧ ∀ᶠ β in 𝓝 0,
      G β * ((thermal hW hw z n).q 1 (x + ((j+1:ℕ):ℂ) * W.η) β * (thermal hW hw z n).q 1 (x - ((j+1:ℕ):ℂ) * W.η) β) =
        (thermal hW hw z n).q j x β * (thermal hW hw z n).q (j+2) x β := by
  refine ⟨_, eqv_exp F j p, ?_⟩
  have hc : Tendsto (fun β : Fin n → ℂ => fun i => 2 * Complex.I * M.g * β i) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
  have q : ∀ (D : ℕ) (y : ℂ) (β : Fin n → ℂ),
      colT hW hw z n D (fun i => 2 * Complex.I * M.g * β i) y = (thermal hW hw z n).q D y β := fun D y β => by
    rw [← colT_beta hW hw]
    congr 1
    funext i
    rw [hg]; ring
  filter_upwards [hc.eventually (ball_mem_nhds 0 F.pos), hc.eventually H.nhds,
    hc.eventually (smallLam ht hs fun _ => 1)] with β h1 h2 h3
  have h4 := column_row H hd hz ht h2 h3 hj x
  rw [← hF _ h1, hη, q, q, q, q] at h4
  exact h4

/-- **The first identity of (6.11) from the rows of the columns with n ≥ 1 temperature pairs**, for all real b. -/
theorem row_core (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t) (hW : Physical W)
    (hw : W.s W.η ≠ 0) (M : Model X μ) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) {ξ : ℂ} (p : X)
    (g1 : Good W 1 (ξ + ((j+1:ℕ):ℂ) * W.η)) (g2 : Good W 1 (ξ - ((j+1:ℕ):ℂ) * W.η)) (g3 : Good W j ξ) (g4 : Good W (j+2) ξ)
    (h : ∀ n, 1 ≤ n → ∃ G : (Fin n → ℂ) → ℂ, Eqv n G (fun β => expC M z j p (∑ i, β i)) ∧ ∀ᶠ β in 𝓝 0,
      G β * ((thermal hW hw z n).q 1 (ξ + ((j+1:ℕ):ℂ) * W.η) β * (thermal hW hw z n).q 1 (ξ - ((j+1:ℕ):ℂ) * W.η) β) =
        (thermal hW hw z n).q j ξ β * (thermal hW hw z n).q (j+2) ξ β) (b : ℝ) :
    ((Real.exp (M.l z b j p) : ℝ) : ℂ) = Z W z b j ξ * Z W z b (j+2) ξ /
      (Z W z b 1 (ξ + ((j+1:ℕ):ℂ) * W.η) * Z W z b 1 (ξ - ((j+1:ℕ):ℂ) * W.η)) := by
  have hj2 : 1 ≤ j + 2 := by omega
  obtain ⟨H1, a1, b1, c1⟩ := extension hW hw z le_rfl g1
  obtain ⟨H2, a2, b2, c2⟩ := extension hW hw z le_rfl g2
  obtain ⟨H3, a3, b3, c3⟩ := extension hW hw z hj g3
  obtain ⟨H4, a4, b4, c4⟩ := extension hW hw z hj2 g4
  -- all derivatives at b = 0 agree
  have key : ∀ n, iteratedDeriv n (fun c : ℂ => expC M z j p c * (H1 c * H2 c) - H3 c * H4 c) 0 = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have v : ∀ {H : ℂ → ℂ} {d : ℕ} {y : ℂ}, 1 ≤ d → (fun t : ℝ => H t) =ᶠ[𝓝 0] (fun b => Z W z b d y) →
          H 0 = (TBA.chi z d : ℝ) := by
        intro H d y hd h
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        have h1 := h.self_of_nhds
        beta_reduce at h1
        rw [Complex.ofReal_zero, Z_atZero, trace_eq] at h1
        exact h1
      rw [iteratedDeriv_zero, expC_zero, v le_rfl b1, v le_rfl b2, v hj b3, v hj2 b4, lref,
        Real.exp_log (mul_pos (chi_pos z hj) (chi_pos z hj2)), chi_one]
      push_cast; ring
    · obtain ⟨G, N0, hG⟩ := h n hn
      have M1 := N0.mul ((c1 n).mul (c2 n))
      have M2 := (c3 n).mul (c4 n)
      have h8 : gFactor W 1 (ξ + ((j+1:ℕ):ℂ) * W.η) * gFactor W 1 (ξ - ((j+1:ℕ):ℂ) * W.η) =
        gFactor W j ξ * gFactor W (j+2) ξ := factor_eq W j 1 ξ
      have h9 := congrArg (fun c => (c^n)⁻¹) h8
      simp only [mul_pow, mul_inv] at h9
      have N : Null n fun β : Fin n → ℂ => (fun c : ℂ => expC M z j p c * (H1 c * H2 c) - H3 c * H4 c) (∑ i, β i) := by
        refine (M2.1.sub M1.1).congr ?_
        filter_upwards [hG] with β h6
        linear_combination -cancel_alg h6 h9
      exact (mixed_sum _).symm.trans N.mixed
  -- both sides are real analytic in b
  have hE : AnalyticAt ℂ (fun c : ℂ => expC M z j p c * (H1 c * H2 c) - H3 c * H4 c) 0 :=
    ((expC_analytic M z j p).mul (a1.mul a2)).sub (a3.mul a4)
  have hl : AnalyticOnNhd ℝ (fun t => ((Real.exp (M.l z t j p) : ℝ) : ℂ)) univ := fun t _ => by
    have h1 : AnalyticAt ℝ (fun t => M.l z t j p) t :=
      analyticAt_const.add (((evalCLM ℝ (β := ℝ) (j, p)).analyticAt _).comp (M.analytic_u z t (mem_univ _)))
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_rexp.comp h1)
  let Φ : ℝ → ℂ := fun t => ((Real.exp (M.l z t j p) : ℝ) : ℂ) *
    (Z W z t 1 (ξ + ((j+1:ℕ):ℂ) * W.η) * Z W z t 1 (ξ - ((j+1:ℕ):ℂ) * W.η)) - Z W z t j ξ * Z W z t (j+2) ξ
  have hA : AnalyticOnNhd ℝ Φ univ := (hl.mul ((analytic_Z hp hw z le_rfl g1).mul (analytic_Z hp hw z le_rfl g2))).sub
    ((analytic_Z hp hw z hj g3).mul (analytic_Z hp hw z hj2 g4))
  have hΦ : (fun t : ℝ => (fun c : ℂ => expC M z j p c * (H1 c * H2 c) - H3 c * H4 c) (t:ℂ)) =ᶠ[𝓝 0] Φ := by
    filter_upwards [b1, b2, b3, b4] with t e1 e2 e3 e4
    rw [e1, e2, e3, e4, expC_real]
  have h0 : Φ = fun _ => 0 := TBA.eq_of_taylor hA analyticOnNhd_const fun n => by
    rw [← hΦ.iteratedDeriv_eq n, Distinct.ColumnTrace.Charge.Grid.restrict_jet hE, key]
    simp
  rw [eq_div_iff]
  · exact sub_eq_zero.1 (congrFun h0 b)
  · rw [one_site hp hw z b g1, one_site hp hw z b g2]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The factors g_d of (6.11) do not vanish at real x. -/
theorem goods {ϕ : ℂ → ℂ} {t : ℝ} (hϕ : Distinct.phi W = ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t)
    (hη : t * Complex.I = W.η) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : Good W 1 (x + ((j+1:ℕ):ℂ) * W.η) ∧
      Good W 1 (x - ((j+1:ℕ):ℂ) * W.η) ∧ Good W j x ∧ Good W (j+2) x := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h : ∀ r : ℝ, r ≠ 0 → ϕ (-x + r * W.η) ≠ 0 := fun r hr => hz _ (by
    rw [← hη]; simpa using ⟨hr, ht.ne'⟩)
  have h1 := h j hj'.ne'
  have h2 := h (-j) (neg_ne_zero.2 hj'.ne')
  have h3 := h (j+2) (by positivity)
  have h4 := h (-(j+2)) (neg_ne_zero.2 (by positivity))
  push_cast at h1 h2 h3 h4
  unfold Distinct.Good
  rw [hϕ]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · convert h2 using 2; ring
  · convert h4 using 2; ring
  · convert h3 using 2; ring
  · convert h1 using 2; ring
  · convert h1 using 2
  · convert h2 using 2; ring
  · convert h3 using 2
  · convert h4 using 2; ring

end Core

/-- **(6.11) at Δ = 1** with u = j, v = 1, φ_u = 0, σ_j = 1 and g = 1 (13c_distinct.tex:110-119): for all j ≥ 1, all real b, z and
x, with the solutions l of (4.2) and T of (4.3) and the functions Z_d of (6.7) at Δ = 1. -/
theorem row_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((Real.exp (l z b j x) : ℝ) : ℂ) = Z Q.rational z b j x * Z Q.rational z b (j+2) x /
        (Z Q.rational z b 1 (x + (j+1) * Complex.I) * Z Q.rational z b 1 (x - (j+1) * Complex.I)) ∧
      HasDerivAt (fun b => l z b j x) (4 * π * T z b j x) b := by
  obtain ⟨hs, -, hg⟩ := line_kernels
  rw [← hs, ← hg] at hl
  rw [← hs] at hT
  have e : ∀ b, l z b j x = lineModel.l z b j x := fun b => (lineModel.solution_eq (hl z b) (hT z b) hj x).1
  have eη : ((1:ℝ):ℂ) * Complex.I = Q.rational.η := by rw [Complex.ofReal_one, one_mul]; rfl
  constructor
  · obtain ⟨g1, g2, g3, g4⟩ := goods (W := Q.rational) (ϕ := phiR) rfl phiR_im one_pos eη hj x
    have h := row_core (.inl rfl) Physical.linear Complex.I_ne_zero lineModel z hj x g1 g2 g3 g4 (fun n hn => ?_) b
    · rw [← e] at h
      simp only [Nat.cast_add, Nat.cast_one] at h
      exact h
    · obtain ⟨ρ, Hc⟩ := chainData_isotropic z hn
      obtain ⟨U, -, H, hA⟩ := fusionData_isotropic one_pos Hc
      obtain ⟨r, l', h', e', ρ', F, hF⟩ := family_isotropic (fun _ => le_rfl) H hA
      refine column_eqv Physical.linear Complex.I_ne_zero one_pos phiR_diff phiR_im (small_R one_pos) eη
        (by rw [hg, Complex.ofReal_one, mul_one]; rfl) H F hj x x fun lam hlam => ?_
      rw [Complex.ofReal_one, one_mul]
      exact hF lam hlam j hj x
  · have h := lineModel.hasDerivAt_l z b j x
    rw [hg, mul_one, ← (lineModel.solution_eq (hl z b) (hT z b) hj x).2] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall e)

/-- **(6.11) for Δ > 1** with u = j, v = 1, φ_u = 0, σ_j = 1, η = it, t = arcosh Δ and g = sinh t (13c_distinct.tex:110-119): for
all j ≥ 1, all real b, z and x, with the solutions l of (4.2) and T of (4.3) on the circle and the functions Z_d of (6.7). -/
theorem row_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((Real.exp (l z b j x) : ℝ) : ℂ) =
        Z (Q.trigonometric (Real.arcosh Δ)) z b j x * Z (Q.trigonometric (Real.arcosh Δ)) z b (j+2) x /
          (Z (Q.trigonometric (Real.arcosh Δ)) z b 1 (x + (j+1) * (Complex.I * Real.arcosh Δ)) *
            Z (Q.trigonometric (Real.arcosh Δ)) z b 1 (x - (j+1) * (Complex.I * Real.arcosh Δ))) ∧
      HasDerivAt (fun b => l z b j x) (4 * π * Real.sinh (Real.arcosh Δ) * T z b j x) b := by
  have ht := Real.arcosh_pos hΔ
  have hs : ∀ b, _ := fun b => (circleModel Δ hΔ).solution_eq (hl z b) (hT z b) hj x
  have eη : (Real.arcosh Δ : ℂ) * Complex.I = (Q.trigonometric (Real.arcosh Δ)).η := mul_comm _ _
  constructor
  · obtain ⟨g1, g2, g3, g4⟩ := goods (W := Q.trigonometric (Real.arcosh Δ)) (ϕ := phiT) rfl phiT_im ht eη hj x
    have h := row_core (.inr (.inl ⟨_, rfl⟩)) (Physical.sin _) (trig_ne ht) (circleModel Δ hΔ) z hj (x : Circ) g1 g2 g3 g4
      (fun n hn => ?_) b
    · rw [← (hs b).1] at h
      simp only [Nat.cast_add, Nat.cast_one] at h
      exact h
    · obtain ⟨ρ, Hc, hper⟩ := chainData_easyAxis ht z hn
      obtain ⟨U, -, H, hA⟩ := fusionData_easyAxis ht Hc fun lam _ D _ y => hper lam D y
      obtain ⟨r, l', h', e', ρ', F, hF⟩ := family_easyAxis hΔ (fun _ => le_rfl) H (fun lam _ D _ y => hper lam D y) hA
      exact column_eqv (Physical.sin _) (trig_ne ht) ht phiT_diff phiT_im (small_T ht) eη (sη_circle _) H F hj x (x : Circ)
        fun lam hlam => hF lam hlam j hj x
  · have h := (circleModel Δ hΔ).hasDerivAt_l z b j x
    rw [← (hs b).2] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun b => (hs b).1)

#print axioms column_row
#print axioms eqv_exp
#print axioms row_isotropic
#print axioms row_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

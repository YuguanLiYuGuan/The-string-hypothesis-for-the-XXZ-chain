import AnnalsGibbs.ClaudeTBATayA
import AnnalsGibbs.ClaudeTBAElimA

/-!
The relations (4.12) of a finite family of pairs as relations between holomorphic functions of the displacements
(07_thermal.tex:14-56), for Δ = 1 and Δ > 1.

`Column.elimination_isotropic` and `Column.elimination_easyAxis` give (4.12) for each small displacement λ = (λ_ν), each row and
each rapidity.  Here the logarithmic differences δl(λ), δh(λ) are elements of the space 𝓑 of bounded continuous complex functions
on ℕ × X, with zero in row 0.  They are holomorphic in λ near 0 in the uniform norm, if the reduced eigenvalues are holomorphic
in λ at every point (07_thermal.tex:28-33).  With the bounded operator 𝒦 of 𝓑, the relations are δh = h(l⁰ + δl) - h(l⁰),
δl = 𝒦δh + Σ_ν e_ν(λ_ν) and log Λ = log(2 cosh(z/2)) + (s * δh_1)(0) + Σ_ν ρ_ν(λ_ν), where the source of each pair depends on the
displacement of this pair only and has the derivative of (4.13) at λ_ν = 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-! ### The operator 𝒦 on bounded continuous complex functions -/

section Operator
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The operator 𝒦 of Section 4.1 on the bounded continuous complex functions of row and rapidity. -/
def HalfKernel.op (S : HalfKernel X μ) : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ((ℕ × X) →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => .ofNormedAddCommGroup (fun ω => ∫ p, f p ∂S.walk ω) (S.walk_feller (Table.bm_of_cbcf f)) ‖f‖
        (norm_kernel_le (norm_nonneg _) f.norm_coe_le_norm)
      map_add' := fun f g => by
        ext ω; exact integral_add ((Table.bm_of_cbcf f).integrable _) ((Table.bm_of_cbcf g).integrable _)
      map_smul' := fun c f => by ext ω; exact integral_const_mul c _ } 1 fun f => by
        rw [one_mul]
        exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _)
          (norm_kernel_le (norm_nonneg _) f.norm_coe_le_norm)

theorem HalfKernel.op_apply (S : HalfKernel X μ) (f : (ℕ × X) →ᵇ ℂ) (ω : ℕ × X) : S.op f ω = ∫ p, f p ∂S.walk ω := rfl

theorem HalfKernel.op_zero_row (S : HalfKernel X μ) (f : (ℕ × X) →ᵇ ℂ) (x : X) : S.op f (0, x) = 0 :=
  S.integral_walk_zero x

/-- In the rows j ≥ 1 this is the operator 𝒦 of the paper. -/
theorem HalfKernel.op_row (S : HalfKernel X μ) (f : (ℕ × X) →ᵇ ℂ) {h : ℕ → X → ℂ} (hf : ∀ i, 1 ≤ i → ∀ y, f (i, y) = h i y)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : S.op f (j, x) = Column.KOpC μ S.s h j x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [S.op_apply, Column.KOpC_eq]
  have hb := Table.bm_of_cbcf f
  cases n with
  | zero =>
    rw [S.integral_walk_one hb.meas]
    simp only [zero_add, ite_true, hf 2 (by omega)]
  | succ n =>
    have e : ¬ (n + 1 + 1 = 1) := by omega
    rw [S.integral_walk_succ_bm hb]
    simp only [e, ite_false, Nat.add_sub_cancel, hf (n+1) (by omega), hf (n+3) (by omega)]
    have h1 := HalfKernel.bm_row hb (n+1)
    have h3 := HalfKernel.bm_row hb (n+3)
    simp only [hf (n+1) (by omega), hf (n+3) (by omega)] at h1 h3
    exact (integral_add ((HalfKernel.bm_sub_left h1 x).integrable _) ((HalfKernel.bm_sub_left h3 x).integrable _)).symm

/-- f ↦ (s * f_j)(x) on the bounded continuous complex functions of row and rapidity. -/
def HalfKernel.evalC (S : HalfKernel X μ) (j : ℕ) (x : X) : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => S.cv (fun y => f (j, y)) x
      map_add' := fun f g => integral_add
        ((HalfKernel.bm_sub_left (HalfKernel.bm_row (Table.bm_of_cbcf f) j) x).integrable _)
        ((HalfKernel.bm_sub_left (HalfKernel.bm_row (Table.bm_of_cbcf g) j) x).integrable _)
      map_smul' := fun c f => integral_const_mul c _ } (1/2) fun f => by
        have h := norm_integral_le_of_norm_le_const (μ := S.ν) (f := fun y => f (j, x - y)) (C := ‖f‖)
          (Eventually.of_forall fun y => f.norm_coe_le_norm _)
        rw [S.ν_real] at h
        rw [mul_comm]
        exact h

theorem HalfKernel.evalC_apply (S : HalfKernel X μ) (j : ℕ) (x : X) (f : (ℕ × X) →ᵇ ℂ) :
    S.evalC j x f = S.cv (fun y => f (j, y)) x := rfl

/-- s is even, so (s * f(c - ·))(0) = (s * f)(c). -/
theorem HalfKernel.cv_reflect (S : HalfKernel X μ) (f : X → ℂ) (c : X) : S.cv (fun y => f (c - y)) 0 = S.cv f c := by
  rw [S.cv_eq, S.cv_eq, ← integral_neg_eq_self (fun y => S.s y • f (c - y)) μ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [S.even, zero_sub]

/-- The rows j ≥ 1 of φ are continuous and bounded by C. -/
def RowBd (φ : ℕ → X → ℂ) (C : ℝ) : Prop := ∀ j, 1 ≤ j → Continuous (φ j) ∧ ∀ x, ‖φ j x‖ ≤ C

/-- The rows j ≥ 1 of φ, extended by zero to row 0, as a bounded continuous function; zero if the rows are not continuous with a
common bound. -/
def rowsB (φ : ℕ → X → ℂ) : (ℕ × X) →ᵇ ℂ := Taylor.toB fun p => if p.1 = 0 then 0 else φ p.1 p.2

theorem RowBd.le {φ : ℕ → X → ℂ} {C : ℝ} (hφ : RowBd φ C) (h0 : 0 ≤ C) (p : ℕ × X) :
    ‖if p.1 = 0 then 0 else φ p.1 p.2‖ ≤ C := by
  split_ifs with hn
  · rwa [norm_zero]
  · exact (hφ _ (by omega)).2 _

theorem RowBd.cont {φ : ℕ → X → ℂ} {C : ℝ} (hφ : RowBd φ C) :
    Continuous fun p : ℕ × X => if p.1 = 0 then 0 else φ p.1 p.2 := by
  rw [continuous_prod_of_discrete_left]
  intro n
  change Continuous fun y => if n = 0 then 0 else φ n y
  split_ifs with hn
  · exact continuous_const
  · exact (hφ n (by omega)).1

theorem rowsB_apply {φ : ℕ → X → ℂ} {C : ℝ} (hφ : RowBd φ C) (h0 : 0 ≤ C) (p : ℕ × X) :
    rowsB φ p = if p.1 = 0 then 0 else φ p.1 p.2 :=
  Taylor.toB_apply hφ.cont (hφ.le h0) p

theorem rowsB_row {φ : ℕ → X → ℂ} {C : ℝ} (hφ : RowBd φ C) (h0 : 0 ≤ C) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    rowsB φ (j, x) = φ j x := by
  rw [rowsB_apply hφ h0, ite_eq_right (by change ¬ j = 0; omega)]

theorem rowsB_zero_row (φ : ℕ → X → ℂ) (x : X) : rowsB φ (0, x) = 0 := by
  unfold rowsB Taylor.toB
  split_ifs
  · change (if (0:ℕ) = 0 then (0:ℂ) else φ 0 x) = 0
    exact ite_eq_left rfl
  · rfl

theorem rowsB_zero {φ : ℕ → X → ℂ} (h : ∀ j x, φ j x = 0) : rowsB φ = 0 := by
  have e : φ = fun _ _ => 0 := funext fun j => funext fun x => h j x
  ext ⟨j, x⟩
  rw [e, rowsB_apply (C := 0) (fun j _ => ⟨continuous_const, fun x => norm_zero.le⟩) le_rfl, ite_self]
  rfl

theorem rowsB_norm {φ : ℕ → X → ℂ} {C : ℝ} (hφ : RowBd φ C) (h0 : 0 ≤ C) : ‖rowsB φ‖ ≤ C := Taylor.norm_toB_le h0 (hφ.le h0)

end Operator

namespace Column
open Raw

section Family
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {ι : Type*} [Fintype ι]

/-- The relations (4.12) of one finite family of pairs ν of dimension k_ν + 1 and centre c_ν, as relations between functions of
the displacements λ, ‖λ‖ < r, with values in the bounded continuous functions of row and rapidity (row 0 is zero): δl and δh are
holomorphic, δh = h(l⁰ + δl) - h(l⁰), δl = 𝒦δh + Σ_ν e_ν(λ_ν) and log Λ = log(2 cosh(z/2)) + (s * δh_1)(0) + Σ_ν ρ_ν(λ_ν), where
e_ν = B - 𝒦R and ρ_ν = -(s * R_1)(0) are the terms of the pair ν.  Each depends on one displacement only, and the derivatives at
λ_ν = 0 are e_ν' = -2πi 1_{j=k_ν} s(c_ν - ·) and ρ_ν' = iπ (s * (a_{k_ν} - a_{k_ν+2}))(c_ν) by (4.13). -/
structure Family (M : Model X μ) (z : ℝ) (k : ι → ℕ) (c : ι → X) (logΛ : (ι → ℂ) → ℂ) (r : ℝ)
    (l h : (ι → ℂ) → (ℕ × X) →ᵇ ℂ) (e : ι → ℂ → (ℕ × X) →ᵇ ℂ) (ρ : ι → ℂ → ℂ) : Prop where
  pos : 0 < r
  l_hol : DifferentiableOn ℂ l (ball 0 r)
  h_hol : DifferentiableOn ℂ h (ball 0 r)
  l_le : ∀ lam ∈ ball 0 r, ‖l lam‖ ≤ 1
  h_le : ∀ lam ∈ ball 0 r, ‖h lam‖ ≤ 5/2
  l_row : ∀ lam x, l lam (0, x) = 0
  l_zero : l 0 = 0
  h_eq : ∀ lam ∈ ball 0 r, ∀ p, h lam p = csoft (Model.lΩ z p + l lam p) - csoft (Model.lΩ z p)
  elim : ∀ lam ∈ ball 0 r, l lam = M.S.op (h lam) + ∑ ν, e ν (lam ν)
  value : ∀ lam ∈ ball 0 r, logΛ lam = Real.log (2 * Real.cosh (z/2)) + (M.S.evalC 1 0 (h lam) + ∑ ν, ρ ν (lam ν))
  e_zero : ∀ ν, e ν 0 = 0
  e_diff : ∀ ν, DifferentiableAt ℂ (e ν) 0
  e_deriv : ∀ ν p, deriv (e ν) 0 p = if p.1 = k ν then -(2 * π * Complex.I * (M.S.s (c ν - p.2) : ℝ)) else 0
  ρ_zero : ∀ ν, ρ ν 0 = 0
  ρ_deriv : ∀ ν, HasDerivAt (ρ ν) (π * Complex.I * (M.S.cv (fun y => M.a (k ν) y - M.a (k ν + 2) y) (c ν) : ℝ)) 0

/-- Holomorphy on an open set in the uniform norm from holomorphy at every point and a common bound. -/
theorem sup_hol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : Type*} [TopologicalSpace α] {F : E → α →ᵇ ℂ} {U : Set E}
    (hU : IsOpen U) {M : ℝ} (hM : ∀ v ∈ U, ‖F v‖ ≤ M) (hf : ∀ a, DifferentiableOn ℂ (fun v => F v a) U) :
    DifferentiableOn ℂ F U := by
  intro v hv
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU v hv
  exact (Taylor.differentiableAt_sup hr (fun w hw => hM w (h hw)) fun a => (hf a).mono h).differentiableWithinAt

/-- A family of functions of one displacement: continuous, bounded, differentiable at every point of row and rapidity. -/
def Good (f : ℕ → ℂ → X → ℂ) : Prop :=
  ∀ᶠ τ in 𝓝 (0:ℂ), RowBd (fun j => f j τ) 1 ∧ ∀ j, 1 ≤ j → ∀ x, DifferentiableAt ℂ (fun τ => f j τ x) τ

theorem Good.deriv {f : ℕ → ℂ → X → ℂ} (hf : Good f) : DifferentiableAt ℂ (fun τ => rowsB fun j => f j τ) 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hf
  refine differentiableAt_uniform hr (M := 1) (fun τ hτ => rowsB_norm (h τ hτ).1 zero_le_one) fun p => ?_
  obtain ⟨j, x⟩ := p
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [rowsB_zero_row]; exact differentiableOn_const _
  · intro τ hτ
    refine (((h τ hτ).2 j hj x).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hτ] with σ hσ using rowsB_row (h σ hσ).1 zero_le_one hj x

theorem Good.deriv_row {f : ℕ → ℂ → X → ℂ} (hf : Good f) {j : ℕ} (hj : 1 ≤ j) (x : X) {a : ℂ}
    (ha : HasDerivAt (fun τ => f j τ x) a 0) : _root_.deriv (fun τ => rowsB fun j => f j τ) 0 (j, x) = a := by
  have h1 := hasDerivAt_eval hf.deriv.hasDerivAt (j, x)
  refine h1.unique (ha.congr_of_eventuallyEq ?_)
  filter_upwards [hf] with τ hτ using rowsB_row hτ.1 zero_le_one hj x

theorem Good.deriv_zero {f : ℕ → ℂ → X → ℂ} (hf : Good f) (x : X) :
    _root_.deriv (fun τ => rowsB fun j => f j τ) 0 (0, x) = 0 := by
  have h1 := hasDerivAt_eval hf.deriv.hasDerivAt (0, x)
  refine h1.unique ?_
  simp only [rowsB_zero_row]
  exact hasDerivAt_const _ _

/-- A finite family of pairs from the relations at every point: the rows are continuous and bounded, and they depend
holomorphically on the displacements at every point of row and rapidity. -/
theorem Family.of_rows (M : Model X μ) {z : ℝ} {k : ι → ℕ} (hk : ∀ ν, 1 ≤ k ν) {c : ι → X} {logΛ : (ι → ℂ) → ℂ}
    {l h : ℕ → (ι → ℂ) → X → ℂ} {R B : ι → ℕ → ℂ → X → ℂ}
    (hl : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), RowBd (fun j => l j lam) (5/2) ∧
      ∀ j, 1 ≤ j → ∀ x, DifferentiableAt ℂ (fun lam => l j lam x) lam)
    (l0 : ∀ j, 1 ≤ j → ∀ x, l j 0 x = 0)
    (hh : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), RowBd (fun j => h j lam) (5/2) ∧
      ∀ j, 1 ≤ j → ∀ x, h j lam x = csoft (lref z j + l j lam x) - csoft (lref z j))
    (hR : ∀ ν, Good (R ν)) (hB : ∀ ν, Good (B ν)) (R0 : ∀ ν j x, R ν j 0 x = 0) (B0 : ∀ ν j x, B ν j 0 x = 0)
    (R' : ∀ ν j, 1 ≤ j → ∀ x, HasDerivAt (fun τ => R ν j τ x) (Complex.I * π * (M.srcR (k ν) j (c ν - x) : ℝ)) 0)
    (B' : ∀ ν j, 1 ≤ j → ∀ x, HasDerivAt (fun τ => B ν j τ x) (Complex.I * π * (M.srcB (k ν) j (c ν - x) : ℝ)) 0)
    (elim : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ j, 1 ≤ j → ∀ x, l j lam x = KOpC μ M.S.s (fun i => h i lam) j x +
      ∑ ν, B ν j (lam ν) x - KOpC μ M.S.s (fun i y => ∑ ν, R ν i (lam ν) y) j x)
    (value : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), logΛ lam = Real.log (2 * Real.cosh (z/2)) +
      M.S.cv (fun y => h 1 lam y - ∑ ν, R ν 1 (lam ν) y) 0) {P : (ι → ℂ) → Prop} (hP : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), P lam) :
    ∃ r l' h' e ρ, Family M z k c logΛ r l' h' e ρ ∧
      ∀ lam ∈ ball 0 r, P lam ∧ ∀ j, 1 ≤ j → ∀ x, l' lam (j, x) = l j lam x := by
  have hπ := Real.pi_gt_three
  -- all conditions on one ball
  have hR1 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ ν, RowBd (fun j => R ν j (lam ν)) 1 :=
    eventually_all.2 fun ν => ((continuous_apply ν).tendsto' (0 : ι → ℂ) 0 rfl).eventually ((hR ν).mono fun _ h => h.1)
  have hB1 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ ν, RowBd (fun j => B ν j (lam ν)) 1 :=
    eventually_all.2 fun ν => ((continuous_apply ν).tendsto' (0 : ι → ℂ) 0 rfl).eventually ((hB ν).mono fun _ h => h.1)
  obtain ⟨r₁, hr₁, H1⟩ := Metric.eventually_nhds_iff_ball.1 (hl.and (hh.and (hR1.and (hB1.and (elim.and value)))))
  set L : (ι → ℂ) → (ℕ × X) →ᵇ ℂ := fun lam => rowsB fun j => l j lam with hL
  set H : (ι → ℂ) → (ℕ × X) →ᵇ ℂ := fun lam => rowsB fun j => h j lam with hH
  have L_row : ∀ lam ∈ ball (0 : ι → ℂ) r₁, ∀ j, 1 ≤ j → ∀ x, L lam (j, x) = l j lam x := fun lam hlam j hj x =>
    rowsB_row (H1 lam hlam).1.1 (by norm_num) hj x
  have H_row : ∀ lam ∈ ball (0 : ι → ℂ) r₁, ∀ j, 1 ≤ j → ∀ x, H lam (j, x) = h j lam x := fun lam hlam j hj x =>
    rowsB_row (H1 lam hlam).2.1.1 (by norm_num) hj x
  have L_hol : DifferentiableOn ℂ L (ball 0 r₁) := by
    refine sup_hol isOpen_ball (M := 5/2) (fun lam hlam => rowsB_norm (H1 lam hlam).1.1 (by norm_num)) fun p => ?_
    obtain ⟨j, x⟩ := p
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [hL, rowsB_zero_row]; exact differentiableOn_const _
    · intro lam hlam
      refine (((H1 lam hlam).1.2 j hj x).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds hlam] with lam' h' using L_row lam' h' j hj x
  have L_zero : L 0 = 0 := by
    ext ⟨j, x⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact rowsB_zero_row _ x
    · rw [L_row 0 (mem_ball_self hr₁) j hj x, l0 j hj x]; rfl
  have L_small : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ‖L lam‖ ≤ 1 := by
    have h1 : ContinuousAt (fun lam => ‖L lam‖) 0 := ((L_hol.differentiableAt (ball_mem_nhds _ hr₁)).continuousAt).norm
    refine (h1.eventually_lt (continuousAt_const (y := (1:ℝ))) ?_).mono fun _ h => h.le
    rw [L_zero, norm_zero]; exact one_pos
  obtain ⟨r, hr, H2⟩ := Metric.eventually_nhds_iff_ball.1 (L_small.and (hP.and (ball_mem_nhds (0 : ι → ℂ) hr₁)))
  have hsub : ∀ lam ∈ ball (0 : ι → ℂ) r, lam ∈ ball (0 : ι → ℂ) r₁ := fun lam hlam => (H2 lam hlam).2.2
  have strip1 : ∀ lam ∈ ball (0 : ι → ℂ) r, ∀ j x, (lref z j : ℂ) + L lam (j, x) ∈ strip := fun lam hlam j x => by
    have h1 := ((L lam).norm_coe_le_norm (j, x)).trans (H2 lam hlam).1
    have h2 : |((lref z j : ℂ) + L lam (j, x)).im| ≤ 1 := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact (Complex.abs_im_le_norm _).trans h1
    exact h2.trans (by linarith)
  have H_hol : DifferentiableOn ℂ H (ball 0 r) := by
    refine sup_hol isOpen_ball (M := 5/2)
      (fun lam hlam => rowsB_norm (H1 lam (hsub lam hlam)).2.1.1 (by norm_num)) fun p => ?_
    obtain ⟨j, x⟩ := p
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [hH, rowsB_zero_row]; exact differentiableOn_const _
    · intro lam hlam
      have h1 : DifferentiableAt ℂ (fun lam => csoft (lref z j + L lam (j, x)) - csoft (lref z j)) lam := by
        refine DifferentiableAt.sub_const ?_ _
        refine DifferentiableAt.comp (g := csoft) lam (hasDerivAt_csoft (strip1 lam hlam j x)).differentiableAt ?_
        exact (((BoundedContinuousFunction.evalCLM ℂ (j, x) : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ℂ).differentiableAt).comp lam
          (L_hol.differentiableAt (isOpen_ball.mem_nhds (hsub lam hlam)))).const_add _
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds hlam] with lam' h'
      rw [H_row lam' (hsub lam' h') j hj x, L_row lam' (hsub lam' h') j hj x, (H1 lam' (hsub lam' h')).2.1.2 j hj x]
  have hsum : ∀ {F : ι → ℕ → ℂ → X → ℂ} {lam : ι → ℂ}, (∀ ν, RowBd (fun j => F ν j (lam ν)) 1) → ∀ j, 1 ≤ j → ∀ x,
      (∑ ν, rowsB fun j => F ν j (lam ν)) (j, x) = ∑ ν, F ν j (lam ν) x := fun hF j hj x => by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ν _ => rowsB_row (hF ν) zero_le_one hj x
  refine ⟨r, L, H, fun ν τ => (rowsB fun j => B ν j τ) - M.S.op (rowsB fun j => R ν j τ),
    fun ν τ => -M.S.evalC 1 0 (rowsB fun j => R ν j τ), ⟨hr, L_hol.mono fun lam h => hsub lam h, H_hol, fun lam h => (H2 lam h).1,
      fun lam h => rowsB_norm (H1 lam (hsub lam h)).2.1.1 (by norm_num), fun lam x => rowsB_zero_row _ x,
      L_zero, fun lam hlam p => ?_, fun lam hlam => ?_, fun lam hlam => ?_, fun ν => ?_,
      fun ν => ?_, fun ν p => ?_, fun ν => ?_, fun ν => ?_⟩,
    fun lam hlam => ⟨(H2 lam hlam).2.1, fun j hj x => L_row lam (hsub lam hlam) j hj x⟩⟩
  · obtain ⟨j, x⟩ := p
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · change (rowsB _ : (ℕ × X) →ᵇ ℂ) (0, x) = csoft (_ + (rowsB _ : (ℕ × X) →ᵇ ℂ) (0, x)) - _
      rw [rowsB_zero_row, rowsB_zero_row, add_zero, sub_self]
    · have e0 : (Model.lΩ (X := X) z (j, x)) = lref z j := ite_eq_right (by change ¬ j = 0; omega)
      rw [e0, H_row lam (hsub lam hlam) j hj x, L_row lam (hsub lam hlam) j hj x, (H1 lam (hsub lam hlam)).2.1.2 j hj x]
  · obtain ⟨-, -, h3, h4, h5, -⟩ := H1 lam (hsub lam hlam)
    rw [Finset.sum_sub_distrib, ← map_sum]
    ext ⟨j, x⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [rowsB_zero_row, add_apply, M.S.op_zero_row, zero_add, sub_apply, M.S.op_zero_row, sub_zero,
        FunLike.coe_sum, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun ν _ => rowsB_zero_row _ x).symm
    · rw [L_row lam (hsub lam hlam) j hj x, h5 j hj x, add_apply, sub_apply, hsum h4 j hj x,
        M.S.op_row _ (fun i hi y => H_row lam (hsub lam hlam) i hi y) hj, M.S.op_row _ (fun i hi y => hsum h3 i hi y) hj]
      ring
  · obtain ⟨-, -, h3, -, -, h6⟩ := H1 lam (hsub lam hlam)
    rw [h6, Finset.sum_neg_distrib, ← map_sum, ← sub_eq_add_neg, ← map_sub, M.S.evalC_apply]
    congr 2
    funext y
    rw [sub_apply, H_row lam (hsub lam hlam) 1 le_rfl y, hsum h3 1 le_rfl y]
  · beta_reduce
    rw [rowsB_zero (B0 ν), rowsB_zero (R0 ν), map_zero, sub_zero]
  · exact (hB ν).deriv.sub (M.S.op.differentiableAt.comp 0 (hR ν).deriv)
  · have h1 : HasDerivAt (fun τ => (rowsB fun j => B ν j τ) - M.S.op (rowsB fun j => R ν j τ))
        (_root_.deriv (fun τ => rowsB fun j => B ν j τ) 0 - M.S.op (_root_.deriv (fun τ => rowsB fun j => R ν j τ) 0)) 0 :=
      (hB ν).deriv.hasDerivAt.sub (M.S.op.hasFDerivAt.comp_hasDerivAt 0 (hR ν).deriv.hasDerivAt)
    rw [h1.deriv]
    obtain ⟨j, x⟩ := p
    rw [sub_apply]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [(hB ν).deriv_zero, M.S.op_zero_row, sub_zero, ite_eq_right (by change ¬ 0 = k ν; have := hk ν; omega)]
    · rw [(hB ν).deriv_row hj x (B' ν j hj x)]
      have h2 : M.S.op (_root_.deriv (fun τ => rowsB fun j => R ν j τ) 0) (j, x) =
          Complex.I * π * (KOp μ M.S.s (fun i y => M.srcR (k ν) i (c ν - y)) j x : ℝ) := by
        have hi0 : Complex.I * (π:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
        rw [← KOpC_ofReal, ← M.S.op_row ((Complex.I * π)⁻¹ • _root_.deriv (fun τ => rowsB fun j => R ν j τ) 0)
          (fun i hi y => ?_) hj, map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hi0]
        rw [smul_apply, (hR ν).deriv_row hi y (R' ν i hi y), smul_eq_mul, inv_mul_cancel_left₀ hi0]
      rw [h2, ← mul_sub, ← Complex.ofReal_sub, second_line M (hk ν) hj]
      change _ = if j = k ν then _ else _
      split_ifs
      · push_cast; ring
      · simp
  · beta_reduce
    rw [rowsB_zero (R0 ν), map_zero, neg_zero]
  · have h1 : HasDerivAt (fun τ => -M.S.evalC 1 0 (rowsB fun j => R ν j τ))
        (-M.S.evalC 1 0 (_root_.deriv (fun τ => rowsB fun j => R ν j τ) 0)) 0 :=
      ((M.S.evalC 1 0).hasFDerivAt.comp_hasDerivAt 0 (hR ν).deriv.hasDerivAt).neg
    refine h1.congr_deriv ?_
    rw [M.S.evalC_apply]
    have h2 : (fun y => (_root_.deriv (fun τ => rowsB fun j => R ν j τ) 0) (1, y)) =
        fun y => (fun y => Complex.I * π * (M.srcR (k ν) 1 y : ℝ)) (c ν - y) :=
      funext fun y => (hR ν).deriv_row le_rfl y (R' ν 1 le_rfl y)
    rw [h2, M.S.cv_reflect (fun y => Complex.I * π * (M.srcR (k ν) 1 y : ℝ)) (c ν)]
    have h3 : ∀ y, M.srcR (k ν) 1 y = -(M.a (k ν) y - M.a (k ν + 2) y) := fun y => by
      unfold Model.srcR
      have h4 := hk ν
      rw [max_eq_right h4, min_eq_left h4, show 1 + k ν + 1 = k ν + 2 by omega, show k ν - 1 + 1 = k ν by omega]
      ring
    unfold HalfKernel.cv
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [h3]; push_cast; ring

end Family

/-! ### The families of the finite chain -/

section Rows
variable {ι : Type*} [Fintype ι] {ϕ : ℂ → ℂ} {t : ℝ}

theorem SmallLam.BP_cont {k : ι → ℕ} {c : ι → ℝ} {lam : ι → ℂ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (hS : SmallLam ϕ t k lam)
    (ht : 0 < t) (hϕ : Continuous ϕ) (j : ℕ) : Continuous fun x : ℝ => BP ϕ (t * Complex.I) k c j lam x := by
  unfold BP
  refine continuous_finsetSum _ fun ν _ => ?_
  have hd : ∀ {l : ℂ}, |l.im| < 2 * t → Continuous fun x : ℝ => facB ϕ (t * Complex.I) j (k ν) ((c ν - x : ℝ) : ℂ) l := fun hl =>
    ((num_cont hϕ j (k ν) _).comp (by fun_prop)).mul
      (((fac_cont hϕ j (k ν) _).comp (by fun_prop)).inv₀ fun x => den_ne hz j (k ν) (c ν - x) hl)
  have h0 : ∀ x : ℝ, facB ϕ (t * Complex.I) j (k ν) ((c ν - x : ℝ) : ℂ) 0 ≠ 0 := fun x =>
    mul_ne_zero (num_ne hz j (k ν) (c ν - x) (by simpa using ht)) (inv_ne_zero (den_ne hz j (k ν) (c ν - x) (by simpa using ht)))
  have h := ((hd (hS.im ν)).div (hd (l := 0) (by simpa using ht)) h0).clog fun x => (hS.B ν j (c ν - x)).slit card_le
  refine h.congr fun x => ?_
  unfold Bj
  rw [← Complex.ofReal_sub]
  rfl

section Pair
variable (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t)
include hd hz ht

/-- R_j and B_j are holomorphic in the displacement as long as the logarithms are small. -/
theorem fac_hol (j k : ℕ) (x : ℝ) {τ : ℂ} (hτ : |τ.im| < 2 * t) :
    (facR ϕ (t * Complex.I) j k x τ / facR ϕ (t * Complex.I) j k x 0 ∈ Complex.slitPlane →
      DifferentiableAt ℂ (Rj ϕ (t * Complex.I) j k x) τ) ∧
    (facB ϕ (t * Complex.I) j k x τ / facB ϕ (t * Complex.I) j k x 0 ∈ Complex.slitPlane →
      DifferentiableAt ℂ (Bj ϕ (t * Complex.I) j k x) τ) := by
  have h1 : DifferentiableAt ℂ (fun τ => (den ϕ (t * Complex.I) j k x τ)⁻¹) τ := (den_diff hd j k x τ).inv (den_ne hz j k x hτ)
  exact ⟨fun h => (h1.div_const _).clog h, fun h => (((num_diff hd j k x τ).mul h1).div_const _).clog h⟩

/-- The terms R_j, B_j of one pair, for small displacements: continuous in the rapidity, at most one, holomorphic in the
displacement. -/
theorem pair_rows (hs : Small ϕ t) (k : ℕ) (c : ℝ) : ∀ᶠ τ in 𝓝 (0:ℂ), ∀ j,
    (Continuous (fun x : ℝ => Rj ϕ (t * Complex.I) j k (c - x) τ) ∧
      ∀ x : ℝ, ‖Rj ϕ (t * Complex.I) j k (c - x) τ‖ ≤ 1 ∧ DifferentiableAt ℂ (Rj ϕ (t * Complex.I) j k (c - x)) τ) ∧
    (Continuous (fun x : ℝ => Bj ϕ (t * Complex.I) j k (c - x) τ) ∧
      ∀ x : ℝ, ‖Bj ϕ (t * Complex.I) j k (c - x) τ‖ ≤ 1 ∧ DifferentiableAt ℂ (Bj ϕ (t * Complex.I) j k (c - x)) τ) := by
  have him : ∀ᶠ τ in 𝓝 (0:ℂ), |τ.im| < 2 * t := by
    have : Continuous fun τ : ℂ => |τ.im| := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (by linarith))
  filter_upwards [smallLam (ι := Unit) ht hs (fun _ => k) |> (tendsto_pi_nhds.2 fun _ => tendsto_id).eventually,
    fac_small ht hs k one_pos, him] with τ hS h1 h2 j
  have hS' : SmallLam ϕ t (fun _ : Unit => k) fun _ => τ := hS
  have hπ := Real.pi_gt_three
  have e1 : ∀ x : ℝ, RP ϕ (t * Complex.I) (fun _ : Unit => k) (fun _ => c) j (fun _ => τ) x =
      Rj ϕ (t * Complex.I) j k (c - x) τ := fun x => by unfold RP; simp
  have e2 : ∀ x : ℝ, BP ϕ (t * Complex.I) (fun _ : Unit => k) (fun _ => c) j (fun _ => τ) x =
      Bj ϕ (t * Complex.I) j k (c - x) τ := fun x => by unfold BP; simp
  refine ⟨⟨(hS'.RP_cont hz ht hd.continuous j).congr e1, fun x => ?_⟩,
    ⟨(hS'.BP_cont hz ht hd.continuous j).congr e2, fun x => ?_⟩⟩
  · have h3 := (h1 j (c - x)).1
    have h4 := (fac_hol hd hz ht j k (c - x) h2).1 (h3.slit le_rfl)
    have h5 := h3.log_le (by linarith)
    rw [Complex.ofReal_sub] at h4 h5
    exact ⟨h5, h4⟩
  · have h3 := (h1 j (c - x)).2
    have h4 := (fac_hol hd hz ht j k (c - x) h2).2 (h3.slit le_rfl)
    have h5 := h3.log_le (by linarith)
    rw [Complex.ofReal_sub] at h4 h5
    exact ⟨h5, h4⟩

end Pair

namespace FusionData
variable {z : ℝ} {k : ι → ℕ} {c : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
  (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t)
include H hd hz ht

theorem dl_rows {lam : ι → ℂ} (hl : lam ∈ U) (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) :
    Continuous (fun x : ℝ => dl ϕ (t * Complex.I) k c z Tr j lam x) ∧
      ∀ x : ℝ, ‖dl ϕ (t * Complex.I) k c z Tr j lam x‖ ≤ 5/2 := by
  have hj2 : 1 ≤ j + 2 := by omega
  constructor
  · have h1 := H.GD_cont hd hz ht hl hj (b := 0) (by simpa using ht.le)
    have h2 := H.GD_cont hd hz ht hl hj2 (b := 0) (by simpa using ht.le)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1 h2
    refine ((h1.add h2).add (hS.BP_cont (c := c) hz ht hd.continuous j)).congr fun x => ?_
    exact (H.edges hd hz ht hl hS hj x).2.symm
  · intro x
    have y0 : |(x:ℂ).im| ≤ t := by simpa using ht.le
    rw [(H.edges hd hz ht hl hS hj x).2]
    have := norm_add₃_le (a := GD Tr j lam x) (b := GD Tr (j+2) lam x) (c := BP ϕ (t * Complex.I) k c j lam x)
    linarith [H.GD_le hl hj y0, H.GD_le hl hj2 y0, (hS.sum_B (c := c) hz ht j x).2]

/-- δh_j = h(l_j⁰ + δl_j) - h(l_j⁰) with h(l) = log(1 + e^l). -/
theorem dh_dl {lam : ι → ℂ} (hl : lam ∈ U) (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    dh ϕ (t * Complex.I) k c z Tr j lam x =
      csoft (lref z j + dl ϕ (t * Complex.I) k c z Tr j lam x) - csoft (lref z j) := by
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
  unfold dh dl
  rw [csoft_ofReal, add_sub_cancel]
  unfold csoft
  rw [Complex.exp_log h0]

/-- δl_j(x) is holomorphic in the displacements, if the reduced eigenvalues are. -/
theorem dl_hol (hs : Small ϕ t) (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ j, 1 ≤ j → ∀ x : ℝ,
      DifferentiableAt ℂ (fun lam => dl ϕ (t * Complex.I) k c z Tr j lam x) lam := by
  have h0 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), lam ∈ U ∧ SmallLam ϕ t k lam := Filter.Eventually.and H.nhds (smallLam ht hs k)
  filter_upwards [h0.eventually_nhds] with lam h j hj x
  have hl := h.self_of_nhds.1
  have hS := h.self_of_nhds.2
  have hU : U ∈ 𝓝 lam := h.mono fun _ h => h.1
  have y0 : |(x:ℂ).im| ≤ t := by simpa using ht.le
  have hj2 : 1 ≤ j + 2 := by omega
  have hG : ∀ {D : ℕ}, 1 ≤ D → DifferentiableAt ℂ (fun lam => GD Tr D lam x) lam := fun {D} hD => by
    have h1 : DifferentiableAt ℂ (fun lam => Tr D lam x / Tr D 0 x) lam := by
      simp only [div_eq_mul_inv]
      exact ((hA D hD x).differentiableAt hU).mul_const _
    exact DifferentiableAt.clog (f := fun lam => Tr D lam x / Tr D 0 x) h1 ((H.ratio hl hD y0).slit (by norm_num))
  have hBP : DifferentiableAt ℂ (fun lam => BP ϕ (t * Complex.I) k c j lam x) lam := by
    unfold BP
    refine DifferentiableAt.fun_sum fun ν _ => ?_
    have h1 := (fac_hol hd hz ht j (k ν) (c ν - x) (hS.im ν)).2 ((hS.B ν j (c ν - x)).slit card_le)
    rw [Complex.ofReal_sub] at h1
    exact DifferentiableAt.comp (g := Bj ϕ (t * Complex.I) j (k ν) (c ν - x)) (f := fun lam : ι → ℂ => lam ν) lam h1
      (differentiableAt_apply ν lam)
  refine (((hG hj).add (hG hj2)).add hBP).congr_of_eventuallyEq ?_
  filter_upwards [h] with lam' h' using (H.edges hd hz ht h'.1 h'.2 hj x).2

omit ht in
theorem dl_zero (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : dl ϕ (t * Complex.I) k c z Tr j 0 x = 0 := by
  unfold dl
  rw [H.el_zero hd hz hj (denP_zero_ne hz ht j x), ← Complex.ofReal_log (mul_pos (chi_pos z hj) (chi_pos z (by omega))).le]
  unfold lref
  exact sub_self _

end FusionData

theorem RB_zero (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w : ℂ) : Rj ϕ η j k w 0 = 0 ∧ Bj ϕ η j k w 0 = 0 :=
  ⟨log_div_self _, log_div_self _⟩

end Rows

section Models
variable {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ} {z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- The relations (4.12) at Δ = 1 as relations between holomorphic functions of the displacements, if the reduced eigenvalues are
holomorphic in the displacements; l is the function δl of Section 4.2. -/
theorem family_isotropic (hk : ∀ ν, 1 ≤ k ν) (H : FusionData phiR 1 z k c U T Tr)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    ∃ r l h e ρ, Family lineModel z k c (fun lam => Complex.log (LamV phiR Complex.I k c Tr lam)) r l h e ρ ∧
      ∀ lam ∈ ball 0 r, ∀ j, 1 ≤ j → ∀ x : ℝ, l lam (j, x) = dl phiR Complex.I k c z Tr j lam x := by
  have e : ((1:ℝ):ℂ) * Complex.I = Complex.I := by simp
  have h0 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), lam ∈ U ∧ SmallLam phiR 1 k lam :=
    Filter.Eventually.and H.nhds (smallLam one_pos (small_R one_pos) k)
  have hp := fun ν => pair_rows phiR_diff phiR_im one_pos (small_R one_pos) (k ν) (c ν)
  have h1 := H.dl_hol phiR_diff phiR_im one_pos (small_R one_pos) hA
  have h2 := fun {lam} (h : lam ∈ U ∧ SmallLam phiR 1 k lam) j (hj : 1 ≤ j) => H.dl_rows phiR_diff phiR_im one_pos h.1 h.2 hj
  have h3 := fun {lam} (h : lam ∈ U ∧ SmallLam phiR 1 k lam) j (hj : 1 ≤ j) => H.dh_cont phiR_diff phiR_im one_pos h.1 h.2 hj
  have h4 := fun {lam} (h : lam ∈ U ∧ SmallLam phiR 1 k lam) j (hj : 1 ≤ j) => H.dh_le phiR_diff phiR_im one_pos h.1 h.2 hj
  have h5 := fun {lam} (h : lam ∈ U ∧ SmallLam phiR 1 k lam) j (hj : 1 ≤ j) => H.dh_dl phiR_diff phiR_im one_pos h.1 h.2 hj
  have h6 := fun j (hj : 1 ≤ j) => H.dl_zero phiR_diff phiR_im one_pos hj
  have h7 := fun {lam} (h : lam ∈ U ∧ SmallLam phiR 1 k lam) => H.log_Lam phiR_diff phiR_im one_pos h.1 hk
  simp only [e] at hp h1 h2 h3 h4 h5 h6 h7
  obtain ⟨r, l, h, e, ρ, F, hF⟩ := Family.of_rows lineModel (z := z) hk (c := c)
    (logΛ := fun lam => Complex.log (LamV phiR Complex.I k c Tr lam)) (l := fun j lam x => dl phiR Complex.I k c z Tr j lam x)
    (h := fun j lam x => dh phiR Complex.I k c z Tr j lam x) (R := fun ν j τ x => Rj phiR Complex.I j (k ν) (c ν - x) τ)
    (B := fun ν j τ x => Bj phiR Complex.I j (k ν) (c ν - x) τ)
    (by filter_upwards [h0, h1] with lam h h' using ⟨h2 h, h'⟩) h6
    (by filter_upwards [h0] with lam h using ⟨fun j hj => ⟨h3 h j hj, h4 h j hj⟩, h5 h⟩)
    (fun ν => by
      filter_upwards [hp ν] with τ h using ⟨fun j _ => ⟨(h j).1.1, fun x => ((h j).1.2 x).1⟩, fun j _ x => ((h j).1.2 x).2⟩)
    (fun ν => by
      filter_upwards [hp ν] with τ h using ⟨fun j _ => ⟨(h j).2.1, fun x => ((h j).2.2 x).1⟩, fun j _ x => ((h j).2.2 x).2⟩)
    (fun ν j x => (RB_zero _ _ _ _ _).1) (fun ν j x => (RB_zero _ _ _ _ _).2)
    (fun ν j _ x => by
      have h := (first_line_isotropic j (k ν) (c ν) x).1
      rwa [Complex.ofReal_sub] at h)
    (fun ν j _ x => by
      have h := (first_line_isotropic j (k ν) (c ν) x).2
      rwa [Complex.ofReal_sub] at h)
    (by filter_upwards [elimination_isotropic H] with lam h using h.elim)
    (by
      filter_upwards [elimination_isotropic H, h0] with lam h h'
      beta_reduce
      rw [h7 h', ← Complex.ofReal_zero]
      exact congrArg _ (h.shift 1 le_rfl 0)) (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨r, l, h, e, ρ, F, fun lam hlam => (hF lam hlam).2⟩

/-- The same for Δ > 1, on the circle of length 2π. -/
theorem family_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hk : ∀ ν, 1 ≤ k ν) (H : FusionData phiT (Real.arcosh Δ) z k c U T Tr)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    ∃ r l h e ρ, Family (circleModel Δ hΔ) z k (fun ν => (c ν : Circ))
        (fun lam => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) k c Tr lam)) r l h e ρ ∧
      ∀ lam ∈ ball 0 r, ∀ j, 1 ≤ j → ∀ x : ℝ, l lam (j, (x : Circ)) = dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x := by
  have ht := Real.arcosh_pos hΔ
  set t := Real.arcosh Δ with ht'
  have h0 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), lam ∈ U ∧ SmallLam phiT t k lam :=
    Filter.Eventually.and H.nhds (smallLam ht (small_T ht) k)
  have hq := fun ν => pair_rows phiT_diff phiT_im ht (small_T ht) (k ν) (c ν)
  have h1 := H.dl_hol phiT_diff phiT_im ht (small_T ht) hA
  have h2 := fun {lam} (h : lam ∈ U ∧ SmallLam phiT t k lam) j (hj : 1 ≤ j) => H.dl_rows phiT_diff phiT_im ht h.1 h.2 hj
  have h3 := fun {lam} (h : lam ∈ U ∧ SmallLam phiT t k lam) j (hj : 1 ≤ j) => H.dh_cont phiT_diff phiT_im ht h.1 h.2 hj
  have h4 := fun {lam} (h : lam ∈ U ∧ SmallLam phiT t k lam) j (hj : 1 ≤ j) => H.dh_le phiT_diff phiT_im ht h.1 h.2 hj
  have h5 := fun {lam} (h : lam ∈ U ∧ SmallLam phiT t k lam) j (hj : 1 ≤ j) => H.dh_dl phiT_diff phiT_im ht h.1 h.2 hj
  have h6 := fun j (hj : 1 ≤ j) => H.dl_zero phiT_diff phiT_im ht hj
  have h7 := fun {lam} (h : lam ∈ U ∧ SmallLam phiT t k lam) => H.log_Lam phiT_diff phiT_im ht h.1 hk
  have hE := elimination_easyAxis hΔ H hp
  rw [← ht'] at hE
  have pR : ∀ ν j τ, Function.Periodic (fun x : ℝ => Rj phiT (t * Complex.I) j (k ν) (c ν - x) τ) (2 * π) := fun ν j τ => by
    refine per_real (F := fun x => Rj phiT (t * Complex.I) j (k ν) (c ν - x) τ) fun y => ?_
    unfold Rj facR
    rw [← sub_sub, den_per phiT_per, den_per phiT_per]
  have pB : ∀ ν j τ, Function.Periodic (fun x : ℝ => Bj phiT (t * Complex.I) j (k ν) (c ν - x) τ) (2 * π) := fun ν j τ => by
    refine per_real (F := fun x => Bj phiT (t * Complex.I) j (k ν) (c ν - x) τ) fun y => ?_
    unfold Bj facB
    rw [← sub_sub, den_per phiT_per, den_per phiT_per, num_per phiT_per, num_per phiT_per]
  have hv : ∀ (ν : ι) (v : Circ), ((c ν - Quotient.out v : ℝ) : Circ) = (c ν : Circ) - v := fun ν v => by
    rw [QuotientAddGroup.mk_sub]
    congr 1
    exact Quotient.out_eq' v
  obtain ⟨r, l, h, e, ρ, F, hF⟩ := Family.of_rows (circleModel Δ hΔ) (z := z) hk (c := fun ν => (c ν : Circ))
    (logΛ := fun lam => Complex.log (LamV phiT (t * Complex.I) k c Tr lam))
    (l := fun j lam => onCirc fun x => dl phiT (t * Complex.I) k c z Tr j lam x)
    (h := fun j lam => onCirc fun x => dh phiT (t * Complex.I) k c z Tr j lam x)
    (R := fun ν j τ => onCirc fun x => Rj phiT (t * Complex.I) j (k ν) (c ν - x) τ)
    (B := fun ν j τ => onCirc fun x => Bj phiT (t * Complex.I) j (k ν) (c ν - x) τ)
    (by
      filter_upwards [h0, h1, hE] with lam h h' hE
      exact ⟨fun j hj => ⟨onCirc_cont (hE.1 j hj).2.2.1 (h2 h j hj).1, fun v => (h2 h j hj).2 _⟩, fun j hj v => h' j hj _⟩)
    (fun j hj v => h6 j hj _)
    (by
      filter_upwards [h0, hE] with lam h hE
      exact ⟨fun j hj => ⟨onCirc_cont (hE.1 j hj).2.1 (h3 h j hj), fun v => h4 h j hj _⟩, fun j hj v => h5 h j hj _⟩)
    (fun ν => by
      filter_upwards [hq ν] with τ h
      exact ⟨fun j _ => ⟨onCirc_cont (pR ν j τ) (h j).1.1, fun v => ((h j).1.2 _).1⟩, fun j _ v => ((h j).1.2 _).2⟩)
    (fun ν => by
      filter_upwards [hq ν] with τ h
      exact ⟨fun j _ => ⟨onCirc_cont (pB ν j τ) (h j).2.1, fun v => ((h j).2.2 _).1⟩, fun j _ v => ((h j).2.2 _).2⟩)
    (fun ν j v => (RB_zero _ _ _ _ _).1) (fun ν j v => (RB_zero _ _ _ _ _).2)
    (fun ν j _ v => by
      have h := (first_line_easyAxis hΔ j (k ν) (c ν) (Quotient.out v)).1
      rw [hv, Complex.ofReal_sub] at h
      exact h)
    (fun ν j _ v => by
      have h := (first_line_easyAxis hΔ j (k ν) (c ν) (Quotient.out v)).2
      rw [hv, Complex.ofReal_sub] at h
      exact h)
    (by filter_upwards [hE] with lam h using h.2.elim)
    (by
      filter_upwards [hE, h0] with lam h h'
      have e1 := onCirc_coe (h.1 2 (by omega)).1 0
      rw [Complex.ofReal_zero] at e1
      beta_reduce
      rw [h7 h', ← e1]
      exact congrArg _ (h.2.shift 1 le_rfl 0))
    (P := fun lam => ∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => dl phiT (t * Complex.I) k c z Tr j lam x) (2 * π))
    (by filter_upwards [hE] with lam h j hj using (h.1 j hj).2.2.1)
  refine ⟨r, l, h, e, ρ, F, fun lam hlam j hj x => ?_⟩
  rw [(hF lam hlam).2 j hj, onCirc_coe ((hF lam hlam).1 j hj)]

end Models

#print axioms Family.of_rows
#print axioms family_isotropic
#print axioms family_easyAxis
end Column

end XXZ.AnnalsGibbs.TBA
end

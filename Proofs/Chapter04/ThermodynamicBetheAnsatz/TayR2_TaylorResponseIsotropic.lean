import AnnalsGibbs.ClaudeTBATayB
import AnnalsGibbs.ClaudeTBATayR
import AnnalsGibbs.ClaudeTBAAxResp
import AnnalsGibbs.ClaudeTBAGapA

/-!
The response to an additional pair of strings (07_thermal.tex:111-133).

A pair of dimension k + 1, centre x₀ and displacement λ is added to n temperature pairs with the displacements 2igβ_1, …,
2igβ_n.  Let V(β) = ∂_λ δl at λ = 0 and q(β) = h'(l⁰ + δl(β)).  The relations (4.12) and (4.13) give V = 𝒦(q(β)V) + iπf with
f = -2 e_k s(x₀ - ·).  For the solution l(b) of (4.2) let u(b) be the bounded solution of u = 𝒦(q(b)u) + f.  At
b = β_1 + ⋯ + β_n the difference W = V - iπu(b) satisfies W = 𝒦(q(β)W) + 𝒦((q(β) - q(b)) iπu(b)).  The derivatives of q(β) - q(b)
at β = 0 of order at most one in each variable vanish, hence so do those of W (`Null.core`), and ∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at
zero displacements is the n-th derivative of iπf_{k+1}(x₀; b) at b = 0.  With the second line of (3.19) and the analyticity of
d_{k+1}(x₀; b) in b this gives Im d_{k+1}/π = f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k for every real b.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

namespace Taylor
section Restrict
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

theorem d1_restrict {n : ℕ} {F : (Fin (n+1) → ℂ) → W}
    (hF : ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℂ (fun s : ℂ => F (Fin.cons s β)) 0) :
    ∀ᶠ β in 𝓝 (0 : Fin n → ℝ), HasDerivAt (fun s : ℝ => F fun i => ((Fin.cons s β : Fin (n+1) → ℝ) i : ℂ))
      (d1 F fun i => (β i : ℂ)) (0:ℝ) := by
  filter_upwards [tendsto_ofReal.eventually hF] with β hβ
  have h2 : HasDerivAt (fun s : ℂ => F (Fin.cons s fun i => (β i : ℂ))) (d1 F fun i => (β i : ℂ)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact hβ.hasDerivAt
  simp only [ofReal_cons]
  have h3 := h2.scomp (0:ℝ) Complex.ofRealCLM.hasDerivAt
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
  exact h3

theorem at0_restrict {n : ℕ} (F : (Fin (n+1) → ℂ) → W) : (at0 fun β : Fin (n+1) → ℝ => F fun i => (β i : ℂ)) =
    fun β : Fin n → ℝ => at0 F fun i => (β i : ℂ) := by
  funext β
  change F (fun i => ((Fin.cons 0 β : Fin (n+1) → ℝ) i : ℂ)) = _
  rw [ofReal_cons, Complex.ofReal_zero]; rfl

theorem restrict_cont {n : ℕ} {F : (Fin n → ℂ) → W} (h : ContinuousAt F 0) :
    ContinuousAt (fun β : Fin n → ℝ => F fun i => (β i : ℂ)) 0 := by
  have h1 : Continuous fun β : Fin n → ℝ => fun i => (β i : ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  exact ContinuousAt.comp_of_eq (g := F) h h1.continuousAt (by funext i; simp)

/-- The restriction of a regular function to real variables is regular. -/
theorem Reg.restrict : ∀ {n : ℕ} {F : (Fin n → ℂ) → W}, Reg n F → Reg n fun β : Fin n → ℝ => F fun i => (β i : ℂ)
  | 0, _, _ => trivial
  | n+1, F, h => by
    have h1 := d1_restrict h.2.1
    refine ⟨restrict_cont h.1, h1.mono fun β hβ => hβ.differentiableAt, ?_, ?_⟩
    · rw [at0_restrict]; exact h.rest.restrict
    · exact h.der.restrict.congr (h1.mono fun β hβ => hβ.deriv.symm)

/-- The restriction to real variables maps the ideal into the ideal. -/
theorem Null.restrict : ∀ {n : ℕ} {F : (Fin n → ℂ) → W}, Null n F → Null n fun β : Fin n → ℝ => F fun i => (β i : ℂ)
  | 0, F, h => by change F _ = 0; rw [← show F 0 = 0 from h]; congr 1
  | n+1, F, h => by
    have h1 := d1_restrict h.2.1
    refine ⟨restrict_cont h.1, h1.mono fun β hβ => hβ.differentiableAt, ?_, ?_⟩
    · rw [at0_restrict]; exact h.rest.restrict
    · exact h.der.restrict.congr (h1.mono fun β hβ => hβ.deriv.symm)

end Restrict
end Taylor

theorem tfill_eq_cfill {w : ℂ} (hw : |w.im| ≤ π / 2) : tfill w = Taylor.cfill w := by
  unfold tfill Taylor.cfill
  rw [trunc_of_mem hw]

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

/-- q = h'(l⁰ + u(β)) for complex β as a bounded continuous function. -/
def cqB (β : ℂ) : Ω →ᵇ ℂ := .ofNormedAddCommGroup (D.cq β) (D.cq_cont β) 1 (D.cq_le β)

theorem cqB_apply (β : ℂ) (ω : Ω) : D.cqB β ω = D.cq β ω := rfl

/-- On the domain of the complex solution, q = h'(l⁰ + u(β)) without truncation. -/
theorem cqB_eq {β : ℂ} (hβ : β ∈ D.domain) (ω : Ω) : D.cqB β ω = Taylor.cfill (D.l0 ω + D.cbsol β ω) := by
  refine tfill_eq_cfill ?_
  rw [Complex.add_im, Complex.ofReal_im, zero_add]
  exact (D.abs_im_csol_le β ω).trans (le_of_lt hβ)

theorem cqB_holomorphic : DifferentiableOn ℂ D.cqB D.domain :=
  differentiableOn_uniform D.isOpen_domain
    (fun _ _ => ⟨1, Eventually.of_forall fun β =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one (D.cq_le β)⟩)
    fun ω => D.cq_holomorphic ω

theorem analytic_cqB (b : ℝ) : AnalyticAt ℝ (fun x : ℝ => D.cqB x) b := by
  have h1 : AnalyticAt ℂ D.cqB (b:ℂ) := D.cqB_holomorphic.analyticAt (D.isOpen_domain.mem_nhds (D.ofReal_mem_domain b))
  exact (h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt b)

end Table

namespace Column
open Taylor

section Response
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {z : ℝ}

/-- The displacements (λ, 2igβ_1, …, 2igβ_n) of the additional pair and of n temperature pairs. -/
def disp (g : ℝ) {n : ℕ} (w : Fin (n+1) → ℂ) : Fin (n+1) → ℂ := Fin.cons (w 0) fun i => 2 * Complex.I * g * w i.succ

/-- The factors of the displacements. -/
def dscale (g : ℝ) {n : ℕ} : Fin (n+1) → ℂ := Fin.cons 1 fun _ => 2 * Complex.I * g

theorem disp_apply (g : ℝ) {n : ℕ} (w : Fin (n+1) → ℂ) (ν : Fin (n+1)) : disp g w ν = dscale g ν * w ν := by
  refine Fin.cases ?_ (fun i => ?_) ν
  · simp [disp, dscale]
  · simp [disp, dscale]

theorem disp_diff (g : ℝ) {n : ℕ} : Differentiable ℂ (disp g : (Fin (n+1) → ℂ) → _) := by
  have e : (disp g : (Fin (n+1) → ℂ) → _) = fun w ν => dscale g ν * w ν := by
    funext w ν; exact disp_apply g w ν
  rw [e]
  exact differentiable_pi.2 fun ν => (differentiable_apply ν).const_mul _

theorem disp_zero (g : ℝ) {n : ℕ} : disp g (0 : Fin (n+1) → ℂ) = 0 := by
  funext ν; rw [disp_apply]; simp

theorem cons0_diff {n : ℕ} : Differentiable ℂ fun β : Fin n → ℂ => (Fin.cons 0 β : Fin (n+1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact differentiable_const _
  · simp only [Fin.cons_succ]; exact differentiable_apply i

theorem disp_sum {E : Type*} [AddCommGroup E] (g : ℝ) {n : ℕ} (f : Fin (n+1) → ℂ → E) (s : ℂ) (β : Fin n → ℂ) :
    ∑ ν, f ν (disp g (Fin.cons s β) ν) = f 0 s + ∑ i : Fin n, f i.succ (2 * Complex.I * g * β i) := by
  rw [Fin.sum_univ_succ]; simp [disp]

variable {n k₀ : ℕ} {x₀ : X} {logΛ : (Fin (n+1) → ℂ) → ℂ} {r : ℝ} {l h : (Fin (n+1) → ℂ) → (ℕ × X) →ᵇ ℂ}
  {e : Fin (n+1) → ℂ → (ℕ × X) →ᵇ ℂ} {ρ : Fin (n+1) → ℂ → ℂ}

/-- q(β) = h'(l⁰ + δl(β)) at zero displacement of the additional pair. -/
def qfam (M : Model X μ) (z : ℝ) (l : (Fin (n+1) → ℂ) → (ℕ × X) →ᵇ ℂ) (β : Fin n → ℂ) : (ℕ × X) →ᵇ ℂ :=
  toB fun p => tfill (Model.lΩ z p + l (disp M.g (Fin.cons 0 β)) p)

namespace Family
variable (F : Family M z (Fin.cons k₀ fun _ : Fin n => 1) (Fin.cons x₀ fun _ => 0) logΛ r l h e ρ)
include F

theorem ev : ∀ᶠ w in 𝓝 (0 : Fin (n+1) → ℂ), disp M.g w ∈ ball 0 r :=
  ((disp_diff M.g).continuous.tendsto' 0 0 (disp_zero M.g)).eventually (ball_mem_nhds _ F.pos)

theorem l_diff : ∀ᶠ w in 𝓝 (0 : Fin (n+1) → ℂ), DifferentiableAt ℂ (fun w => l (disp M.g w)) w := by
  filter_upwards [F.ev] with w hw
  exact (F.l_hol.differentiableAt (isOpen_ball.mem_nhds hw)).comp w (disp_diff M.g).differentiableAt

theorem h_diff : ∀ᶠ w in 𝓝 (0 : Fin (n+1) → ℂ), DifferentiableAt ℂ (fun w => h (disp M.g w)) w := by
  filter_upwards [F.ev] with w hw
  exact (F.h_hol.differentiableAt (isOpen_ball.mem_nhds hw)).comp w (disp_diff M.g).differentiableAt

theorem in_strip {lam : Fin (n+1) → ℂ} (hl : lam ∈ ball 0 r) (p : ℕ × X) : |((Model.lΩ z p : ℂ) + l lam p).im| < π / 2 := by
  have h1 := ((l lam).norm_coe_le_norm p).trans (F.l_le lam hl)
  have h2 := (Complex.abs_im_le_norm (l lam p)).trans h1
  rw [Complex.add_im, Complex.ofReal_im, zero_add]
  linarith [Real.pi_gt_three]

theorem qfam_apply (β : Fin n → ℂ) (p : ℕ × X) : qfam M z l β p = tfill (Model.lΩ z p + l (disp M.g (Fin.cons 0 β)) p) :=
  toB_apply (continuous_tfill.comp ((Complex.continuous_ofReal.comp (M.table z).l0_cont).add
    (l (disp M.g (Fin.cons 0 β))).continuous)) (C := 1) (fun _ => norm_tfill_le _) p

/-- The derivatives of δl and δh at λ = 0 in the displacement of the additional pair satisfy ∂_λ δh = q(β) ∂_λ δl. -/
theorem deriv_rel : ∀ᶠ β in 𝓝 (0 : Fin n → ℂ),
    HasDerivAt (fun s => l (disp M.g (Fin.cons s β))) (d1 (fun w => l (disp M.g w)) β) 0 ∧
    HasDerivAt (fun s => h (disp M.g (Fin.cons s β))) (qfam M z l β * d1 (fun w => l (disp M.g w)) β) 0 := by
  filter_upwards [near F.ev, (Reg.of_differentiable F.l_diff).2.1, (Reg.of_differentiable F.h_diff).2.1] with β h1 h2 h3
  have h4 := h2.hasDerivAt
  have h5 := h3.hasDerivAt
  refine ⟨h4, h5.congr_deriv ?_⟩
  ext p
  have h6 := hasDerivAt_eval h5 p
  have h7 := hasDerivAt_eval h4 p
  have h8 := F.in_strip h1.self_of_nhds p
  have h9 : HasDerivAt (fun s => csoft (Model.lΩ z p + l (disp M.g (Fin.cons s β)) p) - csoft (Model.lΩ z p))
      (tfill (Model.lΩ z p + l (disp M.g (Fin.cons 0 β)) p) * d1 (fun w => l (disp M.g w)) β p) 0 := by
    have h10 := (hasDerivAt_csoft (w := (Model.lΩ z p : ℂ) + l (disp M.g (Fin.cons 0 β)) p) h8.le).comp (0:ℂ)
      (h₂ := csoft) (h := fun s => (Model.lΩ z p : ℂ) + l (disp M.g (Fin.cons s β)) p) (h7.const_add _)
    rw [tfill, trunc_of_mem h8.le]
    exact h10.sub_const _
  have h11 := h6.unique (h9.congr_of_eventuallyEq (h1.mono fun s hs => F.h_eq _ hs p))
  rw [h11]
  change _ = qfam M z l β p * _
  rw [F.qfam_apply]

/-- **The equation for the response of the finite chain** (07_thermal.tex:111-120).  For small β the derivative
V(β) = ∂_λ δl(λ, β) at λ = 0 in the displacement of the additional pair satisfies V = 𝒦(q(β) V) + iπ(-2 e_k s(x₀ - ·)), and
∂_λ log Λ = (s * q_1 V_1)(0) + iπ (s * (a_k - a_{k+2}))(x₀) at λ = 0. -/
theorem response_eq : ∀ᶠ β in 𝓝 (0 : Fin n → ℂ),
    d1 (fun w => l (disp M.g w)) β = M.S.op (qfam M z l β * d1 (fun w => l (disp M.g w)) β) + deriv (e 0) 0 ∧
    d1 (fun w => logΛ (disp M.g w)) β = M.S.evalC 1 0 (qfam M z l β * d1 (fun w => l (disp M.g w)) β) + deriv (ρ 0) 0 := by
  filter_upwards [near F.ev, F.deriv_rel] with β h1 h2
  constructor
  · have h3 : HasDerivAt (fun s => M.S.op (h (disp M.g (Fin.cons s β))) +
        (e 0 s + ∑ i : Fin n, e i.succ (2 * Complex.I * M.g * β i)))
        (M.S.op (qfam M z l β * d1 (fun w => l (disp M.g w)) β) + deriv (e 0) 0) 0 :=
      (M.S.op.hasFDerivAt.comp_hasDerivAt 0 h2.2).add ((F.e_diff 0).hasDerivAt.add_const _)
    refine h2.1.unique (h3.congr_of_eventuallyEq (h1.mono fun s hs => ?_))
    beta_reduce
    rw [F.elim _ hs, disp_sum]
  · have h3 : HasDerivAt (fun s => (Real.log (2 * Real.cosh (z/2)) : ℂ) + (M.S.evalC 1 0 (h (disp M.g (Fin.cons s β))) +
        (ρ 0 s + ∑ i : Fin n, ρ i.succ (2 * Complex.I * M.g * β i))))
        (M.S.evalC 1 0 (qfam M z l β * d1 (fun w => l (disp M.g w)) β) + deriv (ρ 0) 0) 0 :=
      (((M.S.evalC 1 0).hasFDerivAt.comp_hasDerivAt 0 h2.2).add
        (((F.ρ_deriv 0).differentiableAt.hasDerivAt).add_const _)).const_add _
    refine (h3.congr_of_eventuallyEq (h1.mono fun s hs => ?_)).deriv
    beta_reduce
    rw [F.value _ hs, disp_sum]

theorem logΛ_reg : Reg (n+1) fun w => logΛ (disp M.g w) := by
  have h1 : Reg (n+1) fun w => M.S.evalC 1 0 (h (disp M.g w)) := (Reg.of_differentiable F.h_diff).clm (M.S.evalC 1 0)
  have h2 : Reg (n+1) fun w : Fin (n+1) → ℂ => (Real.log (2 * Real.cosh (z/2)) : ℂ) + ∑ ν, ρ ν (dscale M.g ν * w ν) := by
    refine Reg.single (e := fun ν t => ρ ν (dscale M.g ν * t)) _ fun ν => ?_
    exact DifferentiableAt.comp (g := ρ ν) (f := fun t => dscale M.g ν * t) 0
      (by rw [mul_zero]; exact (F.ρ_deriv ν).differentiableAt) (differentiableAt_id.const_mul _)
  refine (h1.add h2).congr ?_
  filter_upwards [F.ev] with w hw
  rw [F.value _ hw]
  simp only [disp_apply]
  ring

theorem l0_diff : ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℂ (fun β : Fin n → ℂ => l (disp M.g (Fin.cons 0 β))) β := by
  filter_upwards [tendsto_cons.eventually F.l_diff] with β hβ
  exact DifferentiableAt.comp (g := fun w => l (disp M.g w)) (f := fun β : Fin n → ℂ => (Fin.cons 0 β : Fin (n+1) → ℂ)) β
    hβ cons0_diff.differentiableAt

theorem qfam_reg : Reg n (qfam M z l) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((tendsto_cons.eventually F.ev).and F.l0_diff)
  refine Reg.of_family hδ (fun β _ => ?_) (fun β _ p => norm_tfill_le _) fun p β hβ => ?_
  · exact continuous_tfill.comp ((Complex.continuous_ofReal.comp (M.table z).l0_cont).add
      (l (disp M.g (Fin.cons 0 β))).continuous)
  · have h3 : DifferentiableAt ℂ (fun β : Fin n → ℂ => (Model.lΩ z p : ℂ) + l (disp M.g (Fin.cons 0 β)) p) β :=
      (((BoundedContinuousFunction.evalCLM ℂ p : ((ℕ × X) →ᵇ ℂ) →L[ℂ] ℂ).differentiableAt).comp β (h1 β hβ).2).const_add _
    exact (DifferentiableAt.comp (g := tfill) β (differentiableAt_tfill (F.in_strip (h1 β hβ).1 p)) h3).differentiableWithinAt

/-- With the additional pair at zero displacement, δl(β) and the solution l(b) - l⁰ of (4.2) at b = β_1 + ⋯ + β_n have the same
derivatives at β = 0 of order at most one in each variable (07_thermal.tex:88-97). -/
theorem l_null : Null n fun β : Fin n → ℂ => l (disp M.g (Fin.cons 0 β)) - (M.table z).cbsol (M.β 1 * ∑ i, β i) := by
  obtain ⟨C, hC⟩ := (M.table z).hσ.bdd
  have hσ : ∀ p, toB (fun p => ((M.table z).σ p : ℂ)) p = ((M.table z).σ p : ℂ) :=
    toB_apply (Complex.continuous_ofReal.comp (M.table z).σ_cont) (C := C) fun p => by rw [Complex.norm_real]; exact hC p
  have hev := tendsto_cons.eventually F.ev
  refine ((M.table z).null_sub_pairs (K := M.S.op) (fun _ _ => rfl) (L := fun β => l (disp M.g (Fin.cons 0 β)))
    (H := fun β => h (disp M.g (Fin.cons 0 β))) (e := fun i t => e i.succ (2 * Complex.I * M.g * t))
    (e' := (M.β 1 : ℂ) • toB fun p => ((M.table z).σ p : ℂ)) (c := M.β 1) F.l0_diff ?_ ?_ ?_ (fun i => ?_) (fun i => ?_)
    fun p => ?_).1
  · beta_reduce
    rw [cons_zero', disp_zero, F.l_zero]
  · filter_upwards [hev] with β hβ p using F.h_eq _ hβ p
  · filter_upwards [hev] with β hβ
    rw [F.elim _ hβ, disp_sum, F.e_zero, zero_add]
  · beta_reduce
    rw [mul_zero, F.e_zero]
  · have h1 : HasDerivAt (fun t : ℂ => 2 * Complex.I * M.g * t) (2 * Complex.I * M.g) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * M.g)
    have h2 : HasDerivAt (e i.succ) (deriv (e i.succ) 0) (2 * Complex.I * M.g * 0) := by
      rw [mul_zero]; exact (F.e_diff i.succ).hasDerivAt
    refine (h2.scomp (0:ℂ) h1).congr_deriv ?_
    ext p
    rw [smul_apply, smul_apply, F.e_deriv, hσ]
    simp only [Fin.cons_succ, zero_sub, M.S.even, smul_eq_mul]
    change _ = (M.β 1 : ℂ) * ((src M.S.s p.1 p.2 : ℝ) : ℂ)
    unfold src Model.β
    split_ifs
    · push_cast
      linear_combination (-4 * π * M.g * M.S.s p.2 : ℂ) * Complex.I_sq
    · simp
  · rw [smul_apply, hσ, smul_eq_mul]

/-- The weights q(β) = h'(l⁰ + δl(β)) and q(b) = h'(l(b)) at b = β_1 + ⋯ + β_n have the same derivatives at β = 0 of order at most
one in each variable. -/
theorem qfam_null : Null n fun β : Fin n → ℂ => qfam M z l β - (M.table z).cqB (M.β 1 * ∑ i, β i) := by
  have hπ : (0:ℝ) < π / 2 := by positivity
  have hsum : Differentiable ℂ fun β : Fin n → ℂ => (M.β 1 : ℂ) * ∑ i, β i :=
    (Differentiable.fun_sum fun i _ => differentiable_apply i).const_mul _
  have hs0 : (M.β 1 : ℂ) * ∑ i, (0 : Fin n → ℂ) i = 0 := by simp
  have hdom : ∀ᶠ β : Fin n → ℂ in 𝓝 0, (M.β 1 : ℂ) * ∑ i, β i ∈ (M.table z).domain :=
    (hsum.continuous.tendsto' 0 0 hs0).eventually ((M.table z).isOpen_domain.mem_nhds (M.table z).zero_mem_domain)
  have hV : ∀ᶠ β : Fin n → ℂ in 𝓝 0, DifferentiableAt ℂ (fun β : Fin n → ℂ => (M.table z).cbsol (M.β 1 * ∑ i, β i)) β := by
    filter_upwards [hdom] with β hβ
    exact DifferentiableAt.comp (g := (M.table z).cbsol) (f := fun β : Fin n → ℂ => (M.β 1 : ℂ) * ∑ i, β i) β
      ((M.table z).cbsol_holomorphic.differentiableAt ((M.table z).isOpen_domain.mem_nhds hβ)) hsum.differentiableAt
  have hU0 : l (disp M.g (Fin.cons 0 (0 : Fin n → ℂ))) = 0 := by rw [cons_zero', disp_zero, F.l_zero]
  have hV0 : (M.table z).cbsol (M.β 1 * ∑ i, (0 : Fin n → ℂ) i) = 0 := by rw [hs0, (M.table z).cbsol_zero]
  obtain ⟨Q, hQ, -, hQe⟩ := factor (φ := cfill) (φ' := fun w => Complex.exp w / (1 + Complex.exp w) ^ 2) (ρ := π/2) (C := 1)
    (fun w hw => hasDerivAt_cfill hw) (fun w hw => norm_dcfill_le hw) (M.table z).l0_cont F.l0_diff hV
    (by rwa [hU0, norm_zero]) (by rwa [hV0, norm_zero])
  refine (Null.mul_left (Reg.of_differentiable hQ) F.l_null).congr ?_
  filter_upwards [hQe, hdom, tendsto_cons.eventually F.ev] with β h1 h2 h3
  ext p
  have h4 : qfam M z l β p = cfill (((M.table z).l0 p : ℂ) + l (disp M.g (Fin.cons 0 β)) p) := by
    rw [F.qfam_apply]
    exact tfill_eq_cfill (F.in_strip h3 p).le
  rw [mul_apply, sub_apply, ← h1 p, sub_apply, h4, (M.table z).cqB_eq h2]

end Family

/-- **The response of the integral equations** (07_thermal.tex:115-127, `Model.pair_response`), multiplied by iπ, as a real
analytic function of b with values in the bounded continuous complex functions: u = 𝒦(q(b)u) + iπ(-2 e_k s(x₀ - ·)), and
(s * q_1u_1)(0) + iπ (s * (a_k - a_{k+2}))(x₀) = iπ f_{k+1}(x₀; b). -/
theorem response_curve (M : Model X μ) (z : ℝ) (hk : 1 ≤ k₀) (x₀ : X) {f₀ : (ℕ × X) →ᵇ ℂ}
    (hf₀ : ∀ p, f₀ p = if p.1 = k₀ then -(2 * π * Complex.I * (M.S.s (x₀ - p.2) : ℝ)) else 0) :
    ∃ u : ℝ → (ℕ × X) →ᵇ ℂ, (∀ b, AnalyticAt ℝ u b) ∧
      (∀ b, u b = M.S.op ((M.table z).cqB (M.β b) * u b) + f₀) ∧
      ∀ b, M.S.evalC 1 0 ((M.table z).cqB (M.β b) * u b) +
        π * Complex.I * (M.S.cv (fun y => M.a k₀ y - M.a (k₀ + 2) y) x₀ : ℝ) =
          ((π * M.fAx (M.H z b) k₀ x₀ : ℝ) : ℂ) * Complex.I := by
  obtain ⟨u, U, hU, hUu, hu⟩ := M.pair_response hk z x₀
  have hπ : (π:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  set χ : (ℕ × X) →ᵇ ℂ := rowsB fun _ _ => (π:ℂ) * Complex.I with hχ
  have hχ1 : RowBd (fun (_ : ℕ) (_ : X) => (π:ℂ) * Complex.I) ‖(π:ℂ) * Complex.I‖ :=
    fun j _ => ⟨continuous_const, fun x => le_rfl⟩
  have χ0 : ∀ x, χ (0, x) = 0 := fun x => rowsB_zero_row _ x
  have χ1 : ∀ j, 1 ≤ j → ∀ x, χ (j, x) = π * Complex.I := fun j hj x => rowsB_row hχ1 (norm_nonneg _) hj x
  let R : ((ℕ × X) →ᵇ ℝ) →L[ℝ] ((ℕ × X) →ᵇ ℂ) := Complex.ofRealCLM.compLeftContinuousBounded (ℕ × X)
  have R1 : ∀ b j x, R (U b) (j, x) = (u b j x : ℂ) := fun b j x => by rw [← hUu]; rfl
  have q1 : ∀ b j, 1 ≤ j → ∀ x, (M.table z).cqB (M.β b) (j, x) = (M.q z b j x : ℂ) := fun b j hj x => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Table.cqB_apply, Table.cq_real, M.table_q]
  have g1 : ∀ b j, 1 ≤ j → ∀ x, ((M.table z).cqB (M.β b) * (χ * R (U b))) (j, x) =
      π * Complex.I * ((M.q z b j x * u b j x : ℝ) : ℂ) := fun b j hj x => by
    rw [mul_apply, mul_apply, q1 b j hj, χ1 j hj, R1]
    push_cast; ring
  refine ⟨fun b => χ * R (U b), fun b => ?_, fun b => ?_, fun b => ?_⟩
  · exact analyticAt_const.mul ((R.analyticAt _).comp (hU b (mem_univ b)))
  · ext ⟨j, x⟩
    rw [add_apply, hf₀, mul_apply]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [χ0, zero_mul, M.S.op_zero_row, ite_eq_right (by change ¬ 0 = k₀; omega), add_zero]
    · have h2 : M.S.op ((M.table z).cqB (M.β b) * (χ * R (U b))) (j, x) =
          π * Complex.I * (KOp μ M.S.s (fun i y => M.q z b i y * u b i y) j x : ℝ) := by
        rw [← KOpC_ofReal, ← M.S.op_row ((π * Complex.I)⁻¹ • ((M.table z).cqB (M.β b) * (χ * R (U b))))
          (fun i hi y => ?_) hj, map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hπ]
        rw [smul_apply, g1 b i hi, smul_eq_mul, inv_mul_cancel_left₀ hπ]
      rw [h2, χ1 j hj, R1, ((hu b).2.1 j hj x)]
      change _ = _ + if j = k₀ then _ else _
      split_ifs <;> · push_cast; ring
  · have h3 := (hu b).2.2.2
    have e1 : ∀ f y, conv μ M.S.s f y = M.S.cv f y := fun f y => (M.S.cv_eq_convolution f y).symm
    rw [e1, e1] at h3
    rw [← h3, M.S.evalC_apply]
    have h4 : (fun y => ((M.table z).cqB (M.β b) * (χ * R (U b))) (1, y)) =
        fun y => π * Complex.I * ((M.q z b 1 y * u b 1 y : ℝ) : ℂ) := funext fun y => g1 b 1 le_rfl y
    rw [h4]
    have h5 : M.S.cv (fun y => π * Complex.I * ((M.q z b 1 y * u b 1 y : ℝ) : ℂ)) 0 =
        π * Complex.I * (M.S.cv (fun y => M.q z b 1 y * u b 1 y) 0 : ℝ) := by
      unfold HalfKernel.cv
      rw [integral_const_mul, integral_complex_ofReal]
    rw [h5]
    push_cast; ring

/-- **The Taylor coefficients of the response** (07_thermal.tex:111-133).  For a pair of dimension k + 1, centre x₀ and
displacement λ and n temperature pairs with λ_i = 2igβ_i, the derivative ∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the
n-th derivative at b = 0 of iπ f_{k+1}(x₀; b), where f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k for the solution of (4.2) at b. -/
theorem Family.mixed_response (hk : 1 ≤ k₀)
    (F : Family M z (Fin.cons k₀ fun _ : Fin n => 1) (Fin.cons x₀ fun _ => 0) logΛ r l h e ρ) :
    mixed (n+1) (fun w : Fin (n+1) → ℂ => logΛ (disp M.g w)) =
      iteratedDeriv n (fun b : ℝ => ((π * M.fAx (M.H z b) k₀ x₀ : ℝ) : ℂ) * Complex.I) 0 := by
  obtain ⟨u, hu, hu1, hu2⟩ := response_curve M z hk x₀ (f₀ := deriv (e 0) 0) fun p => F.e_deriv 0 p
  set V := d1 fun w : Fin (n+1) → ℂ => l (disp M.g w) with hV
  have hVr : Reg n V := (Reg.of_differentiable F.l_diff).der
  have hb : ∀ b : ℝ, ((M.β 1 : ℝ) : ℂ) * b = (M.β b : ℝ) := fun b => by unfold Model.β; push_cast; ring
  -- real variables
  set Q : (Fin n → ℝ) → (ℕ × X) →ᵇ ℂ := fun β => qfam M z l fun i => (β i : ℂ) with hQd
  set v : (Fin n → ℝ) → (ℕ × X) →ᵇ ℂ := fun β => V fun i => (β i : ℂ) with hvd
  set q : ℝ → (ℕ × X) →ᵇ ℂ := fun b => (M.table z).cqB (M.β b) with hqd
  have rQ : Reg n Q := F.qfam_reg.restrict
  have rv : Reg n v := hVr.restrict
  have hqa : ∀ b, AnalyticAt ℝ q b := fun b => ((M.table z).analytic_cqB (M.β b)).comp (M.analytic_β b (mem_univ b))
  have rq : Reg n fun β : Fin n → ℝ => q (∑ i, β i) := by
    have h1 := Reg.comp_sum (n := n) (g := q) (c := 0) (hqa 0).contDiffAt
    simpa only [zero_add] using h1
  have ru : Reg n fun β : Fin n → ℝ => u (∑ i, β i) := by
    have h1 := Reg.comp_sum (n := n) (g := u) (c := 0) (hu 0).contDiffAt
    simpa only [zero_add] using h1
  have nQ : Null n fun β => Q β - q (∑ i, β i) := by
    have h1 := F.qfam_null.restrict
    refine h1.congr (Eventually.of_forall fun β => ?_)
    have h2 := hb (∑ i, β i)
    rw [Complex.ofReal_sum] at h2
    beta_reduce
    rw [h2]
  have heq := tendsto_ofReal.eventually F.response_eq
  have hQ1 : ∀ p, ‖Q 0 p‖ ≤ 1 := fun p => by
    change ‖qfam M z l _ p‖ ≤ 1
    rw [F.qfam_apply]; exact norm_tfill_le _
  let K : ((ℕ × X) →ᵇ ℂ) →L[ℝ] ((ℕ × X) →ᵇ ℂ) := M.S.op.restrictScalars ℝ
  -- the comparison of V with iπ u(b)
  have nW : Null n fun β => v β - u (∑ i, β i) := by
    refine Null.core K (q := Q 0) (fun w hw => (M.table z).eq_zero_of_linear (K := M.S.op) (fun _ _ => rfl) hQ1 w hw)
      (rv.sub ru) rQ rfl ((nQ.mul_right ru).clm K) ?_
    filter_upwards [heq] with β hβ
    have h1 : v β = M.S.op (Q β * v β) + deriv (e 0) 0 := hβ.1
    have h2 := hu1 (∑ i, β i)
    change v β - u (∑ i, β i) = M.S.op (Q β * (v β - u (∑ i, β i))) + M.S.op ((Q β - q (∑ i, β i)) * u (∑ i, β i))
    conv_lhs => rw [h1, h2]
    rw [← map_add, add_sub_add_right_eq_sub, ← map_sub]
    congr 1
    ring
  let E : ((ℕ × X) →ᵇ ℂ) →L[ℝ] ℂ := (M.S.evalC 1 0).restrictScalars ℝ
  set ρ' : ℂ := deriv (ρ 0) 0 with hρ'
  have nD : Null n fun β => (E (Q β * v β) + ρ') - (E (q (∑ i, β i) * u (∑ i, β i)) + ρ') := by
    refine (((nQ.mul_right ru).add (Null.mul_left rQ nW)).clm E).congr (Eventually.of_forall fun β => ?_)
    beta_reduce
    rw [add_sub_add_right_eq_sub, ← map_sub]
    congr 1
    ring
  have h1 : mixed (n+1) (fun w : Fin (n+1) → ℂ => logΛ (disp M.g w)) =
      mixed n fun β : Fin n → ℝ => d1 (fun w : Fin (n+1) → ℂ => logΛ (disp M.g w)) fun i => (β i : ℂ) :=
    (mixed_ofReal F.logΛ_reg.der).symm
  have h2 : (fun β : Fin n → ℝ => d1 (fun w : Fin (n+1) → ℂ => logΛ (disp M.g w)) fun i => (β i : ℂ)) =ᶠ[𝓝 0]
      fun β => E (Q β * v β) + ρ' := heq.mono fun β hβ => hβ.2
  have h3 : mixed n (fun β => E (q (∑ i, β i) * u (∑ i, β i)) + ρ') = iteratedDeriv n (fun b => E (q b * u b) + ρ') 0 :=
    mixed_sum fun b => E (q b * u b) + ρ'
  rw [h1, mixed_congr h2, mixed_eq nD (((rq.mul ru).clm E).add (Reg.const _)), h3]
  congr 1
  funext b
  rw [← hu2 b, hρ', (F.ρ_deriv 0).deriv]
  rfl

end Response

section Models
open Raw

theorem im_div_pi (f : ℝ) : (((π * f : ℝ) : ℂ) * Complex.I).im / π = f := by
  rw [Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem dims_pos {n k : ℕ} (hk : 1 ≤ k) (ν : Fin (n+1)) : 1 ≤ (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν := by
  refine Fin.cases ?_ (fun i => ?_) ν
  · exact hk
  · exact le_rfl

/-- **The Taylor coefficients of the response, Δ = 1** (07_thermal.tex:111-133).  Let 𝒯_D be the fused transfer eigenvalues of
one pair of dimension k + 1, centre x₀ and displacement λ and of n temperature pairs with the displacements 2iβ_i, at the field z,
with reduced eigenvalues holomorphic in the displacements at every point, and let Λ be the leading eigenvalue (3.20).  Then
∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the n-th derivative at b = 0 of iπ f_{k+1}(x₀; b), where
f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k for the solutions l(b), T(b) of (4.2)-(4.4). -/
theorem taylor_response_isotropic {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ) {n : ℕ} {U : Set (Fin (n+1) → ℂ)} {TD Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : FusionData phiR 1 z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U TD Tr)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiR Complex.I (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
        Tr (disp 1 w))) =
      iteratedDeriv n (fun b => ((π * Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I) 0 := by
  obtain ⟨r, l', h, e, ρ, F, -⟩ := family_isotropic (dims_pos hk) H hA
  obtain ⟨hs, ha, hg⟩ := line_kernels
  rw [← hs] at hT
  rw [← hs, ← hg] at hl
  rw [← hs, ← ha]
  simp only [fun b => lineModel.fTBA_eq (hl b) (hT b) hk x₀]
  exact F.mixed_response hk

/-- **The Taylor coefficients of the response, Δ > 1**, with t = arcosh Δ, g = sinh t, the displacements 2igβ_i of the temperature
pairs and the 2π-periodic eigenvalues. -/
theorem taylor_response_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ) {n : ℕ} {U : Set (Fin (n+1) → ℂ)} {TD Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : FusionData phiT (Real.arcosh Δ) z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U TD Tr)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, TD D lam (y + 2 * π) = TD D lam y)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (Fin.cons k fun _ => 1)
        (Fin.cons x₀ fun _ => 0) Tr (disp (Real.sinh (Real.arcosh Δ)) w))) =
      iteratedDeriv n (fun b => ((π * Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (l b) (T b) k (x₀ : Circ) : ℝ) : ℂ) * Complex.I) 0 := by
  obtain ⟨r, l', h, e, ρ, F, -⟩ := family_easyAxis hΔ (dims_pos hk) H hp hA
  have hc : (fun ν => (((Fin.cons x₀ fun _ => 0 : Fin (n+1) → ℝ) ν : ℝ) : Circ)) = Fin.cons (x₀ : Circ) fun _ => 0 := by
    funext ν
    refine Fin.cases ?_ (fun i => ?_) ν
    · rfl
    · simp
  rw [hc] at F
  have h1 : ∀ b, Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k (x₀ : Circ) =
      (circleModel Δ hΔ).fAx ((circleModel Δ hΔ).H z b) k x₀ := fun b => (circleModel Δ hΔ).fTBA_eq (hl b) (hT b) hk x₀
  simp only [h1]
  exact F.mixed_response hk

/-- **The kernels f_{k+1}, Δ = 1** (07_thermal.tex:111-133).  For every n let the fused transfer eigenvalues of one pair of
dimension k + 1 and centre x₀ and n temperature pairs be given, holomorphic in the displacements at every point.  Let the function
d(b) = d_{k+1}(x₀; b, z) be real analytic in b, and let the second line of (3.19) hold: ∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero
displacements is the n-th derivative of d at b = 0, for every n ≥ 0.  Then d(b) = iπ f_{k+1}(x₀; b) for every real b, so that
Im d_{k+1}/π = s * (a_k - a_{k+2}) - 2 s * H_k at x₀ for the solutions of (4.2)-(4.4) at b. -/
theorem response_isotropic {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ) {U : ∀ n, Set (Fin (n+1) → ℂ)} {TD Tr : ∀ n, ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : ∀ n, FusionData phiR 1 z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (U n) (TD n) (Tr n))
    (hA : ∀ n D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    {d : ℝ → ℂ} (hd : AnalyticOnNhd ℝ d univ)
    (hC : ∀ n, mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiR Complex.I (Fin.cons k fun _ => 1)
      (Fin.cons x₀ fun _ => 0) (Tr n) (disp 1 w))) = iteratedDeriv n d 0) (b : ℝ) :
    d b = ((π * Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π = Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ := by
  have h1 := response_of_taylor_isotropic hl hT hk x₀ hd (fun n => by
    rw [← hC n]; exact taylor_response_isotropic hl hT hk x₀ (H n) (hA n)) b
  refine ⟨h1, ?_⟩
  rw [h1, im_div_pi]

/-- **The kernels f_{k+1}, Δ > 1** (07_thermal.tex:111-133), with t = arcosh Δ, g = sinh t and the 2π-periodic eigenvalues.
Every point of the circle has a real representative x₀. -/
theorem response_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ) {U : ∀ n, Set (Fin (n+1) → ℂ)} {TD Tr : ∀ n, ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : ∀ n, FusionData phiT (Real.arcosh Δ) z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (U n) (TD n) (Tr n))
    (hp : ∀ n, ∀ lam ∈ U n, ∀ D, 1 ≤ D → ∀ y, TD n D lam (y + 2 * π) = TD n D lam y)
    (hA : ∀ n D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    {d : ℝ → ℂ} (hd : AnalyticOnNhd ℝ d univ)
    (hC : ∀ n, mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I)
      (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (Tr n) (disp (Real.sinh (Real.arcosh Δ)) w))) = iteratedDeriv n d 0)
    (b : ℝ) :
    d b = ((π * Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k
        (x₀ : Circ) : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π =
        Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k (x₀ : Circ) := by
  have h1 := response_of_taylor_easyAxis hΔ hl hT hk (x₀ : Circ) hd (fun n => by
    rw [← hC n]; exact taylor_response_easyAxis hΔ hl hT hk x₀ (H n) (hp n) (hA n)) b
  refine ⟨h1, ?_⟩
  rw [h1, im_div_pi]

end Models
end Column

#print axioms Column.Family.response_eq
#print axioms Column.response_curve
#print axioms Column.Family.mixed_response
#print axioms Column.taylor_response_isotropic
#print axioms Column.taylor_response_easyAxis
#print axioms Column.response_isotropic
#print axioms Column.response_easyAxis

end XXZ.AnnalsGibbs.TBA
end

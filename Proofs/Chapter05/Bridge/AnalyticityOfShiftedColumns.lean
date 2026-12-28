import Bridge.StepsAngleCol
import AnnalsGibbs.ClaudeTBATayD

/-!
The derivatives of the logarithmic differences with respect to the displacements at a rational angle α = p/s, 0 < α ≤ 1/2
(08_easyplane.tex:213-221: "exponential decay of the logarithmic differences and their shift derivatives").

The columns are those of `ColPlane` (`StepsAngleCol`): n ≥ 0 temperature pairs, with or without one extra pair of a dimension D_k
of the table; z is real.  G_{D_j}(y; λ) = log(𝒯̃_{D_j}(y; λ)/𝒯̃_{D_j}(y; 0)), and the decay of G itself is `strips_plane`.

* `ColPlane.analytic`: 𝒯_D(y; λ) is holomorphic in (λ, y) for λ in one neighbourhood of 0 and all y.
* `reduced_plane`: the reduced eigenvalue 𝒯̃_D(y; λ) of (3.22) is holomorphic in λ near 0 at every y, also at the zeros of the
  removed factors.
* `shifts_plane`: for every order m the m-th derivative of G_{D_j}(y; λ) in λ is at most C_m e^{-|Re y|/2}, uniformly in the
  closed strip |Im y - φ_{D_j}| ≤ πc_j, in the row j and in λ near 0.
There is no premise on the columns.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Plane Src
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open ExtraPair (extT extR)

/-! ### Holomorphy in the displacements -/

/-- Let g(e; ·) be entire with T(e; y) = g(e; y)P(e; y) for e near e₀, where T and P are holomorphic near {e₀} × ℂ and P(e₀; ·) is
not identically zero.  Then e ↦ g(e; y₀) is differentiable at e₀ for every y₀, also at the zeros of P(e₀; ·). -/
theorem quotient_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T P : E × ℂ → ℂ} {g : E → ℂ → ℂ} {e₀ : E}
    (hT : ∀ y, ∀ᶠ p in 𝓝 (e₀, y), DifferentiableAt ℂ T p) (hP : Differentiable ℂ P) (h0 : ∃ y, P (e₀, y) ≠ 0)
    (hg : ∀ᶠ e in 𝓝 e₀, Differentiable ℂ (g e) ∧ ∀ y, T (e, y) = g e y * P (e, y)) (y₀ : ℂ) :
    DifferentiableAt ℂ (fun e => g e y₀) e₀ := by
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ y ∈ Metric.sphere y₀ r, P (e₀, y) ≠ 0 := by
    have h2 : Differentiable ℂ fun y => P (e₀, y) := hP.comp ((differentiable_const e₀).prodMk differentiable_id)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (Fus.punct_ne h2 h0 y₀))
    refine ⟨ε/2, half_pos hε, fun y hy => h (by rw [Metric.mem_sphere.1 hy]; linarith) ?_⟩
    rintro rfl
    rw [Metric.mem_sphere, dist_self] at hy
    linarith
  have c1 : ∀ y ∈ Metric.sphere y₀ r, ContinuousAt (fun p => T p / P p) (e₀, y) := fun y hy =>
    (hT y).self_of_nhds.continuousAt.div hP.continuous.continuousAt (h1 y hy)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Metric.sphere y₀ r, ‖T (e₀, y) / P (e₀, y)‖ ≤ M :=
    (isCompact_sphere y₀ r).exists_bound_of_continuousOn fun y hy => ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (f := fun y : ℂ => (e₀, y)) (g := fun p => T p / P p) (c1 y hy) (by fun_prop))
  have h3 : ∀ᶠ e in 𝓝 e₀, ∀ y ∈ Metric.sphere y₀ r,
      DifferentiableAt ℂ T (e, y) ∧ P (e, y) ≠ 0 ∧ ‖T (e, y) / P (e, y)‖ ≤ M + 1 := by
    refine (isCompact_sphere y₀ r).eventually_forall_of_forall_eventually
      (P := fun e y => DifferentiableAt ℂ T (e, y) ∧ P (e, y) ≠ 0 ∧ ‖T (e, y) / P (e, y)‖ ≤ M + 1) fun y hy => ?_
    have c2 : ∀ᶠ p in 𝓝 (e₀, y), ‖T p / P p‖ < M + 1 :=
      (c1 y hy).norm.eventually_lt continuousAt_const (by linarith [hM y hy])
    filter_upwards [hT y, hP.continuous.continuousAt.eventually_ne (h1 y hy), c2] with p h4 h5 h6
    exact ⟨h4, h5, h6.le⟩
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and hg)
  obtain ⟨A, hA⟩ := Taylor.cauchy_functional (W := ℂ) hr
  have hs : ∀ θ, y₀ + circleMap 0 r θ ∈ Metric.sphere y₀ r := fun θ => by simp [abs_of_pos hr]
  have hq : ∀ e ∈ Metric.ball e₀ δ, ∀ θ, g e (y₀ + circleMap 0 r θ) =
      T (e, y₀ + circleMap 0 r θ) / P (e, y₀ + circleMap 0 r θ) := fun e he θ => by
    rw [(h4 e he).2.2]; exact (mul_div_cancel_right₀ _ ((h4 e he).1 _ (hs θ)).2.1).symm
  set F := fun (e : E) (θ : ℝ) => circleMap 0 r θ * g e (y₀ + circleMap 0 r θ)
  have F1 : ∀ e ∈ Metric.ball e₀ δ, Continuous (F e) := fun e he => (continuous_circleMap 0 r).mul
    ((h4 e he).2.1.continuous.comp (continuous_const.add (continuous_circleMap 0 r)))
  have F2 : ∀ e ∈ Metric.ball e₀ δ, ∀ θ, ‖F e θ‖ ≤ r * (M + 1) := fun e he θ => by
    have h5 : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
    rw [norm_mul, h5, hq e he]
    exact mul_le_mul_of_nonneg_left ((h4 e he).1 _ (hs θ)).2.2 hr.le
  have F3 : ∀ θ, DifferentiableOn ℂ (fun e => F e θ) (Metric.ball e₀ δ) := fun θ => by
    refine (DifferentiableOn.congr (f := fun e => T (e, y₀ + circleMap 0 r θ) / P (e, y₀ + circleMap 0 r θ))
      (fun e he => ?_) fun e he => hq e he θ).const_mul _
    obtain ⟨h5, h6, -⟩ := (h4 e he).1 _ (hs θ)
    have h7 : DifferentiableAt ℂ (fun e : E => (e, y₀ + circleMap 0 r θ)) e :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have h8 : DifferentiableAt ℂ (fun e : E => T (e, y₀ + circleMap 0 r θ)) e := h5.comp e h7
    have h9 : DifferentiableAt ℂ (fun e : E => P (e, y₀ + circleMap 0 r θ)) e := (hP _).comp e h7
    simp only [div_eq_mul_inv]
    exact (h8.mul (h9.inv h6)).differentiableWithinAt
  refine (A.differentiableAt.comp e₀ (Taylor.differentiableAt_toB hδ F1 F2 F3)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds e₀ hδ] with e he
  have h6 : Differentiable ℂ fun ζ : ℂ => g e (y₀ + ζ) := (h4 e he).2.1.comp (differentiable_id.const_add _)
  have h7 := hA (fun ζ => ζ * g e (y₀ + ζ)) (Taylor.toB (F e)) (differentiable_id.mul h6).differentiableOn
    fun θ => Taylor.toB_apply (F1 e he) (F2 e he) θ
  have h8 : HasDerivAt (fun ζ : ℂ => ζ * g e (y₀ + ζ)) (1 * g e (y₀ + 0) + 0 * deriv (fun ζ => g e (y₀ + ζ)) 0) 0 :=
    (hasDerivAt_id (0:ℂ)).mul (h6 0).hasDerivAt
  rw [h8.deriv, one_mul, zero_mul, add_zero, add_zero] at h7
  exact h7

/-- The fused column on a vector is holomorphic in (e, y) if the shifts of the sites and the vector are holomorphic in e. -/
theorem fused_column_analytic_in_displacements_and_spectral_parameter {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [DecidableEq ι] (W : Q.Weights) (z : ℝ) (l : List ι)
    (m : ℕ) {ξ : E → ι → ℂ} {w : E → XXZ.Bethe.SpinAmplitudes ι} {e : E} (hξ : ∀ i, AnalyticAt ℂ (fun t => ξ t i) e)
    (hw : ∀ u, AnalyticAt ℂ (fun t => w t u) e) (x : ι → Bool) (y : ℂ) :
    AnalyticAt ℂ (fun p : E × ℂ => column W z (ξ p.1) l m p.2 (w p.1) x) (e, y) :=
  column_analytic W z l m (fun i => (hξ i).comp (f := Prod.fst) (x := (e, y)) analyticAt_fst) analyticAt_snd
    (fun u => (hw u).comp (f := Prod.fst) (x := (e, y)) analyticAt_fst) x

/-- 𝒯_D(y; λ) for n temperature pairs. -/
theorem colT_joint {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n r : ℕ) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ y, AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n (r+1) p.1 p.2) (lam, y) := by
  obtain ⟨ρ, hρ, M, -, h⟩ := good_ball hW hw z n
  filter_upwards [Metric.ball_mem_nhds 0 hρ] with lam hl y
  have e : (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n (r+1) p.1 p.2) = fun p => column W z (shift W (toBeta W p.1)) (pairs n) r
      p.2 ((thermal hW hw z n).w (toBeta W p.1)) (thermal hW hw z n).x := funext fun p => Frame.succ _ W z r p.2
  rw [e]
  exact fused_column_analytic_in_displacements_and_spectral_parameter W z (pairs n) r (ξ := fun l => shift W (toBeta W l)) (w := fun l => (thermal hW hw z n).w (toBeta W l))
    (fun i => AnalyticAt.comp (g := fun b => shift W b i) (f := fun l => toBeta W l) (x := lam)
      (shift_analytic W (toBeta W lam) i) (toBeta_analytic n lam))
    (fun u => AnalyticAt.comp (g := fun b => (thermal hW hw z n).w b u) (f := fun l => toBeta W l) (x := lam)
      ((h lam hl).2.1 u) (toBeta_analytic n lam)) (thermal hW hw z n).x y

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-- 𝒯_D(y; λ) for one extra pair and n temperature pairs. -/
theorem extT_joint {n m : ℕ} {a : Angle} {z : ℝ} {u : ℂ} (A : Extra.Line n m a z u) (r : ℕ) :
    ∀ᶠ lam in 𝓝 (0 : Fin (n+1) → ℂ), ∀ y,
      AnalyticAt ℂ (fun p : (Fin (n+1) → ℂ) × ℂ => extT A (r+1) p.1 p.2) (lam, y) := by
  have hs : Tendsto (ExtraPair.lastFirst n) (𝓝 0) (𝓝 0) := (ExtraPair.lastFirst n).continuous.tendsto' 0 0 (map_zero _)
  have h2 : ∀ᶠ lam in 𝓝 0, ∀ u, AnalyticAt ℂ (fun b => A.w b u) (ExtraPair.lastFirst n lam) :=
    hs.eventually (eventually_all.2 fun u => (analyticAt_pi_iff.1 A.analytic u).eventually_analyticAt)
  filter_upwards [h2] with lam hl y
  have e : (fun p : (Fin (n+1) → ℂ) × ℂ => extT A (r+1) p.1 p.2) = fun p => column (Q.hyperbolic a.t) z
      (expand (mult (Extra.size n m)) a.η (centers a.η (Extra.center n u) (ExtraPair.lastFirst n p.1)))
      (blocks (mult (Extra.size n m)) (pairs (n+1))) r p.2 (lift (mult (Extra.size n m)) (A.w (ExtraPair.lastFirst n p.1)))
      (unpack (mult (Extra.size n m)) (distinguished (Extra.size n m))) :=
    funext fun p => Frame.succ _ (Q.hyperbolic a.t) z r p.2
  rw [e]
  exact fused_column_analytic_in_displacements_and_spectral_parameter (Q.hyperbolic a.t) z (blocks (mult (Extra.size n m)) (pairs (n+1))) r
    (ξ := fun l => expand (mult (Extra.size n m)) a.η (centers a.η (Extra.center n u) (ExtraPair.lastFirst n l)))
    (w := fun l => lift (mult (Extra.size n m)) (A.w (ExtraPair.lastFirst n l)))
    (fun i => (AnalyticAt.comp (g := fun b => centers a.η (Extra.center n u) b i.1) (f := fun l => ExtraPair.lastFirst n l)
      (x := lam) (centers_analytic a.η (Extra.center n u) (ExtraPair.lastFirst n lam) i.1)
      ((ExtraPair.lastFirst n).analyticAt lam)).add analyticAt_const)
    (fun v => AnalyticAt.comp (g := fun b => A.w b (coords (mult (Extra.size n m)) v)) (f := fun l => ExtraPair.lastFirst n l)
      (x := lam) (hl _) ((ExtraPair.lastFirst n).analyticAt lam))
    (unpack (mult (Extra.size n m)) (distinguished (Extra.size n m))) y

section Shifts
variable {α : ℝ} {J : ℕ} {a : Angle} {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {x₀ : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

/-- 𝒯_D(y; λ) is holomorphic in (λ, y) for λ in one neighbourhood of 0 and all y. -/
theorem ColPlane.analytic (h : ColPlane α a z k x₀ T Tr) {D : ℕ} (hD : 1 ≤ D) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ y,
    AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => T D p.1 p.2) (lam, y) := by
  obtain ⟨r, rfl⟩ : ∃ r, D = r+1 := ⟨D-1, by omega⟩
  cases h with
  | thermal n => exact colT_joint (Physical.sinh a.t) a.nonzero z n r
  | pair hk hk2 hd hx A => exact extT_joint A r

/-- The reduced eigenvalues 𝒯̃_D(y; λ) are holomorphic in λ near 0 at every y. -/
theorem reduced_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ y, DifferentiableAt ℂ (fun l => Tr D l y) lam := by
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  have h1 : ∀ ν, Differentiable ℂ fun p : (Fin n → ℂ) × ℂ =>
      Column.rem Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - p.2) (p.1 ν) := fun ν => by
    have h2 := Column.Qs_diff (η := etaP α) phiH_diff (dimD α (k ν) - D)
    unfold Column.rem Column.two
    fun_prop
  have hP : Differentiable ℂ fun p : (Fin n → ℂ) × ℂ => remS α k x₀ D p.1 p.2 := fun p =>
    (HasFDerivAt.finsetProd (u := Finset.univ) fun ν _ => (h1 ν p).hasFDerivAt).differentiableAt
  filter_upwards [h.analytic hD, eventually_eventually_nhds.2 H.nhds] with lam h1 h2 y
  exact quotient_holo (T := fun p => T D p.1 p.2) (P := fun p => remS α k x₀ D p.1 p.2) (g := Tr D)
    (fun y => (h1 y).eventually_analyticAt.mono fun p hp => hp.differentiableAt) hP (remS_low D lam).ne
    (h2.mono fun e he => ⟨H.entire e he D hD, H.reduced e he D hD⟩) y

/-! ### The decay of the derivatives -/

/-- **The decay of the derivatives with respect to the displacements** (08_easyplane.tex:213-221).  For every order m there is a
constant C such that, for all λ in one neighbourhood of 0, all rows j ≤ J_* and all y in the closed strip |Im y - φ_{D_j}| ≤ πc_j,
the m-th derivative of G_{D_j}(y; λ) = log(𝒯̃_{D_j}(y; λ)/𝒯̃_{D_j}(y; 0)) in λ ∈ ℂⁿ exists and is at most C e^{-|Re y|/2}. -/
theorem shifts_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ j, 1 ≤ j → j ≤ J → ∀ y : ℂ, |y.im - phD α j| ≤ π * (row α j).c →
      ContDiffAt ℂ m (fun l => Column.GD Tr (dimD α j) l y) lam ∧
      ‖iteratedFDeriv ℂ m (fun l => Column.GD Tr (dimD α j) l y) lam‖ ≤ C * Real.exp (-(|y.re| / 2)) := by
  obtain ⟨-, -, hs3, hs4⟩ := strips_plane hC ha h
  have key : ∀ j, ∃ C : ℝ, 1 ≤ j → j ≤ J → ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ y : ℂ, |y.im - phD α j| ≤ π * (row α j).c →
      ContDiffAt ℂ m (fun l => Column.GD Tr (dimD α j) l y) lam ∧
      ‖iteratedFDeriv ℂ m (fun l => Column.GD Tr (dimD α j) l y) lam‖ ≤ C * Real.exp (-(|y.re| / 2)) := fun j => by
    by_cases hj : 1 ≤ j ∧ j ≤ J
    swap; · exact ⟨0, fun h1 h2 => (hj ⟨h1, h2⟩).elim⟩
    obtain ⟨hj, hJ⟩ := hj
    let S : Set ℂ := {y | |y.im - phD α j| ≤ π * (row α j).c}
    let g : (Fin n → ℂ) → S → ℂ := fun l y => (Real.exp (|y.1.re| / 2) : ℝ) * Column.GD Tr (dimD α j) l y.1
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hs3 (1/2) (by norm_num)).and
      (hs4.and (reduced_plane hC ha h (D := dimD α j) ((v_pos α j).trans (Nat.le_add_left _ _)))))
    have g1 : ∀ l ∈ Metric.ball 0 ρ, Continuous (g l) := fun l hl => continuous_iff_continuousAt.2 fun y =>
      (Continuous.continuousAt (by fun_prop)).mul
        (((hb l hl).2.1 j hj hJ y.1 y.2).2.2.1.continuousAt.comp continuous_subtype_val.continuousAt)
    have g2 : ∀ l ∈ Metric.ball 0 ρ, ∀ y, ‖g l y‖ ≤ 3/8 := fun l hl y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left ((hb l hl).2.1 j hj hJ y.1 y.2).2.2.2 (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have g3 : ∀ y, ∀ l ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun l => g l y) l := fun y l hl => by
      have h1 : ‖Tr (dimD α j) l y.1 / Tr (dimD α j) 0 y.1 - 1‖ < 1 := by
        refine ((hb l hl).1 j hj hJ y.1 y.2).trans_lt ?_
        have := Real.exp_le_one_iff.2 (by have := abs_nonneg y.1.re; linarith : -(|y.1.re| / 2) ≤ 0)
        linarith
      have h2 := Complex.mem_slitPlane_of_norm_lt_one h1
      rw [add_sub_cancel] at h2
      have h3 : DifferentiableAt ℂ (fun l => Tr (dimD α j) l y.1 / Tr (dimD α j) 0 y.1) l := by
        simp only [div_eq_mul_inv]; exact ((hb l hl).2.2 y.1).mul_const _
      have h4 : DifferentiableAt ℂ (fun l => Column.GD Tr (dimD α j) l y.1) l := h3.clog h2
      exact h4.const_mul _
    have hd : DifferentiableOn ℂ (fun l => Taylor.toB (g l)) (Metric.ball 0 ρ) := fun l hl => by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball l hl
      exact (Taylor.differentiableAt_toB hδ (fun l' hl' => g1 l' (hsub hl')) (fun l' hl' => g2 l' (hsub hl'))
        fun y l' hl' => (g3 y l' (hsub hl')).differentiableWithinAt).differentiableWithinAt
    have hc : ∀ l ∈ Metric.ball 0 ρ, ContDiffAt ℂ m (fun l => Taylor.toB (g l)) l := fun l hl =>
      (Taylor.contDiffOn_of_differentiableOn Metric.isOpen_ball m hd).contDiffAt (Metric.isOpen_ball.mem_nhds hl)
    have h0 : ContinuousAt (iteratedFDeriv ℂ m fun l => Taylor.toB (g l)) 0 :=
      ((hc 0 (Metric.mem_ball_self hρ)).iteratedFDeriv_right (m := 0) (i := m) (by simp)).continuousAt
    refine ⟨‖iteratedFDeriv ℂ m (fun l => Taylor.toB (g l)) 0‖ + 1, fun _ _ => ?_⟩
    filter_upwards [h0.norm.eventually_lt continuousAt_const (lt_add_one _), Metric.ball_mem_nhds 0 hρ] with lam h1 hl y hy
    let L : (S →ᵇ ℂ) →L[ℂ] ℂ := ((Real.exp (-(|y.re| / 2)) : ℝ) : ℂ) • BoundedContinuousFunction.evalCLM ℂ (⟨y, hy⟩ : S)
    have hL : ‖L‖ ≤ Real.exp (-(|y.re| / 2)) := L.opNorm_le_bound (Real.exp_pos _).le fun φ => by
      change ‖((Real.exp (-(|y.re| / 2)) : ℝ) : ℂ) * φ ⟨y, hy⟩‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (Real.exp_pos _).le
    have e : (fun l => Column.GD Tr (dimD α j) l y) =ᶠ[𝓝 lam] L ∘ fun l => Taylor.toB (g l) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hl] with l hl'
      change _ = ((Real.exp (-(|y.re| / 2)) : ℝ) : ℂ) * Taylor.toB (g l) ⟨y, hy⟩
      rw [Taylor.toB_apply (g1 l hl') (g2 l hl')]
      change _ = _ * (((Real.exp (|y.re| / 2) : ℝ) : ℂ) * Column.GD Tr (dimD α j) l y)
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    refine ⟨(L.contDiff.contDiffAt.comp lam (hc lam hl)).congr_of_eventuallyEq e, ?_⟩
    rw [(e.iteratedFDeriv (𝕜 := ℂ) m).self_of_nhds, L.iteratedFDeriv_comp_left (hc lam hl) le_rfl, mul_comm]
    exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul hL h1.le (norm_nonneg _) (Real.exp_pos _).le)
  choose C hC' using key
  obtain ⟨B, hB⟩ := ((Finset.Icc 1 J).image C).exists_le
  refine ⟨B, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 J)).2 fun j hj =>
    hC' j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2] with lam hl j hj hJ y hy
  obtain ⟨h1, h2⟩ := hl j (Finset.mem_Icc.2 ⟨hj, hJ⟩) y hy
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (hB _ (Finset.mem_image_of_mem C (Finset.mem_Icc.2 ⟨hj, hJ⟩)))
    (Real.exp_pos _).le)⟩
end Shifts
#print axioms reduced_plane
#print axioms shifts_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

import Bridge.FieldZ
import Bridge.Thermo
import AnnalsGibbs.ClaudeTBAGapD20

/-!
Three inputs of `StepsEnergy.lean` (14_limits.tex:76-105) for the joint eigenbases ψ_i of 𝐇 and N with roots w_i, in the terms of
the statement files.

* `cut_rational`, `cut_trigonometric`, `cut_hyperbolic`: the integral of the bare energy 𝓔 of (7.1) over the set dist(Re w,0) ≥ δ
  against the root measure (1.3), as the integral of the function `Raw.cutR`, `cutC`, `cutP` of the library on the sphere or the
  cylinder; `cut_mirror` for the points iπ - w_i.
* `sphere_rational`, `sphere_trigonometric`, `sphere_hyperbolic`: the convergence (1.6) with the statement that no mass escapes to
  infinity (`Regime.RootsConverge`) gives the convergence on the sphere.
* `level_limit`: E_i/L → e(b,z) in probability for the full Gibbs law and for the law conditioned on N = M_L, M_L/L → ν, with
  E_i of the transformed chain (01_statement.tex:30-38), if p = P and p_z(b,z) = ν - 1/2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Main Lines Lim Raw Asg
open Axis (Cyl)
open scoped LogQuad
open Gibbs.Bond (pressure)

/-! ### The bare energy and the root measure -/

section Cut
variable {m : ℕ}

/-- The integral of a complex function against the root measure (1.3). -/
theorem integral_roots {R : Regime} (N : ℕ) (r : Fin m → ℂ ⊕ R.E) (F : ℂ → ℂ) :
    ∫ x, F x ∂(R.rootMeasure N r) = (N : ℂ)⁻¹ * ∑ i, Sum.elim F (fun _ => 0) (r i) := by
  unfold Regime.rootMeasure
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure fun i _ => ?_]
  · rw [NNReal.smul_def, Complex.real_smul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases r i with x | a
    · exact integral_dirac F x
    · exact integral_zero_measure F
  · rcases r i with x | a
    · exact integrable_dirac (by simp)
    · exact integrable_zero_measure

theorem meas_strip (δ : ℝ) : MeasurableSet {x : ℂ | δ ≤ |x.re|} :=
  measurableSet_le measurable_const (continuous_abs.comp Complex.continuous_re).measurable

/-- Δ = 1. -/
theorem cut_rational (N : ℕ) (r : Fin m → ℂ ⊕ Unit) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiR 1 1 x ∂(rational.rootMeasure N r) =
      ∫ p, cutR δ p ∂(rootM N fun i => Regime.toSph (r i)) := by
  classical
  rw [← integral_indicator (meas_strip δ), integral_cutR N _ hδ]
  refine (integral_roots (R := rational) N r _).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases r i with x | a
  · change indicator _ _ x = cutR δ (x : OnePoint ℂ)
    rw [cutR_root, indicator_apply]
    rfl
  · rfl

/-- Δ > 1, t = arcosh Δ. -/
theorem cut_trigonometric {Δ : ℝ} (N : ℕ) (r : Fin m → ℂ ⊕ Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in {x : ℂ | δ ≤ ‖((x.re : ℝ) : AddCircle (2 * π))‖}, bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) x
      ∂((trigonometric Δ).rootMeasure N r) = ∫ c, cutC (Real.arcosh Δ) δ c ∂(rootM N (cyl ∘ r)) := by
  classical
  have h1 : MeasurableSet {x : ℂ | δ ≤ ‖((x.re : ℝ) : AddCircle (2 * π))‖} := measurableSet_le measurable_const
    (continuous_norm.comp ((AddCircle.continuous_mk' (2 * π)).comp Complex.continuous_re)).measurable
  rw [← integral_indicator h1, integral_cutC N r _ hδ]
  refine (integral_roots (R := trigonometric Δ) N r _).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases r i with x | a
  · change indicator _ _ x = _
    rw [cutC_root, indicator_apply]
    rfl
  · rfl

/-- Δ = cos πα. -/
theorem cut_hyperbolic {α : ℝ} (N : ℕ) (r : Fin m → ℂ ⊕ Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x ∂((hyperbolic α).rootMeasure N r) =
      ∫ c, cutP (π * α) δ c ∂(rootM N (cylP ∘ r)) := by
  classical
  rw [← integral_indicator (meas_strip δ), integral_cutP N r _ hδ]
  refine (integral_roots (R := hyperbolic α) N r _).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases r i with x | a
  · change indicator _ _ x = _
    rw [cutP_root, indicator_apply]
    rfl
  · rfl

/-- 𝓔(iπ - w) at the angle π - t is -𝓔(w) at the angle t. -/
theorem bare_mirror (t : ℝ) (x : ℂ) :
    bare phiH (Real.sin (π - t)) (π - t) (π * Complex.I - x) = -bare phiH (Real.sin t) t x := by
  have odd : ∀ v : ℂ, logDeriv phiH (-v) = -logDeriv phiH v := fun v => by
    rw [dlog_H, dlog_H, neg_div, Complex.cosh_neg, Complex.sinh_neg, mul_neg, div_neg]
  have h1 : π * Complex.I - x + ((π - t : ℝ) : ℂ) * Complex.I = -(x + t * Complex.I) + 2 * π * Complex.I := by push_cast; ring
  have h2 : π * Complex.I - x - ((π - t : ℝ) : ℂ) * Complex.I = -(x - t * Complex.I) := by push_cast; ring
  unfold bare
  rw [h1, h2, dlog_H_per, odd, odd, Real.sin_pi_sub]
  ring

/-- The integral for the points iπ - w_i at the angle 1-α. -/
theorem cut_mirror (α : ℝ) (N : ℕ) (r : Fin m → ℂ ⊕ Bool) (δ : ℝ) :
    ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * (1-α))) (π * (1-α)) x
      ∂((hyperbolic (1-α)).rootMeasure N fun i => mirror (r i)) =
    -∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x ∂((hyperbolic α).rootMeasure N r) := by
  classical
  rw [← integral_indicator (meas_strip δ), ← integral_indicator (meas_strip δ)]
  refine (integral_roots (R := hyperbolic (1-α)) N _ _).trans
    (Eq.trans ?_ (congrArg Neg.neg (integral_roots (R := hyperbolic α) N r _)).symm)
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases r i with x | a
  · change indicator _ _ (π * Complex.I - x) = -indicator _ _ x
    have h1 : |(π * Complex.I - x).re| = |x.re| := by rw [← abs_neg]; simp
    by_cases h2 : δ ≤ |x.re|
    · rw [indicator_of_mem (show π * Complex.I - x ∈ {x : ℂ | δ ≤ |x.re|} from h2.trans_eq h1.symm),
        indicator_of_mem (show x ∈ {x : ℂ | δ ≤ |x.re|} from h2), show π * (1-α) = π - π * α by ring, bare_mirror]
    · rw [indicator_of_notMem (show π * Complex.I - x ∉ {x : ℂ | δ ≤ |x.re|} from fun h3 => h2 (h3.trans_eq h1)),
        indicator_of_notMem (show x ∉ {x : ℂ | δ ≤ |x.re|} from h2), neg_zero]
  · exact neg_zero.symm
end Cut

/-! ### (1.6) on the sphere -/

section Sphere
open Regime
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}

/-- Δ = 1. -/
theorem sphere_rational {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} {ρ : ℕ → ℝ → ℝ}
    (h : rational.RootsConverge P e w (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * (n+2)) fun i => toSph (w n ω i)) -
      ∫ p, f p ∂(Axis.target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have hψ : Continuous fun x : ℂ => (x : OnePoint ℂ) := OnePoint.continuous_coe
  have hT : rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ =
      strT volume (fun j : ℕ => j) (fun j k (x : ℝ) => (x:ℂ) + (((2 * (k:ℝ) - j - 1) * 1 : ℝ) : ℂ) * Complex.I) ρ := by
    rw [target_eq]; congr 1; exact Measure.restrict_univ
  refine (sphere_of (R := rational) hψ (fun x => ?_) (ξ := toSph) (fun _ => rfl) h f hε).congr fun n => ?_
  · change ((x + 0 : ℂ) : OnePoint ℂ) = x
    rw [add_zero]
  · simp only [integral_rootM _ _ f.continuous.measurable, hT]
    rw [← integral_map hψ.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      strT_map volume _ ρ (fun i k => by fun_prop) hψ.measurable]
    rfl

/-- Δ > 1. -/
theorem sphere_trigonometric {Δ t : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ρ : ℕ → Circ → ℝ} (hρ : ∀ j, 1 ≤ j → Measurable (ρ j))
    (h : (trigonometric Δ).RootsConverge P e w
      ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) fun j x => ρ j (x : Circ)))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * (n+2)) (cyl ∘ w n ω)) -
      ∫ q, f (zeta q) ∂(Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  let κ : ℂ → Cyl := fun x => .inl (((x.re : ℝ) : Circ), x.im)
  have hκ : Measurable κ := measurable_inl.comp ((AddCircle.measurable_mk'.comp Complex.measurable_re).prodMk
    Complex.measurable_im)
  have hT : ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) fun j x => ρ j (x : Circ)).map κ =
      Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)) := by
    rw [target_eq, strT_map _ _ _ (pt_meas _) hκ]
    refine Eq.trans ?_ (strT_pull mk_preserving (fun j : ℕ => j) (pt := fun j k x => (Sum.inl (x, (2 * (k:ℝ) - j - 1) * t) : Cyl))
      (fun i k => by fun_prop) hρ).symm
    congr 1
    funext j k x
    change (Sum.inl ((((x + (((2 * (k:ℝ) - j - 1) * t : ℝ) : ℂ) * Complex.I).re : ℝ) : Circ),
      (x + (((2 * (k:ℝ) - j - 1) * t : ℝ) : ℂ) * Complex.I).im) : Cyl) = _
    simp
  refine (sphere_of (R := trigonometric Δ) sphT_cont (fun x => ?_) (ξ := fun i => zeta (cyl i)) (fun _ => rfl) h f hε).congr
    fun n => ?_
  · have e1 : (((x + (trigonometric Δ).p).re : ℝ) : Circ) = ((x.re : ℝ) : Circ) := by
      have := coe_add_int x.re 1
      rw [← this]; congr 1; change (x + ((2 * π : ℝ) : ℂ)).re = _; simp
    have e2 : (x + (trigonometric Δ).p).im = x.im := by change (x + ((2 * π : ℝ) : ℂ)).im = _; simp
    unfold sphT
    rw [e1, e2]
  · have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    simp only [integral_rootM _ _ hm, ← hT, integral_map hκ.aemeasurable hm.aestronglyMeasurable]
    rfl

/-- Δ = cos πα. -/
theorem sphere_hyperbolic {α : ℝ} {ι : Type*} [Countable ι] {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (h : (hyperbolic α).RootsConverge P e w ((hyperbolic α).target u θ ρ))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * (n+2)) (cylP ∘ w n ω)) -
      ∫ q, f (zeta q) ∂(strT volume u (fun i k x => (Sum.inl (((θ i k : ℝ) : Circ), x) : Cyl)) ρ)|}) atTop (𝓝 0) := by
  refine (sphere_of (R := hyperbolic α) sphP_cont (sphP_per α) (ξ := fun i => zeta (cylP i)) (fun _ => rfl) h f hε).congr
    fun n => ?_
  have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
  simp only [integral_rootM _ _ hm, ← target_coP α, integral_map coP_meas.aemeasurable hm.aestronglyMeasurable]
  rfl
end Sphere

/-! ### The energy per site -/

section Level
variable {J h' D b z ν : ℝ} {neg : Bool} {e : Boundary}

/-- **E_i/L → e(b,z) in probability** under the full Gibbs law and under the law conditioned on N = M_L with M_L/L → ν
(`Chain.GibbsLaws`), for the anisotropies D and -D: `turn neg` changes the signs of b and of E_i for -D. -/
theorem level_limit (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (turn neg D) e n) {P νf ef S : ℝ → ℝ → ℝ} (Q : Chain.EqFun P νf ef S)
    (hP : ∀ b z, pressure b D z = P b z) (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b D) (ν - 1/2) z)
    {μ : ∀ n, Measure (Spins (n+2))} (hμ : Chain.GibbsLaws (fun n => (B n).toLib) (turn neg b) z ν μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {i | ε < |turn neg ((B n).E i) / (n+2 : ℕ) - ef b z|}) atTop (𝓝 0) := by
  have hz0 : z ≤ 0 := Rows.field_nonpos hν0 hν1 hz
  have hd : HasDerivAt (fun z => P b z) (ν - 1/2) z := hz.congr_of_eventuallyEq (.of_forall fun y => (hP b y).symm)
  have lim : ∀ b z, Tendsto (Chain.freeE J h' e.hm e.hp e.ang e.per (turn neg D) (turn neg b) z) atTop (𝓝 (P b z)) :=
    fun b z => by
      rw [← hP]
      refine (partZ_limit (h := h') hJ neg D e b z).congr fun n => ?_
      rw [partZ_eq]
      rfl
  cases neg
  · exact Chain.prob_lt (Q.laws lim hz0 hν0 hν1 hd hμ hε).2
  · have e0 : ∀ b : ℝ, turn true (-b) = b := neg_neg
    have h2 := Chain.prob_lt (Q.neg.laws (fun b z => by have h3 := lim (-b) z; rwa [e0] at h3) hz0 hν0 hν1
      (show HasDerivAt (fun z => P (-(-b)) z) (ν - 1/2) z by rw [neg_neg]; exact hd) hμ hε).2
    refine h2.congr fun n => ?_
    congr 1
    ext i
    rw [mem_ofPred_eq, mem_ofPred_eq, ← abs_neg]
    have e1 : -((B n).toLib.E i / (n+2 : ℕ) - -ef (- -b) z) = turn true ((B n).E i) / (n+2 : ℕ) - ef b z := by
      rw [neg_neg b]
      change -((B n).E i / _ - _) = -(B n).E i / _ - _
      ring
    exact iff_of_eq (congrArg (fun x : ℝ => ε < |x|) e1)
end Level

#print axioms cut_mirror
#print axioms sphere_rational
#print axioms sphere_trigonometric
#print axioms sphere_hyperbolic
#print axioms level_limit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

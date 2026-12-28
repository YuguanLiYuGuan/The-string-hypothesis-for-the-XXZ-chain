import Bridge.AxisSplitFused
import Bridge.AxisSplitLimit
import Bridge.RowsAxis
import StringsIX.SinNorm
import StringsIX.ThermoEnsemble

/-!
(3.14) for the finite chains at Δ ≥ 1, in the form of the estimate in absolute mean before it (04_inversion.tex:282-330).

Let V_L be an orthonormal basis of joint eigenvectors of the transfer matrices in the sector N = m_L, m_L/L → ν ∈ (0, 1), with the
Gibbs law e^{-bE}, and let the pressure at b have the derivative ν - 1/2 in the field at z.  Then for every D ≥ 2 the function
d_D(·; b, z) of `Bridge.AxisDefs` is holomorphic in the strip of Proposition 3.2 without its excluded lines, and the mean of
|(F_{0D} F'_{1,D+1} - F'_{0D} F_{1,D+1})/(2rL h_0h_D) - p_D d_D| at w = ζ - Dη tends to zero uniformly on the compact subsets.

* `split_isotropic`, `split_easyAxis`: in the terms of StringsIX (`SplitIX.InMean`), for periodic chains with a twist and open
  chains with two end fields, Δ = 1 and Δ > 1.
* `der_dRat`, `der_dSin`: as the premise `Inv.EstDer` of Section 3.2 and the holomorphy of d_D.
* `dRat_holomorphic`, `dSin_holomorphic`: d_D(·; b, z) is holomorphic in this set for all real b and z.

The proof applies `split_localF` to the double rows of `Bridge.AxisSplitFused`, with the bounds of Lemma 3.1 and clustering.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale)
open Inversion.Reorder.Fusion (SineEnds RatEnds)
open Inversion.Reorder.Fusion.Selection (Frame lifted)
open Q.Generic Gibbs.Bond

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {per : Bool} {a g b z ν : ℝ}

/-- For small y both displaced arguments stay in an open set. -/
theorem near_both {U : Set ℂ} (hU : IsOpen U) {ζ : ℂ} (hζ : ζ ∈ U) : ∀ᶠ y : ℂ in 𝓝 0, ζ+y ∈ U ∧ ζ-y ∈ U := by
  have h1 : ContinuousAt (fun y : ℂ => ζ+y) 0 := by fun_prop
  have h0 : ContinuousAt (fun y : ℂ => ζ-y) 0 := by fun_prop
  exact (h1.eventually_mem (hU.mem_nhds (by rwa [add_zero]))).and (h0.eventually_mem (hU.mem_nhds (by rwa [sub_zero])))

/-- Every (b, z) belongs to a density ν ∈ (0, 1), and there are sectors with m_L/L → ν. -/
theorem exists_density (b z Δ : ℝ) : ∃ (ν : ℝ) (m : ℕ → ℕ), 0 < ν ∧ ν < 1 ∧ (∀ L, m L ≤ L) ∧
    Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν) ∧ HasDerivAt (pressure b Δ) (ν-1/2) z := by
  obtain ⟨h1,h2⟩ := thermal_interior b Δ z
  refine ⟨thermalDensity b Δ z,fun L => ⌊thermalDensity b Δ z * L⌋₊,h1,h2,fun L => ?_,?_,?_⟩
  · exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h2.le)
  · exact (tendsto_nat_floor_mul_div_atTop h1.le).comp tendsto_natCast_atTop_atTop
  · rw [thermalDensity,add_sub_cancel_right]
    exact (pressure_diff b Δ z).hasDerivAt

/-! ### Δ = 1 -/

section Rational

theorem lin_start (M : ℕ) (ζ : ℂ) :
    Inversion.Reorder.Fusion.Twisted.Linear.start M ζ = Product.Rational.pt (M+1) ζ.re ζ.im :=
  Inversion.Reorder.Fusion.Twisted.Linear.start_pt M ζ

theorem lin_differentiable (M : ℕ) : Differentiable ℂ (Inversion.Reorder.Fusion.Twisted.Linear.start M) := by
  unfold Inversion.Reorder.Fusion.Twisted.Linear.start
  fun_prop

theorem lin_ne (M : ℕ) {ζ : ℂ} (hζ : ζ ∈ Inv.offLines 1 {0}) : (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ).re ≠ 0 :=
  Inversion.Reorder.Fusion.Twisted.Linear.start_re M hζ.2

/-- The factors of (3.14) at Δ = 1 are holomorphic and the denominator has no zero. -/
theorem factors_rat (per : Bool) (M L : ℕ) (a g : ℝ) {τ : ℂ → ℂ} (hτ : ∀ u, AnalyticAt ℂ τ u) :
    StringsIX.SplitIX.Factors (Inv.offLines 1 {0}) (factorRat per M L a g τ 0) (factorRat per M L a g τ 1) (denRat per M L a g)
      (prodRat per M L a g τ) := by
  have hs (i : ℕ) : DifferentiableOn ℂ (factorRat per M L a g τ i) (Inv.offLines 1 {0}) := fun ζ hζ => by
    cases per
    · exact (((RatEnds.mk a g).spec_analytic (lin_ne M hζ) hτ L i (M+2)).differentiableAt.comp ζ
        (lin_differentiable M ζ)).differentiableWithinAt
    · exact ((Inversion.Reorder.Fusion.Twisted.Linear.spec_analytic a (lin_ne M hζ) hτ L i (M+2)).differentiableAt.comp ζ
        (lin_differentiable M ζ)).differentiableWithinAt
  refine ⟨hs 0,hs 1,fun ζ hζ => ?_,fun ζ hζ => ?_,fun ζ _ => prodRat_quot per M L a g τ ζ⟩
  · cases per
    · exact ((((RatEnds.mk a g).edge_analytic (lin_ne M hζ) L 0).mul
        ((RatEnds.mk a g).edge_analytic (lin_ne M hζ) L (M+2))).differentiableAt.comp ζ
        (lin_differentiable M ζ)).differentiableWithinAt
    · exact (((Inversion.Reorder.Fusion.Twisted.Linear.edge_analytic a L 0 _).mul
        (Inversion.Reorder.Fusion.Twisted.Linear.edge_analytic a L (M+2) _)).differentiableAt.comp ζ
        (lin_differentiable M ζ)).differentiableWithinAt
  · cases per
    · exact mul_ne_zero ((RatEnds.mk a g).edge_ne (lin_ne M hζ) L 0) ((RatEnds.mk a g).edge_ne (lin_ne M hζ) L (M+2))
    · exact mul_ne_zero (Inversion.Reorder.Fusion.Twisted.Linear.edge_ne a (lin_ne M hζ) L 0)
        (Inversion.Reorder.Fusion.Twisted.Linear.edge_ne a (lin_ne M hζ) L (M+2))

theorem scalar_rat_ne (M : ℕ) {u : ℂ} (hu : u.re ≠ 0) : scalarF id M Complex.I u ≠ 0 := by
  have h : (u + ((M+1:ℕ):ℂ)*Complex.I).re = u.re := by simp
  exact mul_ne_zero (fun h0 => hu (by rw [← h]; exact congrArg Complex.re h0)) (fun h0 => hu (congrArg Complex.re h0))

/-- The pass at Δ = 1 is bounded uniformly in its length near every point of the strip. -/
theorem local_rat (M : ℕ) {ζ₀ : ℂ} (h0 : ζ₀ ∈ Inv.offLines 1 {0}) : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n i j,
    ‖passR (localF id (M+1) Complex.I (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ)) n false 0 i j‖ ≤ C := by
  obtain ⟨K,hK,hKU,hKc⟩ := local_compact_nhds ((Inv.offLines_open 1 isClosed_singleton).mem_nhds h0)
  have hX : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨R,-,hR⟩ := pass_bound M (X:=K) (x:=fun s => (s:ℂ).re) (y:=fun s => (s:ℂ).im)
    (Complex.continuous_re.comp continuous_subtype_val) (Complex.continuous_im.comp continuous_subtype_val)
    (fun s => (hKU s.2).1) (fun s => (hKU s.2).2)
  refine ⟨R,?_⟩
  filter_upwards [hK] with ζ hζ n i j
  rw [lin_start]
  exact hR ⟨ζ,hζ⟩ n false i j

variable [∀ L, Nonempty (Sector L (m L))]

/-- (3.14) at Δ = 1 from a double row with regular coefficients. -/
theorem split_rat_of_ring {T : Type} [Fintype T] (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b 1) (ν-1/2) z) (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ t, Reg {v : ℂ | v.re ≠ 0} (A t))
    (hring : ∀ L i ζ y, ζ ∈ Inv.offLines 1 {0} → ζ+y ∈ Inv.offLines 1 {0} → ζ-y ∈ Inv.offLines 1 {0} →
      (ringR per (localF id (M+1) Complex.I (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ))
        (fun t => A t (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ)) l r L (2*1*y)).mulVec
          (liftVector (spinBasis (V L) i)).ofLp =
      (factorRat per M L a g (f L i) 1 (ζ+y) * factorRat per M L a g (f L i) 0 (ζ-y) / denRat per M L a g ζ) •
        (liftVector (spinBasis (V L) i)).ofLp) :
    DifferentiableOn ℂ (dRat b z (M+2)) (Inv.offLines 1 {0}) ∧
    StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD 1 per a g V)) (Inv.offLines 1 {0}) fun n ζ =>
      StringsIX.SplitIX.difference (scale per n.1) (factorRat per M n.1 a g (f n.1 n.2) 0) (factorRat per M n.1 a g (f n.1 n.2) 1)
        (denRat per M n.1 a g) ζ - prodRat per M n.1 a g (f n.1 n.2) ζ * dRat b z (M+2) ζ := by
  have hU := Inv.offLines_open 1 (isClosed_singleton (x:=(0:ℝ)))
  have he : ∃ gL gR θ : ℝ, ∀ᶠ L in atTop, ∀ i, (reduced 1 gL gR θ per L).mulVec (liftVector (spinBasis (V L) i)).ofLp =
      (levelsD 1 per a g V L i:ℂ) • (liftVector (spinBasis (V L) i)).ofLp := by
    have h2 := levels_isotropic h
    cases per
    · exact ⟨a,g,0,h2⟩
    · exact ⟨0,0,a,h2⟩
  obtain ⟨gL,gR,θ,he⟩ := he
  have key := split_localF (V:={v : ℂ | v.re ≠ 0}) (v:=Inversion.Reorder.Fusion.Twisted.Linear.start M) (φ:=id) (M:=M+1)
    (η:=Complex.I) (c:=1) (a:=A) (e:=lineF id (M+1) Complex.I) (f:=dualF id (M+1) Complex.I) (z:=z) (Δ:=1) (b:=b) (ν:=ν)
    (E:=levelsD 1 per a g V) (W:=V) (θ:=fun _ => θ) (gL:=gL) (gR:=gR) (periodic:=per)
    (A₀:=fun n => factorRat per M n.1 a g (f n.1 n.2) 0) (A₁:=fun n => factorRat per M n.1 a g (f n.1 n.2) 1)
    (D:=fun L => denRat per M L a g) (P:=fun n => prodRat per M n.1 a g (f n.1 n.2))
    per l r hU one_ne_zero (fun _ => analyticAt_id) (isOpen_ne_fun Complex.continuous_re continuous_const)
    (lin_differentiable M).continuous (fun ζ hζ => lin_ne M hζ) (fun u hu => scalar_rat_ne (M+1) hu) ha
    (fun n => factors_rat per M n.1 a g ((h n.1).analytic n.2)) (fun ζ hζ L i => by
      filter_upwards [near_both hU hζ] with y hy
      exact hring L i ζ y hζ hy.1 hy.2)
    (fun ζ hζ => by rw [lin_start]; exact rat_bulk M hζ.2 hζ.1 b z 1) (fun ζ₀ h0 => local_rat M h0)
    (inMean_isotropic b h hm (interior_of_limit hν hν' hn) M) hν hν' hn hz he
  have hd (ζ : ℂ) : 1 * centreR (localF id (M+1) Complex.I (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ))
      (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) b z 1 = dRat b z (M+2) ζ := by
    rw [one_mul,lin_start,← dRat_centre]
  simp only [hd] at key
  exact key

/-- **(3.14) for the finite chains at Δ = 1**, D = M + 2, both kinds of ends, every orthonormal joint eigenbasis of the transfer
matrices, with d_D = `dRat`. -/
theorem split_isotropic (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b 1) (ν-1/2) z) (M : ℕ) :
    DifferentiableOn ℂ (dRat b z (M+2)) (Inv.offLines 1 {0}) ∧
    StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD 1 per a g V)) (Inv.offLines 1 {0}) fun n ζ =>
      StringsIX.SplitIX.difference (scale per n.1) (factorRat per M n.1 a g (f n.1 n.2) 0) (factorRat per M n.1 a g (f n.1 n.2) 1)
        (denRat per M n.1 a g) ζ - prodRat per M n.1 a g (f n.1 n.2) ζ * dRat b z (M+2) ζ := by
  have e1 (ζ y : ℂ) : Inversion.Reorder.Fusion.Twisted.Linear.start M ζ + 2*1*y/4 =
      Inversion.Reorder.Fusion.Twisted.Linear.start M (ζ+y) := by
    unfold Inversion.Reorder.Fusion.Twisted.Linear.start; ring
  have e0 (ζ y : ℂ) : Inversion.Reorder.Fusion.Twisted.Linear.start M ζ - 2*1*y/4 =
      Inversion.Reorder.Fusion.Twisted.Linear.start M (ζ-y) := by
    unfold Inversion.Reorder.Fusion.Twisted.Linear.start; ring
  cases per
  · refine split_rat_of_ring h hm hν hν' hn hz M lOpen rOpen (reg_ratEnds (RatEnds.mk a g) (M+1)) fun L i ζ y h2 h1 h0 => ?_
    have hS := ring_ratEnds (RatEnds.mk a g) (M:=M+1) (L:=L) (lin_ne M h2) (s:=2*1*y) (by rw [e0]; exact lin_ne M h0)
    rw [e1,e0] at hS
    exact product_action hS ((RatEnds.mk a g).fused_action (JointZ.rat h).1 L i (lin_ne M h1) 1 (M+1))
      ((RatEnds.mk a g).fused_action (JointZ.rat h).1 L i (lin_ne M h0) 0 (M+1))
  · refine split_rat_of_ring h hm hν hν' hn hz M (fun t => (t,t)) (fun t => (t,t)) (reg_aPer (M+1) a) fun L i ζ y h2 h1 h0 => ?_
    have hS := ring_linear (M+1) a L (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) (2*1*y)
    rw [e1,e0] at hS
    exact product_action hS
      (Inversion.Reorder.Fusion.Twisted.Linear.fused_eigen (lin_ne M h1) (JointZ.lin h L i).1 1 (M+1))
      (Inversion.Reorder.Fusion.Twisted.Linear.fused_eigen (lin_ne M h0) (JointZ.lin h L i).1 0 (M+1))

/-- **(3.14) at Δ = 1 as the two premises on d_D of Theorem A(i), (ii)**: for every D ≥ 2 the function `dRat b z D` is holomorphic
in |Im ζ| < 1, Re ζ ≠ 0, and E|(AB' - A'B)/(2rL h_0h_D) - p_D d_D| → 0 uniformly on the compact subsets. -/
theorem der_dRat (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b 1) (ν-1/2) z) {D : ℕ} (hD : 2 ≤ D) :
    DifferentiableOn ℂ (dRat b z D) (Inv.offLines 1 {0}) ∧
    Inv.EstDer (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => Inv.fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D (fun L => (ends per a g).r * L) (dRat b z D) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨h1,h2⟩ := split_isotropic h hm hν hν' hn hz M
  exact ⟨h1,estDer_isotropic h2⟩

omit [∀ L, Nonempty (Sector L (m L))] in
/-- **d_D(·; b, z) at Δ = 1 is holomorphic for |Im ζ| < 1, Re ζ ≠ 0**, for all real b, z and D ≥ 2. -/
theorem dRat_holomorphic (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) : DifferentiableOn ℂ (dRat b z D) (Inv.offLines 1 {0}) := by
  obtain ⟨ν,m,h0,h1,hm,hn,hz⟩ := exists_density b z 1
  let _ : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  choose V f h using fun L => exists_jointZ (z:=0) (Or.inl (map_zero _)) true L (m L) 1 0 0
  exact (der_dRat h hm h0 h1 hn hz hD).1

end Rational

/-! ### Δ > 1 -/

section Sine
variable {t Δ : ℝ}

theorem sin_start (t a g : ℝ) (M : ℕ) (ζ : ℂ) : (SineEnds.mk t a g).start M ζ = Product.Sine.pt (M+1) t ζ.re ζ.im := by
  unfold SineEnds.start Product.Sine.pt
  conv_lhs => rw [← Complex.re_add_im ζ]
  push_cast
  linear_combination (-(ζ.im:ℂ)/2) * Complex.I_mul_I

theorem trig_start (t a g : ℝ) (M : ℕ) (ζ : ℂ) :
    (SineEnds.mk t a g).start M ζ * Complex.I = Inversion.Reorder.Fusion.Twisted.start M t ζ := by
  have h1 : Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy t = t * Complex.I := rfl
  unfold Inversion.Reorder.Fusion.Twisted.start SineEnds.start
  rw [h1]
  push_cast
  linear_combination (-ζ/2) * Complex.I_mul_I

theorem sin_differentiable (t a g : ℝ) (M : ℕ) : Differentiable ℂ ((SineEnds.mk t a g).start M) := by
  unfold SineEnds.start
  fun_prop

theorem trig_differentiable (t : ℝ) (M : ℕ) : Differentiable ℂ (Inversion.Reorder.Fusion.Twisted.start M t) := by
  unfold Inversion.Reorder.Fusion.Twisted.start
  fun_prop

theorem sin_ne (a g : ℝ) (M : ℕ) {ζ : ℂ} (hζ : ζ ∈ Inv.offLines t {x | Real.sin x = 0}) :
    Real.sin (2*((SineEnds.mk t a g).start M ζ).im) ≠ 0 :=
  (((SineEnds.mk t a g).in_strip M ζ).2 (domain_sin t a g ▸ hζ)).1

theorem trig_ne (M : ℕ) {ζ : ℂ} (hζ : ζ ∈ Inv.offLines t {x | Real.sin x = 0}) :
    Real.sin (Inversion.Reorder.Fusion.Twisted.start M t ζ).re ≠ 0 := by
  rw [Inversion.Reorder.Fusion.Twisted.Trig.start_re]
  exact (domain_trig t hζ).1

/-- The factors of (3.14) at Δ > 1 are holomorphic and the denominator has no zero. -/
theorem factors_sin (per : Bool) (M L : ℕ) (t a g : ℝ) {τ : ℂ → ℂ} (hτ : ∀ u, AnalyticAt ℂ τ u) :
    StringsIX.SplitIX.Factors (Inv.offLines t {x | Real.sin x = 0}) (factorSin per M L t a g τ 0) (factorSin per M L t a g τ 1)
      (denSin per M L t a g) (prodSin per M L t a g τ) := by
  have hr : ∀ u, AnalyticAt ℂ (SineEnds.rescale L τ) u := fun u =>
    analyticAt_const.mul ((hτ _).comp (by fun_prop : AnalyticAt ℂ (fun z => z*Complex.I) u))
  have hs (i : ℕ) : DifferentiableOn ℂ (factorSin per M L t a g τ i) (Inv.offLines t {x | Real.sin x = 0}) := fun ζ hζ => by
    cases per
    · exact (((SineEnds.mk t a g).spec_analytic (sin_ne a g M hζ) hr L i (M+2)).differentiableAt.comp ζ
        (sin_differentiable t a g M ζ)).differentiableWithinAt
    · exact ((Inversion.Reorder.Fusion.Twisted.Trig.spec_analytic t a (trig_ne M hζ) hτ L i (M+2)).differentiableAt.comp ζ
        (trig_differentiable t M ζ)).differentiableWithinAt
  refine ⟨hs 0,hs 1,fun ζ hζ => ?_,fun ζ hζ => ?_,fun ζ _ => prodSin_quot per M L t a g τ ζ⟩
  · cases per
    · exact ((((SineEnds.mk t a g).edge_analytic (sin_ne a g M hζ) L 0).mul
        ((SineEnds.mk t a g).edge_analytic (sin_ne a g M hζ) L (M+2))).differentiableAt.comp ζ
        (sin_differentiable t a g M ζ)).differentiableWithinAt
    · exact (((Inversion.Reorder.Fusion.Twisted.Trig.edge_analytic t a L 0 _).mul
        (Inversion.Reorder.Fusion.Twisted.Trig.edge_analytic t a L (M+2) _)).differentiableAt.comp ζ
        (trig_differentiable t M ζ)).differentiableWithinAt
  · cases per
    · exact mul_ne_zero ((SineEnds.mk t a g).edge_ne (sin_ne a g M hζ) L 0)
        ((SineEnds.mk t a g).edge_ne (sin_ne a g M hζ) L (M+2))
    · exact mul_ne_zero (Inversion.Reorder.Fusion.Twisted.Trig.edge_ne t a (trig_ne M hζ) L 0)
        (Inversion.Reorder.Fusion.Twisted.Trig.edge_ne t a (trig_ne M hζ) L (M+2))

theorem scalar_sin_ne (M : ℕ) (t : ℝ) {u : ℂ} (hu : Real.sin (2*u.im) ≠ 0) : scalarF Complex.sinh M (t:ℂ) u ≠ 0 := by
  have h1 := Inversion.Reorder.Sine.sin_half hu
  have h : (u + ((M+1:ℕ):ℂ)*(t:ℂ)).im = u.im := by simp
  exact mul_ne_zero (SineEnds.sinh_ne_im (by rwa [h])) (SineEnds.sinh_ne_im h1)

/-- The pass at Δ > 1 is bounded uniformly in its length near every point of the strip. -/
theorem local_sin (a g : ℝ) (M : ℕ) {ζ₀ : ℂ} (h0 : ζ₀ ∈ Inv.offLines t {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n i j,
      ‖passR (localF Complex.sinh (M+1) (t:ℂ) ((SineEnds.mk t a g).start M ζ)) n false 0 i j‖ ≤ C := by
  obtain ⟨K,hK,hKU,hKc⟩ := local_compact_nhds ((Inv.offLines_open t closed_sin).mem_nhds h0)
  have hX : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hp := sine_interior ((abs_nonneg _).trans_lt h0.1) M
  obtain ⟨H,hH,hh⟩ := Product.Sine.compact_operator (M:=M) (X:=K) (a:=fun _ => t) (x:=fun s => (s:ℂ).re)
    (y:=fun s => (s:ℂ).im) continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val)
    (fun s => (hKU s.2).1) (fun s => (domain_trig t (hKU s.2)).1)
  obtain ⟨R,hR⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖Step61.Site.Fusion.Spin.wt (M+1) (t:ℂ) p.1.val /
      Step61.Site.Fusion.Spin.wt (M+1) (t:ℂ) p.2.val‖)).bddAbove
  have hr (i j : Fin (M+2)) : ‖Step61.Site.Fusion.Spin.wt (M+1) (t:ℂ) i.val /
      Step61.Site.Fusion.Spin.wt (M+1) (t:ℂ) j.val‖ ≤ |R| :=
    (hR (Set.mem_range_self (i,j))).trans (le_abs_self R)
  have o : Product.ScalarQuotient.Coord (M+1) := ⟨(1,0),fun h => one_ne_zero (congrArg Prod.fst h)⟩
  refine ⟨|R| * H,?_⟩
  filter_upwards [hK] with ζ hζ n i j
  rw [sin_start,PairAxis.passR_sinh,← StringsIX.Resonance.Opp.normal_P]
  refine Inversion.Reorder.Interior.norm_pair_of_U
    (d:=StringsIX.Resonance.Opp.bare (M+1) (t:ℂ) (Product.Sine.pt (M+1) t ζ.re ζ.im)) hp rfl (Product.order false n)
    (fun i j a c => ?_) (abs_nonneg R) hr i j
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh ⟨ζ,hζ⟩ n (Product.order false n) i j a c o o)

variable [∀ L, Nonempty (Sector L (m L))]

/-- The function d_D of Δ = cosh t > 1, D = M + 2, with the spectral argument of StringsIX. -/
def centreSin (b z t : ℝ) (M : ℕ) (ζ : ℂ) : ℂ :=
  -Complex.I * centreR (localF Complex.sinh (M+1) (t:ℂ) ((SineEnds.mk t 0 0).start M ζ))
    (lineF Complex.sinh (M+1) (t:ℂ)) (dualF Complex.sinh (M+1) (t:ℂ)) b z (Real.cosh t)

theorem centreSin_arcosh (hΔ : 1 < Δ) (b z : ℝ) (M : ℕ) (ζ : ℂ) :
    centreSin b z (Real.arcosh Δ) M ζ = dSin hΔ b z (M+2) ζ := by
  rw [centreSin,dSin_centre,sin_start,Real.cosh_arcosh hΔ.le]

/-- (3.14) at Δ = cosh t > 1 from a double row with regular coefficients. -/
theorem split_sin_of_ring {T : Type} [Fintype T] (ht : 0 < t) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L))
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cosh t)) (ν-1/2) z) (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ s, Reg {v : ℂ | Real.sin (2*v.im) ≠ 0} (A s))
    (hring : ∀ L i ζ y, ζ ∈ Inv.offLines t {x | Real.sin x = 0} → ζ+y ∈ Inv.offLines t {x | Real.sin x = 0} →
      ζ-y ∈ Inv.offLines t {x | Real.sin x = 0} →
      (ringR per (localF Complex.sinh (M+1) (t:ℂ) ((SineEnds.mk t a g).start M ζ))
        (fun s => A s ((SineEnds.mk t a g).start M ζ)) l r L (2*(-Complex.I)*y)).mulVec
          (liftVector (spinBasis (V L) i)).ofLp =
      (factorSin per M L t a g (f L i) 1 (ζ+y) * factorSin per M L t a g (f L i) 0 (ζ-y) / denSin per M L t a g ζ) •
        (liftVector (spinBasis (V L) i)).ofLp) :
    DifferentiableOn ℂ (centreSin b z t M) (Inv.offLines t {x | Real.sin x = 0}) ∧
    StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
      (Inv.offLines t {x | Real.sin x = 0}) fun n ζ => StringsIX.SplitIX.difference (scale per n.1)
        (factorSin per M n.1 t a g (f n.1 n.2) 0) (factorSin per M n.1 t a g (f n.1 n.2) 1) (denSin per M n.1 t a g) ζ -
        prodSin per M n.1 t a g (f n.1 n.2) ζ * centreSin b z t M ζ := by
  have hU := Inv.offLines_open t closed_sin
  have he : ∃ gL gR θ : ℝ, ∀ᶠ L in atTop, ∀ i,
      (reduced (Real.cosh t) gL gR θ per L).mulVec (liftVector (spinBasis (V L) i)).ofLp =
        (levelsD (Real.cosh t) per a g V L i:ℂ) • (liftVector (spinBasis (V L) i)).ofLp := by
    have h2 := (eventually_ge_atTop 2).mono fun L hL => levels_easyAxis ht h hL
    cases per
    · exact ⟨a,g,0,h2⟩
    · exact ⟨0,0,a,h2⟩
  obtain ⟨gL,gR,θ,he⟩ := he
  exact split_localF (V:={v : ℂ | Real.sin (2*v.im) ≠ 0}) (v:=(SineEnds.mk t a g).start M) (φ:=Complex.sinh) (M:=M+1)
    (η:=(t:ℂ)) (c:=-Complex.I) (a:=A) (e:=lineF Complex.sinh (M+1) (t:ℂ)) (f:=dualF Complex.sinh (M+1) (t:ℂ)) (z:=z)
    (Δ:=Real.cosh t) (b:=b) (ν:=ν) (E:=levelsD (Real.cosh t) per a g V) (W:=V) (θ:=fun _ => θ) (gL:=gL) (gR:=gR) (periodic:=per)
    (A₀:=fun n => factorSin per M n.1 t a g (f n.1 n.2) 0) (A₁:=fun n => factorSin per M n.1 t a g (f n.1 n.2) 1)
    (D:=fun L => denSin per M L t a g) (P:=fun n => prodSin per M n.1 t a g (f n.1 n.2))
    per l r hU (neg_ne_zero.mpr Complex.I_ne_zero) (fun _ => by fun_prop)
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const)
    (sin_differentiable t a g M).continuous (fun ζ hζ => sin_ne a g M hζ) (fun u hu => scalar_sin_ne (M+1) t hu) ha
    (fun n => factors_sin per M n.1 t a g ((h n.1).analytic n.2)) (fun ζ hζ L i => by
      filter_upwards [near_both hU hζ] with y hy
      exact hring L i ζ y hζ hy.1 hy.2)
    (fun ζ hζ => by rw [sin_start]; exact sine_bulk M hζ.1 (domain_trig t hζ).1 b z (Real.cosh t))
    (fun ζ₀ h0 => local_sin a g M h0)
    (inMean_easyAxis ht b h hm (interior_of_limit hν hν' hn) M) hν hν' hn hz he

/-- (3.14) at Δ = cosh t > 1 for both kinds of ends. -/
theorem split_sinh (ht : 0 < t) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L))
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cosh t)) (ν-1/2) z) (M : ℕ) :
    DifferentiableOn ℂ (centreSin b z t M) (Inv.offLines t {x | Real.sin x = 0}) ∧
    StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
      (Inv.offLines t {x | Real.sin x = 0}) fun n ζ => StringsIX.SplitIX.difference (scale per n.1)
        (factorSin per M n.1 t a g (f n.1 n.2) 0) (factorSin per M n.1 t a g (f n.1 n.2) 1) (denSin per M n.1 t a g) ζ -
        prodSin per M n.1 t a g (f n.1 n.2) ζ * centreSin b z t M ζ := by
  have e1 (ζ y : ℂ) : (SineEnds.mk t a g).start M ζ + 2*(-Complex.I)*y/4 = (SineEnds.mk t a g).start M (ζ+y) := by
    unfold SineEnds.start; ring
  have e0 (ζ y : ℂ) : (SineEnds.mk t a g).start M ζ - 2*(-Complex.I)*y/4 = (SineEnds.mk t a g).start M (ζ-y) := by
    unfold SineEnds.start; ring
  cases per
  · refine split_sin_of_ring ht h hm hν hν' hn hz M lOpen rOpen (reg_sineEnds (SineEnds.mk t a g) ht (M+1))
      fun L i ζ y h2 h1 h0 => ?_
    have hS := ring_sineEnds (SineEnds.mk t a g) (M:=M+1) (L:=L) ht (sin_ne a g M h2) (s:=2*(-Complex.I)*y)
      (by rw [e0]; exact Inversion.Reorder.Sine.sin_half (sin_ne a g M h0))
    rw [e1,e0] at hS
    exact product_action hS ((SineEnds.mk t a g).fused_action (JointZ.sine ht h).1 L i (sin_ne a g M h1) 1 (M+1))
      ((SineEnds.mk t a g).fused_action (JointZ.sine ht h).1 L i (sin_ne a g M h0) 0 (M+1))
  · refine split_sin_of_ring ht h hm hν hν' hn hz M (fun s => (s,s)) (fun s => (s,s)) (reg_aPer (M+1) a)
      fun L i ζ y h2 h1 h0 => ?_
    have hS := ring_trig (M+1) a L t ((SineEnds.mk t a g).start M ζ) (2*(-Complex.I)*y)
    rw [e1,e0,trig_start,trig_start,trig_start] at hS
    exact product_action hS
      (Inversion.Reorder.Fusion.Twisted.Trig.fused_eigen (trig_ne M h1) ((JointZ.trig ht h).1 L i).1 1 (M+1))
      (Inversion.Reorder.Fusion.Twisted.Trig.fused_eigen (trig_ne M h0) ((JointZ.trig ht h).1 L i).1 0 (M+1))

/-- **(3.14) for the finite chains at Δ > 1**, D = M + 2, both kinds of ends, every orthonormal joint eigenbasis of the transfer
matrices, with d_D = `dSin`. -/
theorem split_easyAxis (hΔ : 1 < Δ) (h : ∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L))
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) (M : ℕ) :
    DifferentiableOn ℂ (dSin hΔ b z (M+2)) (Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) ∧
    StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD (Real.cosh (Real.arcosh Δ)) per a g V))
      (Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) fun n ζ => StringsIX.SplitIX.difference (scale per n.1)
        (factorSin per M n.1 (Real.arcosh Δ) a g (f n.1 n.2) 0) (factorSin per M n.1 (Real.arcosh Δ) a g (f n.1 n.2) 1)
        (denSin per M n.1 (Real.arcosh Δ) a g) ζ -
        prodSin per M n.1 (Real.arcosh Δ) a g (f n.1 n.2) ζ * dSin hΔ b z (M+2) ζ := by
  have key := split_sinh (Real.arcosh_pos hΔ) h hm hν hν' hn (by rwa [Real.cosh_arcosh hΔ.le]) M
  rw [show centreSin b z (Real.arcosh Δ) M = dSin hΔ b z (M+2) from funext (centreSin_arcosh hΔ b z M)] at key
  exact key

/-- **(3.14) at Δ > 1 as the two premises on d_D of Theorem A(i), (ii)**: for every D ≥ 2 the function `dSin hΔ b z D` is
holomorphic in |Im ζ| < arcosh Δ, sin Re ζ ≠ 0, and E|(AB' - A'B)/(2rL h_0h_D) - p_D d_D| → 0 uniformly on the compact subsets. -/
theorem der_dSin (hΔ : 1 < Δ) (h : ∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L))
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) {D : ℕ} (hD : 2 ≤ D) :
    DifferentiableOn ℂ (dSin hΔ b z D) (Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) ∧
    Inv.EstDer (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D (fun L => (ends per a g).r * L)
      (dSin hΔ b z D) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨h1,h2⟩ := split_easyAxis hΔ h hm hν hν' hn hz M
  have h3 := estDer_easyAxis h2
  rw [Real.cosh_arcosh hΔ.le] at h3
  exact ⟨h1,h3⟩

omit [∀ L, Nonempty (Sector L (m L))] in
/-- **d_D(·; b, z) for Δ > 1 is holomorphic for |Im ζ| < arcosh Δ, sin Re ζ ≠ 0**, for all real b, z and D ≥ 2. -/
theorem dSin_holomorphic (hΔ : 1 < Δ) (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    DifferentiableOn ℂ (dSin hΔ b z D) (Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) := by
  obtain ⟨ν,m,h0,h1,hm,hn,hz⟩ := exists_density b z Δ
  let _ : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  choose V f h using fun L => exists_jointZ (z:=Complex.I) (Or.inr Complex.conj_I) true L (m L) (Real.arcosh Δ) 0 0
  exact (der_dSin hΔ h hm h0 h1 hn hz hD).1

end Sine

#print axioms split_isotropic
#print axioms der_dRat
#print axioms split_easyAxis
#print axioms der_dSin
#print axioms dRat_holomorphic
#print axioms dSin_holomorphic
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end

import AnnalsGibbs.ClaudeTBAMainHc
import AnnalsGibbs.ClaudeTBAMomEx

/-!
The passage between the statements of `ClaudeTBAMainH` and those of the library: the functions I_D, the measures (1.6) on the
circle, the invariance under conjugation, and Theorem A(i), (ii) for Δ ≥ 1 in the coordinates of ℂ/pℤ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Main
open Raw Axis Lim Asg Ang
open scoped LogQuad

/-! ### The functions I_D -/

/-- The data (3.16) determine I(x,y) for |y| < c. -/
theorem NormalData.unique {c : ℝ} (hc : 0 < c) {X : ℝ → ℝ} {I J : ℝ → ℝ → ℝ} (h1 : NormalData c X I) (h2 : NormalData c X J)
    (x : ℝ) {y : ℝ} (hy : |y| < c) : I x y = J x y := by
  have h3 : ∀ {y : ℝ}, |y| < c → HasDerivAt (fun y => I x y - J x y) 0 y := fun {y} hy => by
    have h := Smooth.cauchy_holo hc (X := fun _ => 0) (r := fun _ => 0) (fun w _ => differentiableAt_const _)
      (fun _ => Complex.ofReal_zero.symm) (J := fun w : ℂ => I w.re w.im - J w.re w.im)
      (InnerProductSpace.HarmonicOnNhd.sub h1.harm h2.harm) (fun x => by simp [h1.zero, h2.zero])
      (fun x => by
        have h5 : HasDerivAt (fun y => I x y - J x y) (π * X x - π * X x) 0 := (h1.normal x).fun_sub (h2.normal x)
        rw [sub_self] at h5
        simpa using h5) x hy
    simpa using h
  have h4 : ∀ {y : ℝ}, y ∈ Ioo (-c) c → |y| < c := fun h => abs_lt.2 h
  have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (h3 (h4 hy)).differentiableAt.differentiableWithinAt) (fun y hy => (h3 (h4 hy)).deriv) (abs_lt.1 hy)
    (show (0:ℝ) ∈ Ioo (-c) c from ⟨by linarith, hc⟩)
  simp only [h1.zero, h2.zero, sub_self] at h5
  linarith

section Congr
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- `LogLimit` depends on the limit only in the open strip. -/
theorem LogLimit.congr {N : ℕ → ℕ} {c : ℝ} {A : ∀ n, Ω n → ℝ × ℝ → ℂ} {g g' : ℝ × ℝ → ℝ} (h : LogLimit P N c A g)
    (hg : ∀ q : ℝ × ℝ, |q.2| < c → g q = g' q) : LogLimit P N c A g' := by
  intro K hK hc ε hε
  refine (h K hK hc ε hε).congr fun n => lintegral_congr fun ω => ?_
  congr 1
  ext q
  exact and_congr_right fun hq => by rw [hg q (hc q hq)]

end Congr

/-! ### The measures -/

section Pull
variable {X X' Y ι : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]

/-- The string measure for a measure space that is the image of another one. -/
theorem strT_pull {μ : Measure X} {μ' : Measure X'} {g : X' → X} (hg : MeasurePreserving g μ' μ) (n : ι → ℕ)
    {pt : ι → ℕ → X → Y} (hp : ∀ i k, Measurable (pt i k)) {ρ : ι → X → ℝ} (hρ : ∀ i, 1 ≤ n i → Measurable (ρ i)) :
    strT μ n pt ρ = strT μ' n (fun i k x => pt i k (g x)) (fun i x => ρ i (g x)) := by
  unfold strT
  congr 1
  funext i
  refine Finset.sum_congr rfl fun k hk => ?_
  have hi : Measurable (ρ i) := hρ i (by have := Finset.mem_Icc.1 hk; omega)
  ext s hs
  change (Measure.map (pt i k) _) s = (Measure.map (pt i k ∘ g) (μ'.withDensity fun x => ENNReal.ofReal (ρ i (g x)))) s
  rw [Measure.map_apply (hp i k) hs, Measure.map_apply ((hp i k).comp hg.measurable) hs, withDensity_apply _ (hp i k hs),
    withDensity_apply _ ((hp i k).comp hg.measurable hs)]
  exact (hg.setLIntegral_comp_preimage (hp i k hs) hi.ennreal_ofReal).symm

/-- The interval (0, 2π] is mapped to the circle. -/
theorem mk_preserving : MeasurePreserving (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc 0 (2 * π))) volume := by
  have h := AddCircle.measurePreserving_mk (2 * π) 0
  rwa [zero_add] at h

end Pull

namespace Regime

/-- (1.6) as a measure of the library. -/
theorem target_eq (R : Regime) {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) :
    R.target u θ ρ = strT (volume.restrict R.X) u (fun i k x => x + (θ i k : ℂ) * Complex.I) ρ := rfl

theorem pt_meas {ι : Type*} (θ : ι → ℕ → ℝ) (i : ι) (k : ℕ) : Measurable fun x : ℝ => (x : ℂ) + (θ i k : ℂ) * Complex.I := by
  fun_prop

/-! ### Conjugation -/

theorem ConjInv.line {Ω : ℕ → Type*} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} (h : rational.ConjInv w) (n : ℕ)
    (ω : Ω n) : ∃ σ : Equiv.Perm (Fin (m n ω)), ∀ i, toSph (w n ω (σ i)) = OnePoint.map (starRingEnd ℂ) (toSph (w n ω i)) := by
  obtain ⟨σ, hσ⟩ := h n ω
  refine ⟨σ, fun i => ?_⟩
  rcases h1 : w n ω i with x | a
  · obtain ⟨k, hk⟩ := (hσ i).1 x h1
    have e1 : starRingEnd ℂ x + k * rational.p = starRingEnd ℂ x := by
      change starRingEnd ℂ x + k * (0:ℂ) = _
      rw [mul_zero, add_zero]
    have hk' : w n ω (σ i) = .inl (starRingEnd ℂ x) := hk.trans (congrArg Sum.inl e1)
    exact (congrArg toSph hk').trans rfl
  · exact (congrArg toSph ((hσ i).2 a h1)).trans rfl

theorem coe_add_int (x : ℝ) (k : ℤ) : ((x + k * (2 * π) : ℝ) : Circ) = (x : Circ) := by
  rw [← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

theorem ConjInv.circ {Δ : ℝ} {Ω : ℕ → Type*} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
    (h : (trigonometric Δ).ConjInv w) (n : ℕ) (ω : Ω n) :
    ∃ σ : Equiv.Perm (Fin (m n ω)), ∀ i, cyl (w n ω (σ i)) = conjCyl (cyl (w n ω i)) := by
  obtain ⟨σ, hσ⟩ := h n ω
  refine ⟨σ, fun i => ?_⟩
  rcases h1 : w n ω i with x | a
  · obtain ⟨k, hk⟩ := (hσ i).1 x h1
    refine (congrArg cyl hk).trans ?_
    have e1 : (starRingEnd ℂ x + k * (trigonometric Δ).p).re = x.re + k * (2 * π) := by
      change (starRingEnd ℂ x + k * ((2 * π : ℝ) : ℂ)).re = _; simp
    have e2 : (starRingEnd ℂ x + k * (trigonometric Δ).p).im = -x.im := by
      change (starRingEnd ℂ x + k * ((2 * π : ℝ) : ℂ)).im = _; simp
    change (Sum.inl ((((starRingEnd ℂ x + k * (trigonometric Δ).p).re : ℝ) : Circ),
      (starRingEnd ℂ x + k * (trigonometric Δ).p).im) : Cyl) = .inl (((x.re : ℝ) : Circ), -x.im)
    rw [e1, e2, coe_add_int]
  · exact (congrArg cyl ((hσ i).2 a h1)).trans rfl

theorem ConjInv.plane {α : ℝ} {Ω : ℕ → Type*} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
    (h : (hyperbolic α).ConjInv w) (n : ℕ) (ω : Ω n) :
    ∃ σ : Equiv.Perm (Fin (m n ω)), ∀ i, cylP (w n ω (σ i)) = reflCyl (cylP (w n ω i)) := by
  obtain ⟨σ, hσ⟩ := h n ω
  refine ⟨σ, fun i => ?_⟩
  rcases h1 : w n ω i with x | a
  · obtain ⟨k, hk⟩ := (hσ i).1 x h1
    refine (congrArg cylP hk).trans ?_
    have e1 : (starRingEnd ℂ x + k * (hyperbolic α).p).im = -x.im + k * (2 * π) := by
      change (starRingEnd ℂ x + k * (((2 * π : ℝ) : ℂ) * Complex.I)).im = _; simp
    have e2 : (starRingEnd ℂ x + k * (hyperbolic α).p).re = x.re := by
      change (starRingEnd ℂ x + k * (((2 * π : ℝ) : ℂ) * Complex.I)).re = _; simp
    change (Sum.inl ((((starRingEnd ℂ x + k * (hyperbolic α).p).im : ℝ) : Circ),
      (starRingEnd ℂ x + k * (hyperbolic α).p).re) : Cyl) = .inl (-((x.im : ℝ) : Circ), x.re)
    rw [e1, e2, coe_add_int, AddCircle.coe_neg]
  · exact (congrArg cylP ((hσ i).2 a h1)).trans rfl

/-- The number of roots, counted by the length. -/
theorem RootNumber.shift {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {ν : ℝ} (h : RootNumber P e m ν) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun L => P (L-2) {ω | ε ≤ |(m (L-2) ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 2).1 ((h ε hε).congr fun n => ?_)
  rfl

/-! ### Theorem A(i) from the weak convergence on the sphere -/

section Weak
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {ι : Type*} [Countable ι] {u : ι → ℕ} {θ : ι → ℕ → ℝ}

/-- Δ = 1. -/
theorem roots_line {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} {ρ : ι → ℝ → ℝ} (hD : Dn volume u ρ)
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ p, f p ∂(rootM (e.r * L) (fun i => toSph (w (L-2) ω i))) -
        ∫ p, f p ∂(strT volume u (fun i k (x : ℝ) => (((x:ℂ) + (θ i k : ℂ) * Complex.I : ℂ) : OnePoint ℂ)) ρ)|}) atTop (𝓝 0)) :
    rational.RootsConverge P e w (rational.target u θ ρ) := by
  have hT : rational.target u θ ρ = strT volume u (fun i k (x : ℝ) => (x:ℂ) + (θ i k : ℂ) * Complex.I) ρ := by
    rw [target_eq]; congr 1; exact Measure.restrict_univ
  have hψ : Continuous fun x : ℂ => (x : OnePoint ℂ) := OnePoint.continuous_coe
  haveI : IsFiniteMeasure (rational.target u θ ρ) := by rw [hT]; exact strT_finite hD (pt_meas θ)
  refine rootsConverge_of (R := rational) (ψ := fun x => (x : OnePoint ℂ)) hψ OnePoint.isOpenEmbedding_coe.isOpenMap
    (fun x y hxy => ⟨0, ?_⟩) (ξ := toSph) (fun _ => rfl) (fun a x hx => OnePoint.infty_ne_coe x hx) fun f ε hε => ?_
  · rw [OnePoint.coe_injective hxy, Int.cast_zero, zero_mul, add_zero]
  · refine ((tendsto_add_atTop_iff_nat 2).2 (h f hε)).congr fun n => ?_
    simp only [integral_rootM _ _ f.continuous.measurable, hT, ← strT_map volume u ρ (pt_meas θ) hψ.measurable,
      integral_map hψ.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl

/-- The points of ℂ/2πℤ on the sphere, w ↦ e^{iw}. -/
def sphT (x : ℂ) : OnePoint ℂ := sphC (((x.re : ℝ) : Circ), x.im)

theorem sphT_cont : Continuous sphT := sphC_cont.comp
  (((AddCircle.continuous_mk' (2 * π)).comp Complex.continuous_re).prodMk Complex.continuous_im)

theorem sphT_open : IsOpenMap sphT := by
  have h1 : IsOpenMap fun q : ℝ × ℝ => (((q.1 : ℝ) : Circ), q.2) :=
    QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id
  exact sphC_open.comp (h1.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap)

theorem sphT_fib {Δ : ℝ} (x y : ℂ) (h : sphT x = sphT y) : ∃ k : ℤ, y = x + k * (trigonometric Δ).p := by
  have h1 := Sum.inl_injective (zeta_inl (c := .inl (((x.re : ℝ) : Circ), x.im)) h)
  obtain ⟨k, hk⟩ := coe_eq (Prod.ext_iff.1 h1).1
  refine ⟨k, Complex.ext ?_ ?_⟩
  · change y.re = (x + k * ((2 * π : ℝ) : ℂ)).re
    simpa using hk.symm
  · change y.im = (x + k * ((2 * π : ℝ) : ℂ)).im
    simpa using (Prod.ext_iff.1 h1).2.symm

/-- Δ > 1. -/
theorem roots_circ {Δ : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ρ : ι → Circ → ℝ} (hD : Dn volume u ρ)
    (hρ : ∀ i, 1 ≤ u i → Measurable (ρ i))
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ w (L-2) ω)) -
        ∫ q, f (zeta q) ∂(strT volume u (fun i k x => (Sum.inl (x, θ i k) : Cyl)) ρ)|}) atTop (𝓝 0)) :
    (trigonometric Δ).RootsConverge P e w ((trigonometric Δ).target u θ fun i x => ρ i (x : Circ)) := by
  set μ : Measure ℂ := (trigonometric Δ).target u θ fun i x => ρ i (x : Circ) with hμ
  let κ : ℂ → Cyl := fun x => .inl (((x.re : ℝ) : Circ), x.im)
  have hκ : Measurable κ := measurable_inl.comp ((AddCircle.measurable_mk'.comp Complex.measurable_re).prodMk
    Complex.measurable_im)
  have hT : μ.map κ = strT volume u (fun i k x => (Sum.inl (x, θ i k) : Cyl)) ρ := by
    rw [hμ, target_eq, strT_map _ u _ (pt_meas θ) hκ, strT_pull mk_preserving u (fun i k => by fun_prop) hρ]
    congr 1
    funext i k x
    change (Sum.inl ((((x + (θ i k : ℂ) * Complex.I).re : ℝ) : Circ), (x + (θ i k : ℂ) * Complex.I).im) : Cyl) = _
    simp
  haveI : IsFiniteMeasure μ := by
    haveI : IsFiniteMeasure (μ.map κ) := by rw [hT]; exact strT_finite hD fun i k => by fun_prop
    exact Measure.isFiniteMeasure_of_map hκ.aemeasurable
  refine rootsConverge_of (R := trigonometric Δ) sphT_cont sphT_open sphT_fib (ξ := fun i => zeta (cyl i)) (fun _ => rfl)
    (fun a x hx => ?_) fun f ε hε => ?_
  · cases zeta_inl (c := .inr a) hx
  · refine ((tendsto_add_atTop_iff_nat 2).2 (h f hε)).congr fun n => ?_
    have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    simp only [integral_rootM _ _ hm, ← hT, integral_map hκ.aemeasurable hm.aestronglyMeasurable]
    rfl

end Weak

end Regime

#print axioms Regime.roots_line
#print axioms Regime.roots_circ
#print axioms NormalData.unique
#print axioms strT_pull
#print axioms Regime.ConjInv.plane
end XXZ.AnnalsGibbs.TBA.Main
end

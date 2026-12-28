import AFZPlane
import AFZAxis

/-! Use the same Gibbs laws and Baxter bases as the local count theorems
in Bridge.SixChainIso/Axis/Plane/Rat/Large. In this version the excluded
mass is estimated at fixed chain ends before passing to all the laws. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Lines LinesAxis Lim Axis Seg Asg Plane EndChart
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open Gibbs.Bond (pressure)
open scoped LogQuad
set_option linter.ambiguousOpen false

theorem tight_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, ∀ j, 1 ≤ j →
      EndpointTight rational P (e.conv J neg 0)
        (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2)
          (rational.Q (w n i)) j) := by
  have hc := number_limit hJ B (hz.congr_of_eventuallyEq (.of_forall fun y => pressP_isotropic hl b y))
  have hw' : ∀ n, (ruleZ model_rational).Admits (B n) (w n) := fun n => ruleZ_admits model_rational (B n) (hw n)
  intro P hP j hj
  simp only [posAxis_eq]
  refine run_tight hJ B hw' hν0.le hν1 hc (A := fun d L x => posE rational d L (rational.Q x.2) j)
    (coversEnds_rational _) (fun C _ k => ?_) P hP
  exact small_isotropicC hl hT hν0 hν1 hz C hj _ k

#print axioms tight_isotropic

theorem tight_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, ∀ j, 1 ≤ j →
      EndpointTight (trigonometric Δ) P (e.conv J neg 0)
        (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2)
          ((trigonometric Δ).Q (w n i)) j) := by
  have hc := number_limit hJ B (hz.congr_of_eventuallyEq (.of_forall fun y => pressP_easyAxis hΔ hl b y))
  have hw' : ∀ n, (ruleZ (model_trigonometric hΔ)).Admits (B n) (w n) := fun n =>
    ruleZ_admits (model_trigonometric hΔ) (B n) (hw n)
  intro P hP j hj
  simp only [posAxis_eq]
  refine run_tight hJ B hw' hν0.le hν1 hc (A := fun d L x => posE (trigonometric Δ) d L ((trigonometric Δ).Q x.2) j)
    (coversEnds_trigonometric Δ _) (fun C _ k => ?_) P hP
  exact small_easyAxisC hΔ hl hT hν0 hν1 hz C hj _ k

#print axioms tight_easyAxis

theorem tight_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, ∀ j : {j // Main.Listed α j},
      EndpointTight (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2)
          ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j) := by
  have hz := field_deriv h0 h hS hd
  have hL := inf_of_irrational h0 h hi
  have hc := number_limit hJ B hz
  have hw' : ∀ n, (rulePlane (anyRule (π*α))).Admits (B n) (w n) := fun n => rulePlane_admits _ (B n) (any_admits (B n) (hw n))
  intro P hP j
  simp only [posPlane_eq]
  refine run_tight hJ B hw' hν0.le hν1 hc (A := fun d L x => planeE α d L ((hyperbolic α).Q x.2) x.1 j)
    (coversEnds_hyperbolic α _) (fun C _ k => ?_) P hP
  exact small_ordinaryC hν0 hν1 hz C hL j.2.1 le_top _ k

#print axioms tight_irrational

theorem tight_rational {α : ℝ} {p s : ℕ} (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2)
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, PresetRoots p s (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, ∀ j : {j // Main.Listed α j},
      EndpointTight (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2)
          ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j) := by
  obtain ⟨K, m, hK, hs, hm, hsK, rfl, rfl⟩ := Rational.model_of hps hα h0 h
  have hn : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Lines.sinh_ne h0 (by linarith)
  have hz := field_deriv h0 h hS hd
  have hc := number_limit hJ B hz
  have hw' : ∀ n, (rulePlane (presetRule m.p m.hs hn Rel.rellich_sector)).Admits (B n) (w n) := fun n =>
    rulePlane_admits _ (B n) (hw n)
  intro P hP j
  simp only [posPlane_eq]
  refine run_tight hJ B hw' hν0.le hν1 hc (A := fun d L x => planeE α d L ((hyperbolic α).Q x.2) x.1 j)
    (coversEnds_hyperbolic α _) (fun C _ k => ?_) P hP
  exact small_rationalC hν0 hν1 hz C hK j.2 _ k

#print axioms tight_rational

variable {α : ℝ} {J h' : ℝ} {e : Boundary}

theorem tight_irrational_large (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    ∀ P ∈ Laws B b z ν, ∀ j : {j // Main.Listed (1-α) j},
      EndpointTight (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2)
          ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hi' : Irrational (1-α) := by simpa using hi.natCast_sub 1
  have hw' : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) :=
    fun n i => (line_mirror (B n) i).1 (hw n i)
  intro P hP j
  exact tight_large B (w := w) (tight_irrational h3 h4 hi' hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw' hν0 hν1 hd
    P (laws_recast B hP) j)

#print axioms tight_irrational_large

theorem tight_rational_large {p s : ℕ} (hps : p.Coprime s) (hα : 1 - α = p / s) (h1 : 1/2 < α) (h2 : α < 1)
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hJ : J ≠ 0)
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, PresetRoots p s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    ∀ P ∈ Laws B b z ν, ∀ j : {j // Main.Listed (1-α) j},
      EndpointTight (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2)
          ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  intro P hP j
  exact tight_large B (w := w) (tight_rational hps hα h3 h4 hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw hν0 hν1 hd
    P (laws_recast B hP) j)

#print axioms tight_rational_large


end XXZ.AnnalsGibbs.TBA.Bridge.Six
end

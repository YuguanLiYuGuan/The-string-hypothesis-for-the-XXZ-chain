import Bridge.Premises
import AnnalsGibbs.ClaudeTBARes9

/-!
Interface with StringsIX: (5.23) in the form `Ang.LimitDp` for the prescribed eigenvectors and Baxter polynomials of the chain.

`strip.logarithmic_limit` is (5.23) at one point w, in probability, with 𝒫 expressed by the local means μ_0, μ_s.  If (P3) holds
at the last row and μ_0 - μ_s is given by (5.24), then 𝒫 is the function `calP` of (5.21), and convergence in probability at
almost every w gives convergence in measure on compact sets (`limitDp_preset`).  Premises on the chain: Rellich's theorem,
clustering near the given z, (P3) at the last row (`hmid`) and (5.24) (`h524`); all four are proved (`Rel.rellich`, `clusters`,
`mid428`, `returns524_actual`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows

/-! ### Convergence in measure from convergence in probability -/

section Van
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)]

/-- The mean of min(‖g‖,1) is at most δ + P(‖g‖ ≥ δ). -/
theorem mean_min_le {L : ℕ} (g : Ω L → ℂ) (δ : ℝ) :
    ∫⁻ ω, ‖((min ‖g ω‖ 1 : ℝ) : ℂ)‖ₑ ∂P L ≤ ENNReal.ofReal δ + P L {ω | δ ≤ ‖g ω‖} := by
  have h1 : ∀ ω, ‖((min ‖g ω‖ 1 : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal δ + ({ω | δ ≤ ‖g ω‖} : Set (Ω L)).indicator 1 ω := fun ω => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) one_pos.le)]
    by_cases h : ω ∈ {ω | δ ≤ ‖g ω‖}
    · rw [indicator_of_mem h, Pi.one_apply]
      refine le_add_left ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · rw [indicator_of_notMem h, add_zero]
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (not_le.1 h).le)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one MeasurableSet.of_discrete]

/-- Convergence in probability at almost every point of D implies convergence in measure for the law times the area. -/
theorem van_of_prob [∀ L, Countable (Ω L)] {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {g : ∀ L, Ω L → ℝ × ℝ → ℂ}
    (hg : ∀ L ω, AEMeasurable (g L ω) (volume.restrict D))
    (h : ∀ᵐ p : ℝ × ℝ, p ∈ D → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ ‖g L ω p‖}) atTop (𝓝 0)) :
    Res.Van atTop D P g := by
  have h1 : Res.Van atTop D P fun L ω p => ((min ‖g L ω p‖ 1 : ℝ) : ℂ) := by
    refine Res.Van.of_mean hD (fun L ω => ?_) ?_
    · exact Complex.measurable_ofReal.comp_aemeasurable ((hg L ω).norm.min aemeasurable_const)
    · filter_upwards [h] with p hp hpD
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      rcases eq_or_ne ε ⊤ with rfl | h2
      · exact Eventually.of_forall fun L => le_top
      have h3 : 0 < (ε/2).toReal := ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.div_ne_top h2 two_ne_zero)
      filter_upwards [ENNReal.tendsto_nhds_zero.1 (hp hpD _ h3) (ε/2) (ENNReal.half_pos hε.ne')] with L hL
      refine (mean_min_le (P := P) (fun ω => g L ω p) (ε/2).toReal).trans ?_
      rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top h2 two_ne_zero)]
      exact (add_le_add_right hL _).trans_eq (ENNReal.add_halves ε)
  intro K hK hKD ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 K hK hKD (min ε 1) (lt_min hε one_pos))
    (fun L => zero_le) fun L => lintegral_mono fun ω => measure_mono fun p hp => ⟨hp.1, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) one_pos.le)]
  exact min_le_min_right 1 hp.2
end Van

section Large
open XXZ.StringsIX (Prob.Weights Prob.large Prob.fail)
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
  (w : Prob.Weights ι)

theorem law_fail (S : Set (Sigma ι)) (L : ℕ) :
    lawM w L {i | (⟨L, i⟩ : Sigma ι) ∉ S} = ENNReal.ofReal (Prob.fail w S L) := by
  classical
  rw [← lintegral_indicator_one MeasurableSet.of_discrete, lint_lawM]
  unfold Prob.fail
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split <;> first | exact le_rfl | exact w.pos L i]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (⟨L, i⟩ : Sigma ι) ∈ S
  · rw [indicator_of_notMem (by simpa using h)]; simp [h]
  · rw [indicator_of_mem (by simpa using h)]; simp [h]

/-- The filter `Prob.large` of StringsIX: events with probability tending to 1. -/
theorem large_iff (S : Set (Sigma ι)) :
    S ∈ Prob.large w ↔ Tendsto (fun L => lawM w L {i | (⟨L, i⟩ : Sigma ι) ∉ S}) atTop (𝓝 0) := by
  simp only [law_fail]
  constructor
  · intro h
    have h1 := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h1
  · intro h
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    refine h1.congr fun L => ?_
    exact ENNReal.toReal_ofReal (XXZ.StringsIX.Prob.pos w S L)
end Large

/-! ### (5.23) for the prescribed bases -/

section Node
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich Prescribed Frame Coeff Fixed)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp.Absolute (returns returns_diff)
open XXZ.StringsIX.Resonance.Opp.Primitive
open XXZ.StringsIX.Resonance.Model (uniformBulk)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)
open Plane Seg Lim Ang Inv Res

variable {α : ℝ} {J : ℕ} {c : XXZ.StringsIX.Resonance.Model} {b z ν : ℝ}

/-- 𝒫 of (5.21) at w in terms of the local means: ½(φ'/φ(w) - d_s(w-iπ) - (μ_0-μ_s)(w)). -/
def nodeT (hs : c.strip) (b z : ℝ) (w : ℂ) : ℂ :=
  (jW w - field hs b z (coordinate w) - returns c b z (coordinate w)) / 2

theorem jSite_eq (c : XXZ.StringsIX.Resonance.Model) : c.jSite = jW c.w := by
  have h1 : HasDerivAt (fun v : ℂ => (c.w + v) / 2) (1/2) 0 := ((hasDerivAt_id' (0:ℂ)).const_add c.w).div_const 2
  have h2 : HasDerivAt c.bare (Complex.cosh ((c.w + 0) / 2) * (1/2)) 0 := h1.csinh
  unfold XXZ.StringsIX.Resonance.Model.jSite jW
  rw [logDeriv_apply, h2.deriv]
  unfold XXZ.StringsIX.Resonance.Model.bare
  rw [add_zero, div_eq_div_iff_comm]
  field_simp

/-- The limit of StringsIX at the point w is `nodeT`. -/
theorem node_eq (hs : c.strip) (b z : ℝ) {w : ℂ} (hw : w ∈ central c.s) : atEdge hs b z w hw = nodeT hs b z w := by
  have h : (c.onStrip w hw.1).strip := ⟨hs.1, hw.2⟩
  rw [atEdge_eq, jSite_eq, ← field_eq h b z]
  rfl

theorem node_cont (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) (hD : Data (π / c.s) (field hs b z)) :
    ContinuousOn (nodeT hs b z) (central c.s) := by
  have h0 : MapsTo coordinate (central c.s) (band (π / c.s)) := fun w hw => from_central hw
  have h1 : Continuous coordinate := by unfold coordinate; fun_prop
  have h2 : ContinuousOn jW (central c.s) := fun w hw => (jW_cont hw.1).continuousWithinAt
  exact ((h2.sub (hD.holomorphic.continuousOn.comp h1.continuousOn h0)).sub
    ((returns_diff hs hu).continuousOn.comp h1.continuousOn h0)).div_const 2

theorem centred_congr {M N : ℕ} {t t' : ℝ} {bit : Bool} (e1 : M = N) (e2 : t = t') (h : SineC M t bit) (h' : SineC N t' bit)
    (b z x : ℝ) : centred M (XXZ.StringsIX.SplitIX.interior_of_strip h) bit b z x =
      centred N (XXZ.StringsIX.SplitIX.interior_of_strip h') bit b z x := by
  subst e1; subst e2; rfl

/-- With (P3) in the last row and (5.24), `nodeT` is the function 𝒫 of (5.21) in the form used for Theorem A. -/
theorem node_calP (hJ : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hD : Data (π / c.s) (field hs b z)) (hmid : Mid428 α J b z) (h524 : Returns524 c α J b z) {Is : ℝ → ℝ → ℝ}
    (hIs : DataRow α b z J Is) {x : ℝ × ℝ} (hx : x ∈ Res.Dom (dimR α J)) : nodeT hs b z (wp x) =
      calP ((row α J).u + (row α J).v : ℕ) Is (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2 := by
  have hw : π / (c.s : ℝ) = π * (row α J).c := by rw [last_width hJ, hsJ]; rfl
  have hband : band (π / c.s) = offLines (π * (row α J).c) {0} := by
    ext u
    rw [hw]
    change u.re ≠ 0 ∧ |u.im| < _ ↔ |u.im| < _ ∧ u.re ∉ ({0} : Set ℝ)
    simp [and_comm]
  have hsine : SineC (Src.dimD α J - 2) (π*α) (XXZ.StringsIX.Resonance.Model.Gauge.pick c.p) := by
    have h := terminal_sign c.two_le hs.1 c.hp
    rw [hsJ, hα] at h
    exact h
  have h3 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (field hs b z x).im = π * fDf α (fun i => (hole α b z i).fn) J x := fun x hx => by
    rw [← hmid J hJ.one_le le_rfl _ hsine x (by simpa using hx)]
    exact congrArg Complex.im (centred_congr (by rw [hsJ]) hα (terminal_sign c.two_le hs.1 c.hp) hsine b z x)
  have h1 := calP_last (μ₀ := fun w => returns c b z (coordinate w)) (μ₁ := fun _ => 0) hJ hIs
    (hband ▸ hD.holomorphic) (fun x hx => hD.mid x (by simpa using hx)) h3 hx (by
      have e1 : coordinate (wp x) = wL x := by unfold coordinate wp wL; push_cast; ring
      rw [sub_zero, e1]
      refine (returns524_iff hsJ).1 h524 _ ?_
      rw [hband]
      exact ⟨by rw [last_width hJ]; simpa [wL] using hx.1, by simpa [wL] using hx.2⟩)
  rw [← h1]
  unfold nodeT Ulast
  rw [add_zero]
  congr 3
variable {m : ℕ → ℕ} [∀ L, Nonempty (XXZ.Sector L (m L))] {V : ∀ L, Frame L (m L)}
  {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}

/-- The Baxter polynomials are written in the same way on both sides. -/
theorem poly_same (c : XXZ.StringsIX.Resonance.Model) (a : Fin (c.N+1) → ℂ) (w : ℂ) :
    Bax.poly Complex.sinh Complex.cosh a (ends c.per c.b c.d) w = c.poly a w := by
  unfold XXZ.StringsIX.Resonance.Model.poly
  cases c.per <;> rfl

/-- The logarithmic derivative of StringsIX at the terminal edge, divided by the number of sites, is the one of `LimitDp`. -/
theorem evaluated_eq (c : XXZ.StringsIX.Resonance.Model) (hα : c.t = π * α) {L : ℕ} {i : XXZ.Sector L (m L)}
    {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {C : ℂ} (hC : C ≠ 0)
    (h : ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends c.per c.b c.d) w = C * Qplane r w) :
    c.evaluated q L i = logDeriv (Qplane r) (c.w - eta0 α) / ((((ends c.per c.b c.d).r * L : ℕ) : ℝ) : ℂ) := by
  have h1 : (c.withLength m L).poly (q L i) = fun w => C * Qplane r w := funext fun w => by
    rw [← h]; exact (poly_same (c.withLength m L) (q L i) w).symm
  have h2 : Complex.I * c.t = eta0 α := by rw [hα, mul_comm]
  have h3 : c.multiplicity * (L:ℂ) = ((((ends c.per c.b c.d).r * L : ℕ) : ℝ) : ℂ) := by
    unfold XXZ.StringsIX.Resonance.Model.multiplicity
    cases c.per
    · change (2:ℂ) * L = (((2 * L : ℕ) : ℝ) : ℂ); push_cast; ring
    · change (1:ℂ) * L = (((1 * L : ℕ) : ℝ) : ℂ); push_cast; ring
  unfold XXZ.StringsIX.Resonance.Model.evaluated XXZ.StringsIX.Resonance.Model.P
  rw [h3, h1]
  change deriv (fun w => C * Qplane r w) (c.w - Complex.I * c.t) / (C * Qplane r (c.w - Complex.I * c.t)) / _ = _
  rw [h2, deriv_const_mul_field, mul_div_mul_left _ _ hC, logDeriv_apply]

/-- **(5.23) for the prescribed bases.**  Let 0 < α = p/s ≤ 1/2, let the eigenvectors and Baxter polynomials in the sectors
N = m_L, m_L/L → ν ∈ (0,1/2], be the prescribed ones of 02_spectrum.tex:197-211, and let p_z(b,z) = ν - 1/2.  Under Rellich's
theorem, clustering near this z, (P3) at the last row and (5.24), (rL)⁻¹Q'(w-η₀)/Q(w-η₀) converges to 𝒫 in measure on compact
subsets of the terminal strip, with 𝒫 from (5.21). -/
theorem limitDp_preset (hJ : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hr : ∀ L, Rellich (XXZ.Sector L (m L)))
    (hF : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) (hmid : Mid428 α J b z) (h524 : Returns524 c α J b z)
    (r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends c.per c.b c.d).r * m L) → ℂ ⊕ Bool)
    (hr' : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends c.per c.b c.d) w = C * Qplane (r L i) w)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
      (gibbs c.per (π*α) c.b c.d V b) (fun L => (((ends c.per c.b c.d).r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω) := by
  have hD : Data (π / c.s) (field hs b z) := field_data hs (fun L => (hF L).fixed c.hn) hν (by linarith) hn hz hu
  have hcs : (c.s : ℝ) = (dimR α J : ℕ) := by rw [hsJ]; rfl
  have hmem : ∀ {x : ℝ × ℝ}, x ∈ Res.Dom (dimR α J) → wp x ∈ central c.s := fun {x} hx => by
    have h := wp_mem.2 hx
    refine ⟨h.2, ?_⟩
    rw [hcs]; exact h.1
  refine limitDp_of_van (fun L a => Qplane_zeros (r L a)) ?_ (last_width hJ).le
  have key : Res.Van atTop (Res.Dom (dimR α J)) (gibbs c.per (π*α) c.b c.d V b) fun L a x =>
      logDeriv (Qplane (r L a)) (wp x - eta0 α) / ((((ends c.per c.b c.d).r * L : ℕ) : ℝ) : ℂ) - nodeT hs b z (wp x) := by
    refine van_of_prob (Dom_open _).measurableSet (fun L a => ?_) ?_
    · refine aemeas_of_cont ?_
      filter_upwards [ae_wp ((Qplane_zeros (r L a)).preimage (sub_left_injective (b := eta0 α)))] with x hx hxD
      have h1 : ContinuousAt (fun w => logDeriv (Qplane (r L a)) (w - eta0 α)) (wp x) := by
        have h2 : AnalyticAt ℂ (Qplane (r L a)) (wp x - eta0 α) := (Qr_diff (r L a)).analyticAt _
        have h3 : ContinuousAt (logDeriv (Qplane (r L a))) (wp x - eta0 α) := h2.deriv.continuousAt.div h2.continuousAt hx
        exact ContinuousAt.comp (f := fun w : ℂ => w - eta0 α) h3 (by fun_prop)
      have h4 : ContinuousAt (nodeT hs b z) (wp x) := (node_cont hs hu hD).continuousAt (by
        have h5 : IsOpen (central c.s) := (isOpen_ne.preimage Complex.continuous_re).inter
          (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im - π|) continuous_const)
        exact h5.mem_nhds (hmem hxD))
      exact ContinuousAt.comp (g := fun w => logDeriv (Qplane (r L a)) (w - eta0 α) / _ - nodeT hs b z w)
        ((h1.div_const _).sub h4) wp_cont.continuousAt
    · have h1 : ∀ᵐ x : ℝ × ℝ, ∀ L a, Qplane (r L a) (wp x - eta0 α) ≠ 0 := ae_all_iff.2 fun L => ae_all_iff.2 fun a =>
        ae_wp ((Qplane_zeros (r L a)).preimage (sub_left_injective (b := eta0 α)))
      filter_upwards [h1] with x hx hxD ε hε
      have hw := hmem hxD
      set u := c.onStrip (wp x) hw.1 with hu'
      have hus : u.strip := ⟨hs.1, hw.2⟩
      have h2 : ∀ L i, (u.withLength m L).poly (q L i) (u.w - Complex.I * u.t) ≠ 0 := fun L i => by
        obtain ⟨C, hC, h3⟩ := hr' L i
        have h4 : Complex.I * u.t = eta0 α := by change Complex.I * c.t = _; rw [hα, mul_comm]
        rw [h4, ← poly_same (u.withLength m L) (q L i)]
        change Bax.poly Complex.sinh Complex.cosh (q L i) (ends c.per c.b c.d) (wp x - eta0 α) ≠ 0
        rw [h3]
        exact mul_ne_zero hC (hx L i)
      have h5 := XXZ.StringsIX.Resonance.Model.strip.logarithmic_limit hus hr hF hν hν' hn hz hu h2
      have h6 : u.terminalMean b z (u.jSite - hus.meanOpp b z) = nodeT hs b z (wp x) := node_eq hs b z hw
      rw [h6] at h5
      have h7 := (large_iff _ _).1 (Metric.tendsto_nhds.1 h5 ε hε)
      refine h7.congr fun L => ?_
      change _ = lawM (XXZ.StringsIX.Resonance.Opp.General.law c.per (π*α) c.b c.d V b) L _
      have h8 : u.sectorLaw m V b = XXZ.StringsIX.Resonance.Opp.General.law c.per (π*α) c.b c.d V b := by rw [← hα]; rfl
      rw [h8]
      congr 1
      ext i
      obtain ⟨C, hC, h3⟩ := hr' L i
      have h9 : u.evaluated q L i = _ := evaluated_eq u hα hC h3
      simp only [mem_ofPred_eq, not_lt, dist_eq_norm]
      rw [h9]
      rfl
  exact key.congr (Eventually.of_forall fun L a => ae_of_all _ fun x hx => by
    rw [node_calP hJ hs hα hsJ hD hmid h524 hIs hx])
end Node

#print axioms van_of_prob
#print axioms large_iff
#print axioms node_eq
#print axioms node_calP
#print axioms limitDp_preset

end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end

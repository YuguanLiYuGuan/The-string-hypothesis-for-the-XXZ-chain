import AnnalsGibbs.ClaudeTBATruncP
import AnnalsGibbs.ClaudeTBATiePV
import AnnalsGibbs.ClaudeTBAThmR

/-!
The common contours for Δ < 1 with probability tending to one (13b_precision.tex:187-188, 205-250 and 312-350).

The weak convergence of the measures of the roots in probability is Theorem A(i), `Ang.thmA_irrational` and `Ang.thmA_rational`;
the hypotheses are the hypotheses of these theorems.  The comparison of the edges for the potential of the limit is a hypothesis
on a finite list of arcs: a common margin on a neighbourhood of the compact set, which follows by compactness from the strict
inequalities at every point if the potential is continuous.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw
open scoped LogQuad

/-- **Compactness** (13b_precision.tex:187-188): finitely many continuous functions that are positive on a compact set have a
common positive lower bound on a neighbourhood of this set. -/
theorem exists_margin {κ : Type*} (T : Finset κ) {f : κ → ℂ → ℝ} {U₀ K : Set ℂ} (hU₀ : IsOpen U₀) (hK : IsCompact K)
    (hKU : K ⊆ U₀) (hf : ∀ i ∈ T, ContinuousOn (f i) U₀) (h0 : ∀ i ∈ T, ∀ w ∈ K, 0 < f i w) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ U₀ ∧ ∃ γ > 0, ∀ i ∈ T, ∀ w ∈ U, γ ≤ f i w := by
  have hW : IsOpen (U₀ ∩ ⋂ i ∈ T, U₀ ∩ f i ⁻¹' Ioi 0) :=
    hU₀.inter (isOpen_biInter_finset fun i hi => (hf i hi).isOpen_inter_preimage hU₀ isOpen_Ioi)
  obtain ⟨C, hC, hKC, hCW⟩ := exists_compact_between hK hW fun w hw =>
    ⟨hKU hw, mem_iInter₂.2 fun i hi => ⟨hKU hw, h0 i hi w hw⟩⟩
  have h1 : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ i ∈ T, ∀ w ∈ C, γ ≤ f i w := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    obtain ⟨γ, hγ, h⟩ := hC.exists_forall_le' ((hf i hi).mono fun w hw => (hCW hw).1)
      fun w hw => show (0:ℝ) < f i w from (mem_iInter₂.1 (hCW hw).2 i hi).2
    filter_upwards [Ioc_mem_nhdsGT hγ] with γ' hγ' w hw
    exact hγ'.2.trans (h w hw)
  obtain ⟨γ, h2, hγ⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨interior C, isOpen_interior, hKC, fun w hw => (hCW (interior_subset hw)).1, γ, hγ,
    fun i hi w hw => h2 i hi w (interior_subset hw)⟩

theorem edgePlane_cont {V : Circ → ℝ → ℝ} (h1 : ContinuousOn (fun q : Circ × ℝ => V q.1 q.2) {q | q.2 ≠ 0}) (t : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => edgePlane t V q.1 q.2) {q | q.1 ≠ 0} := by
  unfold edgePlane
  have c0 : ∀ s : ℝ, Continuous fun q : ℝ × ℝ => (((q.2 + s : ℝ) : Circ), q.1) := fun s =>
    (coe_circ_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 + s)).prodMk continuous_fst
  have c1 : Continuous fun q : ℝ × ℝ => Complex.sinh (((q.1:ℂ) + q.2 * Complex.I) / 2) := by fun_prop
  have c2 : ∀ s : ℝ, ContinuousOn (fun q : ℝ × ℝ => V ((q.2 + s : ℝ) : Circ) q.1) {q | q.1 ≠ 0} := fun s =>
    h1.comp (g := fun q : Circ × ℝ => V q.1 q.2) (c0 s).continuousOn fun q hq => hq
  have c3 : ContinuousOn (fun q : ℝ × ℝ => V ((q.2 - t : ℝ) : Circ) q.1) {q | q.1 ≠ 0} := by
    simpa only [sub_eq_add_neg] using c2 (-t)
  refine ((c1.norm.continuousOn.log fun q hq => ?_).sub c3).sub (c2 t)
  refine norm_ne_zero_iff.2 (Har.sinh_ne ?_)
  have h2 : (((q.1:ℂ) + q.2 * Complex.I) / 2).re = q.1 / 2 := by simp
  rw [h2]
  exact div_ne_zero hq two_ne_zero

/-- **The common margin for Δ < 1.**  Let V be continuous off the axis x = 0.  If at every point of the compact set K each edge l
strictly between the end edges i, k of an arc (τ,i,k) of the finite list B is strictly weaker than both end edges, then there is a
common margin γ > 0 on a neighbourhood of K. -/
theorem margin_plane {V : Circ → ℝ → ℝ} (h1 : ContinuousOn (fun q : Circ × ℝ => V q.1 q.2) {q | q.2 ≠ 0}) {t : ℝ}
    {B : Finset (ℂ × ℕ × ℕ)} {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ q ∈ B, ∀ w ∈ K, (w + q.1).re ≠ 0)
    (hs : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ w ∈ K, edgePlane t V (w + q.1).re ((w + q.1).im + 2*l*t) <
      min (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.1*t)) (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.2*t))) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ (∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0) ∧ ∃ γ > 0, ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ w ∈ U,
      γ ≤ min (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.1*t)) (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.2*t)) -
        edgePlane t V (w + q.1).re ((w + q.1).im + 2*l*t) := by
  have hU₀ : IsOpen {w : ℂ | ∀ q ∈ B, (w + q.1).re ≠ 0} := by
    have e : {w : ℂ | ∀ q ∈ B, (w + q.1).re ≠ 0} = ⋂ q ∈ B, {w : ℂ | (w + q.1).re ≠ 0} := by ext w; simp
    rw [e]
    exact isOpen_biInter_finset fun q _ => isOpen_ne_fun (by fun_prop) continuous_const
  have hc : ∀ q ∈ B, ∀ m : ℝ, ContinuousOn (fun w : ℂ => edgePlane t V (w + q.1).re ((w + q.1).im + 2*m*t))
      {w : ℂ | ∀ q ∈ B, (w + q.1).re ≠ 0} := fun q hq m =>
    (edgePlane_cont h1 t).comp (f := fun w : ℂ => ((w + q.1).re, (w + q.1).im + 2*m*t)) (by fun_prop) fun w hw => hw q hq
  have hf : ∀ q ∈ arcList B, ContinuousOn (fun w : ℂ => edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.1*t) -
      edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.2*t)) {w : ℂ | ∀ q ∈ B, (w + q.1).re ≠ 0} := fun q hq => by
    obtain ⟨i, k, l, h5, -⟩ := mem_arcList.1 hq
    exact (hc _ h5 q.2.1).sub (hc _ h5 q.2.2)
  have h0 : ∀ q ∈ arcList B, ∀ w ∈ K, 0 < edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.1*t) -
      edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.2*t) := fun q hq w hw => by
    obtain ⟨i, k, l, h5, h6, h7, h8⟩ := mem_arcList.1 hq
    have h9 := lt_min_iff.1 (hs _ h5 l h6 h7 w hw)
    refine sub_pos.2 ?_
    rcases h8 with h8 | h8 <;> rw [h8]
    · exact h9.1
    · exact h9.2
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := exists_margin (arcList B) hU₀ hK (fun w hw q hq => hK0 q hq w hw) hf h0
  refine ⟨U, g1, g2, fun q hq w hw => g3 hw q hq, γ, hγ, fun q hq l hl hl' w hw => ?_⟩
  have h2 := g4 (q.1, q.2.1, l) (mem_arcList.2 ⟨q.2.1, q.2.2, l, hq, hl, hl', Or.inl rfl⟩) w hw
  have h3 := g4 (q.1, q.2.2, l) (mem_arcList.2 ⟨q.2.1, q.2.2, l, hq, hl, hl', Or.inr rfl⟩) w hw
  rw [le_sub_iff_add_le] at h2 h3 ⊢
  exact le_min h2 h3

section Rows
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {K U : Set ℂ} {h : ℕ → ℝ} {γ t a₀ C₂ : ℝ}
  {B : Finset (ℂ × ℕ × ℕ)} {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)] {n : ∀ L, Ω L → ℕ}

/-- The conclusion of `common_plane` in probability.  For φ(w) = sinh(w/2), a finite list B of arcs (τ,i,k) and roots r_L(ω) there
are points p₀, the zeros of the translates of Q at the vertices of the arcs with their multiplicities in the period
a₀ ≤ Im w < a₀ + 2π, at most C₀L together with the further points p' with probability tending to one, such that the sums over the
arcs have the form `ArcSums` with relative size e^{-cL}, c < γ, on K outside the discs about these points (`OffDiscs`). -/
def PlaneContours (h : ℕ → ℝ) (e : Ends) (t : ℝ) (B : Finset (ℂ × ℕ × ℕ)) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) (K : Set ℂ)
    (a₀ : ℝ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) (γ : ℝ) : Prop :=
  ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ : ℝ),
    (∀ a i, ∃ σ ∈ arcShifts t B, Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
    (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico a₀ (a₀ + 2*π)},
      (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ arcShifts t B, analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
    Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩) ⊕ ι' ⟨L, ω⟩) : ℝ) ≤ C₀ * L}) atTop (𝓝 0) ∧
    OffDiscs (likely ℙ) (fun a => a.1) (fun a => bL (h a.1) a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w => ∀ q ∈ B,
      ArcSums (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) t ε (w + q.1) q.2.1 q.2.2

variable (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (hB : ∀ q ∈ B, q.2.1 < q.2.2)
  (hK : IsCompact K) (hKa : ∀ w ∈ K, w.im ∈ Ioo a₀ (a₀ + 2*π)) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ)
  (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
include hh hh' hB hK hKa hp'

/-- **Common contours for Δ < 1 in probability.**  Let the number of the roots divided by rL converge and let the measures of the
roots converge weakly to μ₀, both in probability.  For the potential of μ₀ let both end edges of every arc of B exceed the edges
between them by γ almost everywhere on a neighbourhood U of the compact set K.  Let p' be further random points, at most C₂L with
probability tending to one.  Then `PlaneContours` holds, hence `OffDiscs.contours_prob`. -/
theorem common_plane_prob (e : Ends) {ν : ℝ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {μ₀ : Measure Cyl} [IsFiniteMeasure μ₀]
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂μ₀|}) atTop (𝓝 0))
    (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ min (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1*t))
          (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2*t)) -
        edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*l*t)) :
    PlaneContours ℙ h e t B r K a₀ p' (e.r * γ) :=
  common_plane (F := likely ℙ) (n := fun a : Σ L, Ω L => a.1) (h := fun a => h a.1)
    (likely_fst ℙ tendsto_id) (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh') e t hB (fun a => r a.1 a.2)
    (likely_count ℙ e hν) (μ₀ := μ₀) (fun f => tendsto_likely ℙ fun _ hε => hμ f hε) hK hU hKU hKa h0 hD p' hp'

/-- **Common contours for Δ < 1 from the strict comparison.**  In `common_plane_prob` let the potential V of μ₀ be continuous off
the axis x = 0, and let both end edges of every arc strictly exceed the edges between them at every point of K.  Then the
conclusion holds for some γ > 0. -/
theorem common_strict_prob (e : Ends) {ν : ℝ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {μ₀ : Measure Cyl} [IsFiniteMeasure μ₀]
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂μ₀|}) atTop (𝓝 0))
    (hV : ContinuousOn (fun q : Circ × ℝ => VC μ₀ q.1 q.2) {q | q.2 ≠ 0}) (hK0 : ∀ q ∈ B, ∀ w ∈ K, (w + q.1).re ≠ 0)
    (hs : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ w ∈ K, edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*l*t) <
      min (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1*t))
        (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2*t))) :
    ∃ γ > 0, PlaneContours ℙ h e t B r K a₀ p' γ := by
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := margin_plane hV hK hK0 hs
  exact ⟨e.r * γ, mul_pos (by exact_mod_cast e.r_pos) hγ, common_plane_prob ℙ hh hh' hB hK hKa p' hp' e r hν hμ g1 g2 g3
    fun q hq l hl hl' => ae_of_all _ fun w hw => g4 q hq l hl hl' w hw⟩

section Angles
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)] {α : ℝ}
open Ang Plane Smooth

/-- **Common contours at irrational angles in probability, from (3.15)** (13b_precision.tex:205-250 and 312-350).  The hypotheses
are those of `Ang.thmA_irrational`, further points p' as in `common_plane_prob`, and the comparison of the edges for the potential
of the measure (1.6), `Ang.cylE`: both end edges of every arc of B exceed the edges between them by γ on a neighbourhood of K. -/
theorem common_irrational_prob (hα : 0 < α) (hα' : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ min (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
          (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
        edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*l*(π*α))) :
    PlaneContours ℙ h e (π*α) B r K a₀ p' (e.r * γ) := by
  have hL := inf_of_irrational hα hα' hi
  haveI : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  refine common_plane_prob ℙ hh hh' hB hK hKa p' hp' e r hν (fun f ε hε => ?_) hU hKU h0 hD
  rw [cylE_eq hL]
  exact (thmA_irrational ℙ hα hα' hi hz hd hI hI0 hId e r hr hν h315).2.2.2 f hε

/-- **Common contours at rational angles in probability, from (3.15) and (5.23)**, as `common_irrational_prob`, with the
hypotheses of `Ang.thmA_rational`. -/
theorem common_rational_prob {J : ℕ} (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x -
      tauE J α b z x) ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ min (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
          (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
        edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*l*(π*α))) :
    PlaneContours ℙ h e (π*α) B r K a₀ p' (e.r * γ) := by
  have hL := hJ.isLen
  haveI : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  refine common_plane_prob ℙ hh hh' hB hK hKa p' hp' e r hν (fun f ε hε => ?_) hU hKU h0 hD
  rw [cylE_eq hL]
  exact (thmA_rational ℙ hJ hd hI hI0 hId e r hr hν h315 h523).2.2.2 f hε

end Angles
end Rows

#print axioms exists_margin
#print axioms margin_plane
#print axioms common_plane_prob
#print axioms common_strict_prob
#print axioms common_irrational_prob
#print axioms common_rational_prob
end XXZ.AnnalsGibbs.TBA.Trunc
end

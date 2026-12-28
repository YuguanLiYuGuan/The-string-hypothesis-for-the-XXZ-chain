import Original56.PathPair
import Bridge.StepsAngleSeg
import Bridge.StepsChildren

/-!
Lemma 5.1 for given joint eigenbases in the sectors N = m_L by the path from b = z = 0 (09_segments.tex:97-100, 131-140).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


/-- 09_segments.tex:131-132: the path to (b,z), z ≤ 0, with M_L/L → 1/2 + p_z at every point and the given sectors at its end. -/
theorem exists_path {α b z ν : ℝ} {m : ℕ → ℕ} (hm : ∀ L, m L ≤ L) (hz : z ≤ 0)
    (hs : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) :
    ∃ d : Schedule Iv, d.m o1 = secF m hm ∧ d.coupling = General.Route.coupling b ∧
      General.Thermal d o0 (π*α) (General.Route.field z) (General.Route.freq b (π*α) z) :=
  General.Route.route (m := secF m hm) hz hs hν hν' hn fun B hB => Clu.bergamaschiChen B hB

theorem Fu_const (h Q : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (i j : ℕ) : Fu h (fun l => C * Q l) i j = Fu h Q i j := by
  have hCC : C * C * (C * C)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hC hC)
  have e : ∑ l ∈ Finset.Ico i j, Seg.Yr h (fun l => C * Q l) l = (C * C)⁻¹ * ∑ l ∈ Finset.Ico i j, Seg.Yr h Q l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show h l / (C * Q l * (C * Q (l+1))) = (C * C)⁻¹ * (h l / (Q l * Q (l+1)))
    ring
  show C * Q i * (C * Q j) * ∑ l ∈ Finset.Ico i j, Seg.Yr h (fun l => C * Q l) l =
    Q i * Q j * ∑ l ∈ Finset.Ico i j, Seg.Yr h Q l
  rw [e]
  linear_combination (Q i * Q j * ∑ l ∈ Finset.Ico i j, Seg.Yr h Q l) * hCC

theorem xS_const {e : ℕ → ℂ → ℂ} {P Q : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0) (h : ∀ w, P w = C * Q w) (t : ℝ) (k j : ℕ) (w : ℂ) :
    Ang.XiP.xS e P t k j w = Ang.XiP.xS e Q t k j w := by
  obtain rfl : P = fun w => C * Q w := funext h
  unfold Ang.XiP.xS Seg.xi Seg.aL Seg.aR
  simp only [Fu_const _ _ hC]

theorem xD_const {e : ℕ → ℂ → ℂ} {P Q : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0) (h : ∀ w, P w = C * Q w) (t : ℝ) (k j : ℕ) (w : ℂ) :
    Ang.XiP.xD e P t k j w = Ang.XiP.xD e Q t k j w := by
  obtain rfl : P = fun w => C * Q w := funext h
  unfold Ang.XiP.xD
  simp only [Fu_const _ _ hC]

section Area
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]

/-- If the probability of B_L(p) tends to zero for every p ∈ A, the mean area of the p ∈ A with ω ∈ B_L(p) tends to zero. -/
theorem mean_area {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hA' : volume A ≠ ⊤) {B : ∀ L, Set ((ℝ × ℝ) × Ω L)}
    (hB : ∀ L, MeasurableSet (B L)) (h : ∀ p ∈ A, Tendsto (fun L => P L (Prod.mk p ⁻¹' B L)) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ ω, volume.restrict A ((fun p : ℝ × ℝ => (p, ω)) ⁻¹' B L) ∂P L) atTop (𝓝 0) := by
  have h1 : ∀ L, ∫⁻ ω, volume.restrict A ((fun p : ℝ × ℝ => (p, ω)) ⁻¹' B L) ∂P L =
      ∫⁻ p, P L (Prod.mk p ⁻¹' B L) ∂volume.restrict A := fun L =>
    (Measure.prod_apply_symm (μ := volume.restrict A) (ν := P L) (hB L)).symm.trans (Measure.prod_apply (hB L))
  have h2 : Tendsto (fun L => ∫⁻ p, P L (Prod.mk p ⁻¹' B L) ∂volume.restrict A) atTop
      (𝓝 (∫⁻ _ : ℝ × ℝ, 0 ∂volume.restrict A)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun L => measurable_measure_prodMk_left (hB L))
      (fun L => Eventually.of_forall fun p => prob_le_one)
      (by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; exact hA')
      ((ae_restrict_iff' hA).2 (Eventually.of_forall h))
  rw [lintegral_zero] at h2
  exact h2.congr fun L => (h1 L).symm

variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, Countable (Ω L)]

/-- From exponents γ(p) > 0 at almost every point p of a compact set to one exponent outside a set of small area. -/
theorem area_of_points {K : Set (ℝ × ℝ)} (hK : IsCompact K) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {D : ∀ L, Ω L → ℝ × ℝ → ℂ} {X : ∀ L, Ω L → ℝ × ℝ → ℝ} (hD : ∀ L ω, Measurable (D L ω)) (hX : ∀ L ω, Measurable (X L ω))
    {C : ℝ} (hC : 0 < C) (h : ∀ᵐ p : ℝ × ℝ, p ∈ K → ∃ γ : ℝ, 0 < γ ∧
      Likely P fun L ω => D L ω p ≠ 0 ∧ X L ω p ≤ C * Real.exp (-(γ * N L))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ENNReal.ofReal δ ≤
      volume {p ∈ K | D L ω p = 0 ∨ Real.exp (-(γ * N L)) ≤ X L ω p}}) atTop (𝓝 0) := by
  have hB : ∀ (γ : ℝ) (L : ℕ),
      MeasurableSet {x : (ℝ × ℝ) × Ω L | D L x.2 x.1 = 0 ∨ Real.exp (-(γ * N L)) ≤ X L x.2 x.1} := fun γ L => by
    have h1 : Measurable fun x : (ℝ × ℝ) × Ω L => D L x.2 x.1 := measurable_from_prod_countable_left fun ω => hD L ω
    have h2 : Measurable fun x : (ℝ × ℝ) × Ω L => X L x.2 x.1 := measurable_from_prod_countable_left fun ω => hX L ω
    exact (h1 (measurableSet_singleton 0)).union (measurableSet_le measurable_const h2)
  have hg : ∀ (γ : ℝ) (L : ℕ), Measurable fun p : ℝ × ℝ =>
      P L {ω | D L ω p = 0 ∨ Real.exp (-(γ * N L)) ≤ X L ω p} := fun γ L => by
    have h1 := measurable_measure_prodMk_left (ν := P L) (hB γ L)
    exact h1
  have hT : ∀ n : ℕ, MeasurableSet {p : ℝ × ℝ |
      Tendsto (fun L => P L {ω | D L ω p = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L ω p}) atTop (𝓝 0)} := fun n =>
    measurableSet_tendsto (𝓝 0) fun L => hg (1/((n:ℝ)+1)) L
  obtain ⟨S, hSm, hSe⟩ : ∃ S : ℕ → Set (ℝ × ℝ), (∀ n, MeasurableSet (S n)) ∧ ∀ n p, p ∈ S n ↔ p ∈ K ∧
      ¬ Tendsto (fun L => P L {ω | D L ω p = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L ω p}) atTop (𝓝 0) :=
    ⟨fun n => K ∩ {p | Tendsto (fun L => P L {ω | D L ω p = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L ω p}) atTop (𝓝 0)}ᶜ,
      fun n => hK.measurableSet.inter (hT n).compl, fun n p => Iff.rfl⟩
  have h2 := Ang.XiP.vol_zero hK hSm (fun n p hp => ((hSe n p).1 hp).1) (h.mono fun p hp hpK => by
    obtain ⟨γ, hγ, h3⟩ := hp hpK
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hγ)] with n hn h4
    refine ((hSe n p).1 h4).2 ?_
    have h5 : Tendsto (fun L => (γ - 1/((n:ℝ)+1)) * N L) atTop atTop := hN.const_mul_atTop (sub_pos.2 hn)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun L => zero_le)
      ((h5.eventually_gt_atTop (Real.log C)).mono fun L hL => measure_mono fun ω hω => ?_)
    show ¬ (D L ω p ≠ 0 ∧ X L ω p ≤ C * Real.exp (-(γ * N L)))
    rintro ⟨c1, c2⟩
    rcases hω with hω | hω
    · exact c1 hω
    · have c3 : C < Real.exp ((γ - 1/((n:ℝ)+1)) * N L) := (Real.log_lt_iff_lt_exp hC).1 hL
      have c4 : C * Real.exp (-(γ * N L)) < Real.exp (-(1/((n:ℝ)+1) * N L)) := by
        have c5 := mul_lt_mul_of_pos_right c3 (Real.exp_pos (-(γ * N L)))
        rwa [← Real.exp_add, show (γ - 1/((n:ℝ)+1)) * N L + -(γ * N L) = -(1/((n:ℝ)+1) * N L) by ring] at c5
      exact absurd (hω.trans c2) (not_le.2 c4))
  have hδ2 : 0 < ENNReal.ofReal (δ/2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hδ2)).exists
  have hA : MeasurableSet (K \ S n) := hK.measurableSet.diff (hSm n)
  have hA' : volume (K \ S n) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hK.measure_lt_top).ne
  have h3 := mean_area (P := P) hA hA' (hB (1/((n:ℝ)+1))) fun p hp => by
    by_contra h4
    exact hp.2 ((hSe n p).2 ⟨hp.1, h4⟩)
  refine ⟨1/((n:ℝ)+1), by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Steps.prob_of_mean h3 hδ2.ne' ENNReal.ofReal_ne_top) (fun L => zero_le) fun L => measure_mono fun ω hω => ?_⟩
  show ENNReal.ofReal (δ/2) ≤ volume.restrict (K \ S n) ((fun p : ℝ × ℝ => (p, ω)) ⁻¹'
    {x : (ℝ × ℝ) × Ω L | D L x.2 x.1 = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L x.2 x.1})
  by_contra h4
  rw [not_le] at h4
  have h5 : ENNReal.ofReal δ ≤ volume {p ∈ K | D L ω p = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L ω p} := hω
  refine absurd h5 (not_le.2 ?_)
  calc volume {p ∈ K | D L ω p = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L ω p}
      ≤ volume (S n) + volume.restrict (K \ S n) ((fun p : ℝ × ℝ => (p, ω)) ⁻¹'
          {x : (ℝ × ℝ) × Ω L | D L x.2 x.1 = 0 ∨ Real.exp (-(1/((n:ℝ)+1) * N L)) ≤ X L x.2 x.1}) := by
        rw [Measure.restrict_apply' hA]
        refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
        by_cases h6 : p ∈ S n
        · exact Or.inl h6
        · exact Or.inr ⟨hp.2, hp.1, h6⟩
    _ < ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := ENNReal.add_lt_add hn h4
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end Area

section Given
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b ν : ℝ} [∀ L, Nonempty (XXZ.Sector L (m L))]
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L)

include hF h0 h1 hm in
/-- **Lemma 5.1** at (b,z) for every strict comparison at almost every point, by the path. -/
theorem xi_path (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) :
    ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j → ∃ γ : ℝ, 0 < γ ∧
      Likely (gibbs per (π*α) a g V b) fun L ω =>
        SmallAt (eA per α a g L p) (qA per α a g (q L ω) p) i k j (42 * Real.exp (-(γ * nA per a g L))) := by
  obtain ⟨z, ⟨hz, hs⟩, -⟩ := Gibbs.Bond.field_unique b (Real.cos (π*α)) hν hν'
  obtain ⟨G, hG⟩ := frames_of hm hF
  obtain ⟨d, d1, d2, d3⟩ := exists_path (b := b) hm hz hs hν hν' hn
  have hb : d.coupling o1 = b := by rw [d2]; norm_num [General.Route.coupling, General.Route.last]
  filter_upwards [small_path G h0 h1 d3] with p hp i k j h2 h3
  obtain ⟨γ, hγ, h4⟩ := hp i k j h2 h3
  refine ⟨γ, hγ, ?_⟩
  have h5 := (likely_end hm G (fun L => (hG L).1) (fun L => (hG L).2.2) d1 (P := fun L n c =>
    SmallAt (eA per α a g L p) (qA per α a g c p) i k j (42 * Real.exp (-(γ * nA per a g L))))).1 (h4 o1)
  rw [hb] at h5
  exact h5

include hF h0 h1 hm in
/-- **Lemma 5.1** by the path at almost every point ζ = x + iy of the strip |y| < πc_j, for ξ, a_L, a_R of the row j. -/
theorem xi_points {r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α j).c → ∃ γ : ℝ, 0 < γ ∧ Likely (gibbs per (π*α) a g V b) fun L i =>
      xiDen ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p ≠ 0 ∧
      xiSum ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p ≤
        42 * Real.exp (-(γ * nA per a g L)) := by
  have hL := isLen_len h0 h1
  have a2 : ∀ᵐ p : ℝ × ℝ, Ang.Gen α p.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (Ang.ae_gen α)
  have a3 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a4 : ∀ᵐ p : ℝ × ℝ, ∀ l L : ℕ, (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p) ≠ 0 :=
    ae_all_iff.2 fun l => (Ang.Edge.lim (ends per a g) α l).mono fun p hp => hp.1
  filter_upwards [Ang.ae_sh ((row α j).σ * π * (row α j).d) (xi_path (b := b) hF h0 h1 hm hν hν' hn),
    Ang.ae_sh ((row α j).σ * π * (row α j).d) a2, a3, Ang.ae_ne_zero,
    Ang.ae_sh ((row α j).σ * π * (row α j).d + π) a4] with p p1 p2 p3 p4 p5 hy
  have p2' : Ang.Gen α (p.2 + (row α j).σ * π * (row α j).d) := p2
  have e0 : p.2 + (row α j).σ * π * (row α j).d + 2 * ((0:ℕ):ℝ) * (π*α) =
      p.2 + (row α j).σ * π * (row α j).d + ((0:ℤ):ℝ) * (2*π) := by push_cast; ring
  obtain ⟨m', hm'⟩ := Ang.wP_eq α j 0 0 (x := p.1) e0
  have hw : wL (p.1, π + (p.2 + (row α j).σ * π * (row α j).d)) = Ang.wP α j p + m' * ((2 * π : ℝ) * Complex.I) := by
    rw [← hm']; push_cast; ring
  have hσ : (row α j).σ * p.2 ≠ 0 := mul_ne_zero (by rcases Plane.sg_cases α j with h | h <;> rw [h] <;> norm_num) p4
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ,
      ((0 < (row α j).σ * p.2 ∧ k = (row α j).u) ∨ ((row α j).σ * p.2 < 0 ∧ k = (row α j).v)) ∧
      (∀ e Q, xiSum e Q α j p = Ang.XiP.xS e Q (π*α) k ((row α j).u + (row α j).v) (Ang.wP α j p)) ∧
      ∀ e Q, xiDen e Q α j p = Ang.XiP.xD e Q (π*α) k ((row α j).u + (row α j).v) (Ang.wP α j p) := by
    rcases lt_or_gt_of_ne hσ with h3 | h3
    · exact ⟨_, Or.inr ⟨h3, rfl⟩, fun e Q => by rw [Ang.XiP.xiSum_eq, ite_eq_right (not_lt.2 h3.le)],
        fun e Q => by rw [Ang.XiP.xiDen_eq, ite_eq_right (not_lt.2 h3.le)]⟩
    · exact ⟨_, Or.inl ⟨h3, rfl⟩, fun e Q => by rw [Ang.XiP.xiSum_eq, ite_eq_left h3],
        fun e Q => by rw [Ang.XiP.xiDen_eq, ite_eq_left h3]⟩
  have hM := Steps.max_row (i := 0) hL p3 p2' hj hj2 hy ⟨0, e0⟩ hk
  have hS := (Ang.strict_hT hL p3 (p.2 + (row α j).σ * π * (row α j).d) (i := 0) (j := 0 + ((row α j).u + (row α j).v))
    (by have := u_pos α j hj; have := v_pos α j; omega)).2 ⟨j, hj, hj2, rfl, p.2, hy, 0, e0⟩
  simp only [Nat.zero_add] at hM hS
  obtain ⟨γ, hγ, h5⟩ := p1 0 k ((row α j).u + (row α j).v) hS hM
  refine ⟨γ, hγ, h5.mono (Eventually.of_forall fun L i hi => ?_)⟩
  obtain ⟨C, hC, hCr⟩ := hr L i
  have he := Ang.Edge.edgeP (ends per a g) (π*α) L
  have hQ := Ang.Qplane_per (r L i)
  have s1 : xiSum ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p =
      Ang.XiP.xS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
        (Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g)) (π*α) k ((row α j).u + (row α j).v)
        (wL (p.1, π + (p.2 + (row α j).σ * π * (row α j).d))) := by
    rw [k1, xS_const hC hCr, hw, Ang.XiP.xS_zper he hQ]
  have s2 : (xiDen ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p = 0) =
      (Ang.XiP.xD ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
        (Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g)) (π*α) k ((row α j).u + (row α j).v)
        (wL (p.1, π + (p.2 + (row α j).σ * π * (row α j).d))) = 0) := by
    rw [k2, xD_const hC hCr, hw, Ang.XiP.xD_zper he hQ]
  have p5' : ∀ l, (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l
      (wL (p.1, π + (p.2 + (row α j).σ * π * (row α j).d))) ≠ 0 := fun l => by
    have e6 : p.2 + ((row α j).σ * π * (row α j).d + π) = π + (p.2 + (row α j).σ * π * (row α j).d) := by ring
    have h6 : (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l
        (wL (p.1, p.2 + ((row α j).σ * π * (row α j).d + π))) ≠ 0 := p5 l L
    rw [e6] at h6
    exact h6
  obtain ⟨c1, c2, -, -, c3⟩ := hi
  refine ⟨fun h => ?_, ?_⟩
  · exact (mul_ne_zero (mul_ne_zero c1 c2) (mul_ne_zero (p5' 0) (p5' ((row α j).u + (row α j).v)))) (s2.mp h)
  · rw [s1]; exact c3

include hF h0 h1 hm in
/-- **Lemma 5.1** in the form of `Bridge.Steps.xi_plane`, by the path. -/
theorem xi_plane_path {r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ENNReal.ofReal δ ≤
      volume {p ∈ K | xiDen ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p = 0 ∨
        Real.exp (-(γ * nA per a g L)) ≤
          xiSum ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p}}) atTop (𝓝 0) :=
  area_of_points (P := gibbs per (π*α) a g V b) hK (nA_tendsto per a g)
    (D := fun L i p => xiDen ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p)
    (X := fun L i p => xiSum ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α j p)
    (fun L i => Ang.XiP.xiDen_meas (Ang.XiP.h_meas (ends per a g) _ L) (Ang.XiP.Qplane_meas (r L i)) α j)
    (fun L i => Ang.XiP.xiSum_meas (Ang.XiP.h_meas (ends per a g) _ L) (Ang.XiP.Qplane_meas (r L i)) α j)
    (by norm_num : (0:ℝ) < 42) ((xi_points (b := b) hF h0 h1 hm hr hν hν' hn hj hj2).mono fun p hp hpK => hp (hKs p hpK)) hδ

end Given

end XXZ.AnnalsGibbs.TBA.Original.Sel
end

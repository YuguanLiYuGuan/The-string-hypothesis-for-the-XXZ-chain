import AnnalsGibbs.ClaudeTBAGapC31
import Original56.PathLemma

/-!
At almost every fixed observation point the finite subdivision in 09:150–163
works on the original sequence of sectors. The path controls all the strict
segments of that subdivision on a single event of probability tending to one.
-/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Bridge Lim Seg Plane Ang
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Sel
open XXZ.StringsIX.Resonance.Opp

/-- For the ε in Ests.card_le_one the factor 42 in SmallAt is harmless. -/
theorem Sel.count_scale {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L in atTop, 42 * Real.exp (-(γ * N L)) ≤ Real.exp (-√(N L)) / 14 := by
  have h2 := Real.tendsto_sqrt_atTop.comp hN
  filter_upwards [hN.eventually_ge_atTop 0, h2.eventually_ge_atTop 1,
    h2.eventually_ge_atTop ((1 + Real.log 588) / γ)] with L h0 h1 h3
  rw [Function.comp_apply] at h1 h3
  rw [div_le_iff₀ hγ] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (N L))
  have h5 := mul_le_mul_of_nonneg_left h1 (Real.log_nonneg (show (1 : ℝ) ≤ 588 by norm_num))
  have h6 : √(N L) * γ * √(N L) = γ * N L := by
    rw [mul_comm _ γ, mul_assoc, Real.mul_self_sqrt h0]
  rw [h6] at h4
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 14)]
  calc
    _ = Real.exp (Real.log 588 + -(γ * N L)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 588)]
        ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Pass from the finite set of possible pairs of indices to all subdivisions. -/
theorem Sel.likely_ests {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    {P : ∀ L, Measure (Ω L)} {H : ℕ → ℝ} {h : ℕ → ℕ → ℂ} {Q : ∀ L, Ω L → ℕ → ℂ}
    {ε : ℕ → ℝ} {J : ℕ}
    (hij : ∀ i j, j ≤ J → StrictSeg H i j → i+1 < j → ∃ k, MaxAt H i k j ∧
      Likely P fun L ω => Est (h L) (Q L ω) (ε L) i k j) :
    Likely P fun L ω => Ests H (h L) (Q L ω) (ε L) 0 J := by
  let F (i j L : ℕ) (ω : Ω L) := StrictSeg H i j → i+1 < j →
    ∃ k, MaxAt H i k j ∧ Est (h L) (Q L ω) (ε L) i k j
  let S := Finset.range (J+1)
  have hF : ∀ i ∈ S, ∀ j ∈ S, Likely P (F i j) := by
    intro i _ j hj
    by_cases ht : StrictSeg H i j ∧ i+1 < j
    · obtain ⟨k, hk, he⟩ := hij i j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) ht.1 ht.2
      exact he.mono (Eventually.of_forall fun L ω hω _ _ => ⟨k, hk, hω⟩)
    · exact Likely.of_eventually (Eventually.of_forall fun L ω hs hl => absurd ⟨hs, hl⟩ ht)
  have hall : Likely P fun L ω => ∀ i ∈ S, ∀ j ∈ S, F i j L ω :=
    Likely.finset S fun i hi => Likely.finset S (hF i hi)
  refine hall.mono (Eventually.of_forall fun L ω hω i j _ hj hs hl => ?_)
  exact hω i (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega)) hs hl

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b ν : ℝ} [∀ L, Nonempty (XXZ.Sector L (m L))]
  {r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

section Chain
variable (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
include hF h0 h1 hm hν hν' hn

/-- At a fixed generic point, all the estimates needed on [0,J] follow from
the same path, for the original chain and its original sequence of sectors. -/
theorem Sel.full_estimates :
    ∀ᵐ p : ℝ × ℝ, (∀ L l, eA per α a g L p l ≠ 0) ∧ ∀ J : ℕ,
    Likely (gibbs per (π*α) a g V b) fun L ω =>
      (∀ l, qA per α a g (q L ω) p l ≠ 0) ∧
      Ests (hT α p.1 p.2) (eA per α a g L p) (qA per α a g (q L ω) p)
        (Real.exp (-√(nA per a g L)) / 14) 0 J := by
  obtain ⟨z, ⟨hz, hs⟩, -⟩ := Gibbs.Bond.field_unique b (Real.cos (π*α)) hν hν'
  obtain ⟨G, hG⟩ := frames_of hm hF
  obtain ⟨d, d1, d2, d3⟩ := exists_path (b := b) hm hz hs hν hν' hn
  have hb : d.coupling o1 = b := by rw [d2]; norm_num [General.Route.coupling, General.Route.last]
  filter_upwards [regular_path G h0 h1 d3, pairs_path G h0 h1 d3, small_path G h0 h1 d3]
    with p hreg hp hsml
  refine ⟨hreg.1, fun J => ?_⟩
  rw [← hb]
  refine (likely_end hm G (fun L => (hG L).1) (fun L => (hG L).2.2) d1 (P := fun L _ c =>
    (∀ l, qA per α a g c p l ≠ 0) ∧ Ests (hT α p.1 p.2) (eA per α a g L p)
      (qA per α a g c p) (Real.exp (-√(nA per a g L)) / 14) 0 J)).1 ?_
  refine Likely.and (Likely.of_eventually (Eventually.of_forall fun L ω => hreg.2 ⟨L, d.m o1 L, ω⟩)) ?_
  obtain ⟨_, _, _, hex, hpair⟩ := hp J
  refine likely_ests (Q := fun L ω => qA per α a g (G.Q L (d.m o1 L) ω) p) ?_
  intro i j hj ht hl
  obtain ⟨k, hk⟩ := hex i j hj ht hl
  obtain ⟨_, _, _, ha⟩ := hpair i j hj ht
  obtain ⟨γ, hγ, hc⟩ := hsml i k j ht hk
  refine ⟨k, hk, (((ha o1).1 1 one_pos).and (hc o1)).mono ?_⟩
  filter_upwards [count_scale (nA_tendsto per a g) hγ] with L hL ω hω
  obtain ⟨⟨⟨hA, _⟩, hB, _⟩, hB1, hA2, _, _, hsum⟩ := hω
  have hall := hsum.trans hL
  refine ⟨hA, hB, hB1, hA2, ?_, ?_, ?_⟩
  · exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans hall
  · exact (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)).trans hall
  · exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hall

include hr hi

open Classical in
/-- The count among n translates is at most one with probability tending to
one, without first extracting any subsequence. -/
theorem full_count_event {δ : ℕ → ℝ} (hδ : ∀ L, Real.exp (-√(nA per a g L)) ≤ δ L) (D n : ℕ) :
    ∀ᵐ p : ℝ × ℝ, Likely (gibbs per (π*α) a g V b) fun L ω =>
      (Finset.filter (fun l : ℕ => (p.1, p.2 + l * (2 * (π*α))) ∈
        excS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α D (δ L))
        (Finset.range n)).card ≤ 1 := by
  have hL := isLen_len h0 h1
  rw [(len_eq_top_iff h0 h1).2 hi] at hL
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a2 : ∀ᵐ p : ℝ × ℝ, Gen α p.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_gen α)
  have a3 := ae_all_iff.2 fun M : ℕ => ae_sh (-(2 * M * (π*α)))
    (full_estimates (b := b) hF h0 h1 hm hν hν' hn)
  have a4 : ∀ᶠ L in atTop, Real.exp (-√(nA per a g L)) / 14 ≤ 1/32 := by
    have h2 : Tendsto (fun L => Real.exp (-√(nA per a g L)) / 14) atTop (𝓝 (0/14)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Real.tendsto_sqrt_atTop.comp (nA_tendsto per a g)))).div_const 14
    rw [zero_div] at h2
    exact (h2.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))).mono fun _ h => h.le
  filter_upwards [a1, a2, a3] with p hx hg hest
  simp only [← sub_eq_add_neg] at hest
  obtain ⟨M, I, J, J', hi0, hiM, hJ, hJ', hO, hI⟩ := block hL hx hg (n+D)
  refine ((hest M).2 J').mono ?_
  filter_upwards [a4] with L hε ω hω
  have hcard := Ests.card_le_one hω.1 ((hest M).1 L) hε hω.2 hO (Nat.zero_le I) hJ' (fun h => by omega) hI hiM
    (n := n) (D := D) (by omega) (δ := δ L) (by linarith [hδ L])
  refine (Finset.card_le_card fun l hl => ?_).trans hcard
  rw [Finset.mem_filter] at hl ⊢
  obtain ⟨hl, ht, hd⟩ := hl
  refine ⟨hl, ?_, ?_⟩
  · rw [strict_shift]
    convert ht using 2
    push_cast
    ring
  · obtain ⟨C, hC, hpoly⟩ := hr L ω
    let w := wL (p.1, π + (p.2 - 2 * M * (π*α)))
    let Q : ℕ → ℂ := fun i => Qplane (r L ω) (w + ((2*(i:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
    have heq : qA per α a g (q L ω) (p.1, p.2 - 2 * M * (π*α)) = fun i => C * Q i :=
      funext fun _ => hpoly _
    have hdev := Seg.dev_smul (eA per α a g L (p.1, p.2 - 2 * M * (π*α))) Q one_ne_zero hC
      (M+l) (M+l+D)
    simp only [one_mul] at hdev
    rw [heq, hdev]
    unfold eA Q w
    rw [dev_tr (Edge.edgeP (ends per a g) (π*α) L) (M+l) D ((hest M).1 L (M+l))]
    convert hd using 2
    unfold wL
    push_cast
    ring

end Chain

/-- Expectation ≤ 1 + n times the failure probability for the subdivision. -/
theorem Sel.limsup_of_likely_one {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]
    {F : ∀ L, Ω L → ℝ≥0∞} {n : ℕ} (hb : ∀ L i, F L i ≤ n)
    (h : Likely P fun L i => F L i ≤ 1) :
    limsup (fun L => ∫⁻ i, F L i ∂P L) atTop ≤ 1 := by
  let S (L : ℕ) := {i | ¬ F L i ≤ 1}
  have h1 : Tendsto (fun L => (1:ℝ≥0∞) + n * P L (S L)) atTop (𝓝 (1 + n * (0:ℝ≥0∞))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top n)))
  rw [mul_zero, add_zero] at h1
  refine le_trans (limsup_le_limsup ?_) h1.limsup_eq.le
  refine Eventually.of_forall fun L => ?_
  calc
    _ ≤ ∫⁻ i, (1 : ℝ≥0∞) + (S L).indicator (fun _ => (n : ℝ≥0∞)) i ∂P L := by
      refine lintegral_mono fun i => ?_
      by_cases hi : i ∈ S L
      · rw [indicator_of_mem hi]
        exact (hb L i).trans le_add_self
      · rw [indicator_of_notMem hi, add_zero]
        exact not_not.mp hi
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const MeasurableSet.of_discrete]

open Classical in
/-- For a sum of finitely many indicator functions, the good event is just
that its support has cardinality at most one. -/
theorem Sel.limsup_count_mean {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]
    {n : ℕ} {T : ∀ L, ℕ → Set (Ω L)}
    (h : Likely P fun L i => (Finset.filter (fun j => i ∈ T L j) (Finset.range n)).card ≤ 1) :
    limsup (fun L => ∑ j ∈ Finset.range n, P L (T L j)) atTop ≤ 1 := by
  let c (L : ℕ) (i : Ω L) := (Finset.filter (fun j => i ∈ T L j) (Finset.range n)).card
  have h1 : ∀ L i, (c L i : ℝ≥0∞) ≤ n := by
    intro L i
    have h2 : c L i ≤ n := (Finset.card_filter_le _ _).trans (Finset.card_range n).le
    exact_mod_cast h2
  have h2 : Likely P fun L i => (c L i : ℝ≥0∞) ≤ 1 := by
    refine h.mono (Eventually.of_forall fun L i hi => ?_)
    exact_mod_cast (show c L i ≤ 1 from hi)
  refine le_of_eq_of_le (congrArg (fun u => limsup u atTop) (funext fun L => ?_)) (limsup_of_likely_one h1 h2)
  calc
    _ = ∑ j ∈ Finset.range n, ∫⁻ i, (T L j).indicator (fun _ => (1:ℝ≥0∞)) i ∂P L := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    _ = ∫⁻ i, ∑ j ∈ Finset.range n, (T L j).indicator (fun _ => (1:ℝ≥0∞)) i ∂P L :=
      (lintegral_finsetSum _ fun j _ => Measurable.of_discrete).symm
    _ = _ := by
      refine lintegral_congr fun i => ?_
      simp only [indicator_apply, c]
      rw [Finset.sum_boole]

section Means
variable (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
include hF hr h0 h1 hi hm hν hν' hn

/-- The bound of 09:160–162 on the full sequence for every deterministic
threshold at least exp(−√(rL)). -/
theorem full_count_mean_of_le {δ : ℕ → ℝ} (hδ : ∀ L, Real.exp (-√(nA per a g L)) ≤ δ L) (D n : ℕ) :
    ∀ᵐ p : ℝ × ℝ, limsup (fun L => ∑ j ∈ Finset.range n,
      gibbs per (π*α) a g V b L {i | (p.1, p.2 + j * (2 * (π*α))) ∈
        excS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α D (δ L)})
      atTop ≤ 1 := by
  filter_upwards [full_count_event (b := b) hF hr h0 h1 hi hm hν hν' hn hδ D n] with p hp
  exact limsup_count_mean (T := fun L j => {i | (p.1, p.2 + j * (2 * (π*α))) ∈
    excS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α D (δ L)}) hp

/-- 09_segments.tex:160–162 exactly, using exp(−√L) for both boundary conditions. -/
theorem full_count_mean (D n : ℕ) :
    ∀ᵐ p : ℝ × ℝ, limsup (fun L => ∑ j ∈ Finset.range n,
      gibbs per (π*α) a g V b L {i | (p.1, p.2 + j * (2 * (π*α))) ∈
        excS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α D
          (Real.exp (-√(L : ℝ)))}) atTop ≤ 1 := by
  refine full_count_mean_of_le hF hr h0 h1 hi hm hν hν' hn ?_ D n
  intro L
  apply Real.exp_le_exp.2
  apply neg_le_neg
  apply Real.sqrt_le_sqrt
  unfold nA
  exact_mod_cast Nat.le_mul_of_pos_left L (ends per a g).r_pos

end Means

#print axioms full_count_event
#print axioms full_count_mean_of_le
#print axioms full_count_mean
end XXZ.AnnalsGibbs.TBA.Original

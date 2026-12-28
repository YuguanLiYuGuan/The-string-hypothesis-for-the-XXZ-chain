import Original56.DiffPath
import AnnalsGibbs.ClaudeTBAGapC31

/-!
The count of the exceptional segments under translation (09_segments.tex:150-167) for the finite chains at an irrational angle,
Δ = cos πα, 0 < α ≤ 1/2, 0 < ν ≤ 1/2.

χ_L(x,s) indicates that the segment of length D that starts at the height π + s is strict and exceptional,
|Z - 1| + |W - 1| > e^{-√(rL)}; E_M is the mean over the samples of the sector.  The signs of [a_L], [a_R] come from the path
(`gap_path`).

* `count_seq`: limsup Σ_{l<n} χ_L(x, s+2la) ≤ 1 at almost every (x,s) for one sequence of samples.
* `count_mean`: limsup Σ_{l<n} E_M χ_L(x, s+2la) ≤ 1 at almost every (x,s), along a subsequence of every subsequence.
* `area_mean`: limsup ∫ E_M χ_L ≤ 1/n for the normalized area over a set of x of finite positive measure times one period.
* `area_mean_zero`: ∫ E_M χ_L → 0.

The same argument for one sequence of samples is the proof of (5.3) in `diff_path` (`Ang.ED_count`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Bridge Bridge.Steps
open Lim Seg Plane Ang
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

variable (per α a g r) in
/-- The set χ_L = 1 for the sample i: the segment of length D that starts at the height π + s is strict and exceptional. -/
def excSet (D L : ℕ) (i : Sector L (m L)) : Set (ℝ × ℝ) :=
  excS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) α D
    (Real.exp (-√(((ends per a g).r * L : ℕ) : ℝ)))

variable (per α a g V b r) in
/-- The mean E_M χ_L(x,s). -/
def meanExc (D L : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ := gibbs per (π*α) a g V b L {i | p ∈ excSet per α a g r D L i}

theorem excSet_meas (D L : ℕ) (i : Sector L (m L)) : MeasurableSet (excSet per α a g r D L i) :=
  excS_meas (fun l => XiP.h_meas _ _ _ l) (XiP.Qplane_meas _) α D _

theorem excSet_per (D L : ℕ) (i : Sector L (m L)) (x s : ℝ) :
    (x, s + 2*π) ∈ excSet per α a g r D L i ↔ (x, s) ∈ excSet per α a g r D L i :=
  excS_per (Edge.edgeP (ends per a g) (π*α) L) (Qplane_per (r L i)) D _ x s

theorem meanExc_eq (D L : ℕ) (p : ℝ × ℝ) : meanExc V per α a g b r D L p =
    ∫⁻ i, (excSet per α a g r D L i).indicator (fun _ => (1:ℝ≥0∞)) p ∂gibbs per (π*α) a g V b L := by
  have h1 : (fun i => (excSet per α a g r D L i).indicator (fun _ => (1:ℝ≥0∞)) p) =
      {i | p ∈ excSet per α a g r D L i}.indicator fun _ => 1 := by
    funext i
    by_cases hi : p ∈ excSet per α a g r D L i
    · rw [indicator_of_mem hi, indicator_of_mem (show i ∈ {i | p ∈ excSet per α a g r D L i} from hi)]
    · rw [indicator_of_notMem hi, indicator_of_notMem (show i ∉ {i | p ∈ excSet per α a g r D L i} from hi)]
  rw [h1, lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  rfl

theorem meanExc_meas (D L : ℕ) : Measurable (meanExc V per α a g b r D L) := by
  have m2 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (i : Sector L (m L)) =>
      (excSet per α a g r D L i).indicator (fun _ => (1:ℝ≥0∞)) p) :=
    measurable_from_prod_countable_left fun i => measurable_const.indicator (excSet_meas D L i)
  rw [funext (meanExc_eq (per := per) (α := α) (a := a) (g := g) (V := V) (b := b) (r := r) D L)]
  exact m2.lintegral_prod_right'

theorem meanExc_per (D L : ℕ) (x s : ℝ) :
    meanExc V per α a g b r D L (x, s + 2*π) = meanExc V per α a g b r D L (x, s) := by
  unfold meanExc
  exact congrArg _ (Set.ext fun i => excSet_per D L i x s)

theorem ind_sum_le (n : ℕ) (S : Set (ℝ × ℝ)) (u : ℕ → ℝ × ℝ) :
    ∑ l ∈ Finset.range n, S.indicator (fun _ => (1:ℝ≥0∞)) (u l) ≤ n := by
  refine (Finset.sum_le_card_nsmul (Finset.range n) _ 1 fun l _ => ?_).trans (by simp)
  by_cases h : u l ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le

/-- Reverse Fatou for the product measure of the samples: if limsup F_k(ω_k,p) ≤ 1 at almost every p for almost every sequence of
samples, then the means satisfy limsup ∫ F_k(i,p) dP_k(i) ≤ 1 at almost every p (09_segments.tex:157-163). -/
theorem limsup_mean {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] [∀ k, DiscreteMeasurableSpace (Ω k)] [∀ k, Countable (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] {F : ∀ k, Ω k → ℝ × ℝ → ℝ≥0∞} (hF : ∀ k i, Measurable (F k i))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ k i p, F k i p ≤ C)
    (h : ∀ᵐ ω ∂Measure.infinitePi P, ∀ᵐ p : ℝ × ℝ, limsup (fun k => F k (ω k) p) atTop ≤ 1) :
    ∀ᵐ p : ℝ × ℝ, limsup (fun k => ∫⁻ i, F k i p ∂P k) atTop ≤ 1 := by
  have m2 : ∀ k, Measurable fun x : (∀ k, Ω k) × (ℝ × ℝ) => F k (x.1 k) x.2 := fun k => by
    have g1 : Measurable fun y : Ω k × (ℝ × ℝ) => F k y.1 y.2 := measurable_from_prod_countable_right fun i => hF k i
    have g2 : Measurable fun x : (∀ k, Ω k) × (ℝ × ℝ) => x.1 k := (measurable_pi_apply k).comp measurable_fst
    have g3 : Measurable fun x : (∀ k, Ω k) × (ℝ × ℝ) => (x.1 k, x.2) := g2.prodMk measurable_snd
    have g4 := g1.comp g3
    exact g4
  have hs : MeasurableSet {x : (∀ k, Ω k) × (ℝ × ℝ) | limsup (fun k => F k (x.1 k) x.2) atTop ≤ 1} :=
    measurableSet_le (Measurable.limsup m2) measurable_const
  filter_upwards [(Measure.ae_ae_comm hs).1 h] with p hp
  have e2 : ∀ k, ∫⁻ i, F k i p ∂P k = ∫⁻ ω, F k (ω k) p ∂Measure.infinitePi P := fun k =>
    ((measurePreserving_eval_infinitePi P k).lintegral_comp (f := fun i => F k i p) Measurable.of_discrete).symm
  rw [funext e2]
  have m3 : ∀ k, Measurable fun ω : (∀ k, Ω k) => F k (ω k) p := fun k => by
    have g1 : Measurable fun i : Ω k => F k i p := Measurable.of_discrete
    have g2 := g1.comp (measurable_pi_apply k)
    exact g2
  have h5 := limsup_lintegral_le (μ := Measure.infinitePi P) (f := fun k (ω : ∀ k, Ω k) => F k (ω k) p) (fun _ => C) m3
    (fun k => ae_of_all _ fun ω => hb k (ω k) p) (by rw [lintegral_const, measure_univ, mul_one]; exact hC)
  have h6 := lintegral_mono_ae hp
  rw [lintegral_const, measure_univ, mul_one] at h6
  exact h5.trans h6

/-- Translation invariance (09_segments.tex:164-166): f_L is 2π-periodic in the height and at most 1; if every subsequence has a
further one with limsup Σ_{j<n} f_L(x, s+ja) ≤ 1 at almost every point, then the mean of f_L over B times one period has
limsup ≤ 1/n. -/
theorem avg_sub {B : Set ℝ} (hB : volume B ≠ ⊤) (hB0 : volume B ≠ 0) {f : ℕ → ℝ × ℝ → ℝ≥0∞} (hm : ∀ L, Measurable (f L))
    (h1 : ∀ L p, f L p ≤ 1) (hper : ∀ L x s, f L (x, s + 2*π) = f L (x, s)) (a t : ℝ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ p : ℝ × ℝ, limsup (fun k => ∑ j ∈ Finset.range n, f (φ (ψ k)) (p.1, p.2 + j * a)) atTop ≤ 1) :
    limsup (fun L => (∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p) / volume (B ×ˢ Ioc t (t + 2*π))) atTop ≤ 1 / n := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨c, h2, h3⟩ := exists_between hc
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop (frequently_lt_of_lt_limsup (by isBoundedDefault) h3)
  obtain ⟨ψ, hψ, h5⟩ := h φ hφ
  have h6 := avg_le hB hB0 (f := fun k => f (φ (ψ k))) (fun k => hm _) (fun k p => h1 _ p) (fun k x s => hper _ x s) a t hn h5
  refine absurd (h2.trans_le ?_) (not_lt.2 h6)
  exact le_limsup_of_frequently_le (Eventually.of_forall fun k => (h4 (ψ k)).le).frequently (by isBoundedDefault)

section Chain
variable (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hi hm hν hν' hn hz

omit hF hr hi hm hn in
/-- limsup Σ_{l<n} χ_L(x, s+2la) ≤ 1 at almost every point for one sequence of samples along which the limits (3.15) hold: a
maximal exceptional segment excludes all the others (09_segments.tex:153-156). -/
theorem count_seq (e1 : len α = ⊤) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ω : ∀ k, Sector (φ k) (m (φ k))}
    (h : Lim315 per α a g r (JD α (hE (len α) α b z)) φ ω) (D n : ℕ) : ∀ᵐ p : ℝ × ℝ,
    limsup (fun k => ∑ l ∈ Finset.range n,
      (excSet per α a g r D (φ k) (ω k)).indicator (fun _ => (1:ℝ≥0∞)) (p.1, p.2 + l * (2 * (π*α)))) atTop ≤ 1 := by
  have h3 := ptF_seq hφ h
  have hL := isLen_len h0 h1
  have hG := fun (j : ℕ) (hj : 1 ≤ j) => gap_path h0 h1 hν hν' hz hj (by rw [e1]; exact le_top)
  rw [e1] at h3 hL hG
  exact limsup_count hL (fun k => Edge.edgeP (ends per a g) (π*α) (φ k)) hG h3 D n

/-- **limsup Σ_{l<n} E_M χ_L(x, s+2la) ≤ 1** (09_segments.tex:157-163) for all D and n at almost every (x,s): every subsequence φ
of the lengths has a further one along which this holds. -/
theorem count_mean {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ D n : ℕ, ∀ᵐ p : ℝ × ℝ,
    limsup (fun k => ∑ l ∈ Finset.range n, meanExc V per α a g b r D (φ (ψ k)) (p.1, p.2 + l * (2 * (π*α)))) atTop ≤ 1 := by
  obtain ⟨ψ, hψ, h2⟩ := lim_seq hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, fun D n => ?_⟩
  have e1 := (len_eq_top_iff h0 h1).2 hi
  have h3 := limsup_mean (fun k => gibbs per (π*α) a g V b (φ (ψ k))) (C := n) (F := fun k i p => ∑ l ∈ Finset.range n,
    (excSet per α a g r D (φ (ψ k)) i).indicator (fun _ => (1:ℝ≥0∞)) (p.1, p.2 + l * (2 * (π*α))))
    (fun k i => Finset.measurable_fun_sum _ fun l _ => (measurable_const.indicator (excSet_meas D _ i)).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 + l * (2 * (π*α))))) (ENNReal.natCast_ne_top n)
    (fun k i p => ind_sum_le n _ _)
    (h2.mono fun ω hω => count_seq h0 h1 hν hν' hz e1 (φ := fun k => φ (ψ k)) (hφ.comp hψ).tendsto_atTop hω D n)
  filter_upwards [h3] with p hp
  refine le_of_eq_of_le (congrArg (fun u => limsup u atTop) (funext fun k => ?_)) hp
  rw [lintegral_finsetSum _ fun l _ => Measurable.of_discrete]
  exact Finset.sum_congr rfl fun l _ => meanExc_eq D _ _

/-- **limsup ∫ E_M χ_L ≤ 1/n** (09_segments.tex:164-166): the average over B times one period (t, t+2π] of the height, B a set of
finite positive measure on the line. -/
theorem area_mean {B : Set ℝ} (hB : volume B ≠ ⊤) (hB0 : volume B ≠ 0) (D : ℕ) (t : ℝ) {n : ℕ} (hn0 : n ≠ 0) :
    limsup (fun L => (∫⁻ p in B ×ˢ Ioc t (t + 2*π), meanExc V per α a g b r D L p) / volume (B ×ˢ Ioc t (t + 2*π))) atTop ≤
      1 / n := by
  have h2 : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ p : ℝ × ℝ, limsup (fun k =>
      ∑ l ∈ Finset.range n, meanExc V per α a g b r D (φ (ψ k)) (p.1, p.2 + l * (2 * (π*α)))) atTop ≤ 1 := fun φ hφ => by
    obtain ⟨ψ, hψ, h5⟩ := count_mean hF hr h0 h1 hi hm hν hν' hn hz hφ
    exact ⟨ψ, hψ, h5 D n⟩
  exact avg_sub hB hB0 (f := fun L => meanExc V per α a g b r D L) (fun L => meanExc_meas D L) (fun L p => prob_le_one)
    (fun L x s => meanExc_per D L x s) (2 * (π*α)) t hn0 h2

/-- **∫ E_M χ_L → 0** (09_segments.tex:166-167). -/
theorem area_mean_zero {B : Set ℝ} (hB : volume B ≠ ⊤) (D : ℕ) (t : ℝ) :
    Tendsto (fun L => ∫⁻ p in B ×ˢ Ioc t (t + 2*π), meanExc V per α a g b r D L p) atTop (𝓝 0) := by
  have e1 : volume (B ×ˢ Ioc t (t + 2*π)) = volume B * ENNReal.ofReal (2*π) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; congr 2; ring
  by_cases hB0 : volume B = 0
  · refine tendsto_const_nhds.congr fun L => ?_
    rw [Measure.restrict_eq_zero.2 (by rw [e1, hB0, zero_mul]), lintegral_zero_measure]
  have hC' : volume (B ×ˢ Ioc t (t + 2*π)) ≠ ⊤ := by rw [e1]; exact ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  have hC0 : volume (B ×ˢ Ioc t (t + 2*π)) ≠ 0 := by
    rw [e1]; exact mul_ne_zero hB0 (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have h2 : limsup (fun L => (∫⁻ p in B ×ˢ Ioc t (t + 2*π), meanExc V per α a g b r D L p) /
      volume (B ×ˢ Ioc t (t + 2*π))) atTop ≤ 0 := by
    refine ge_of_tendsto (x := atTop) (f := fun n : ℕ => (1:ℝ≥0∞) / n) ?_ ((eventually_ge_atTop 1).mono fun n h3 =>
      area_mean hF hr h0 h1 hi hm hν hν' hn hz hB hB0 D t (by omega))
    simpa only [one_div] using ENNReal.tendsto_inv_nat_nhds_zero
  have h3 : Tendsto (fun L => (∫⁻ p in B ×ˢ Ioc t (t + 2*π), meanExc V per α a g b r D L p) /
      volume (B ×ˢ Ioc t (t + 2*π))) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le h2
  have h4 := ENNReal.Tendsto.mul_const h3 (b := volume (B ×ˢ Ioc t (t + 2*π))) (Or.inr hC')
  rw [zero_mul] at h4
  exact h4.congr fun L => ENNReal.div_mul_cancel hC0 hC'
end Chain

#print axioms count_seq
#print axioms count_mean
#print axioms area_mean
#print axioms area_mean_zero

end XXZ.AnnalsGibbs.TBA.Original

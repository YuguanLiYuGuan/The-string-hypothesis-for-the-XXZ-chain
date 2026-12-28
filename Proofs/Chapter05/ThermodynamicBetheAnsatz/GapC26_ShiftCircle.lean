import AnnalsGibbs.ClaudeTBAGapC25
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
The count of exceptional segments under translation (09_segments.tex:150-167), for irrational α, 0 < α ≤ 1/2.

Let χ_L(x,s) indicate that the segment of length D that starts at the height π + s is strict and exceptional, that is
|Z - 1| + |W - 1| > e^{-√N}, for one sample of each length L.  Along a sequence of samples with the limits (3.15) at almost every
point, and if the exponents of a_L and a_R are negative in every row (`Gap`, Lemma 5.1 for the limits, proved in `XiP.gap_ae`),

* `count_ae`, `limsup_count`: limsup_L Σ_{l<n} χ_L(x, s+2la) ≤ 1 for almost every (x,s);
* `avg_zero`: by reverse Fatou and translation invariance the integrals of χ_L over a set B of finite measure times one period
  tend to zero (the proof bounds limsup_L by 2π|B|/n for every n);
* `exc_vol`: on a compact part of the strip |y| < πc_R the area of the points with |Z - 1| + |W - 1| > e^{-√N} tends to zero;
* `exc_prob`: the same for the mean over the samples, from (3.15) in measure;
* `ED_count`: hence (5.3) for the limit potentials.

The statements for the mean over the samples are continued in `ClaudeTBAGapC31`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ}

/-! ### Reverse Fatou and translation invariance -/

/-- The integral of a function with period 2π over one period does not change under translations. -/
theorem shift_circle {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hper : Function.Periodic g (2*π)) (t c : ℝ) :
    ∫⁻ s in Ioc t (t + 2*π), g (s + c) = ∫⁻ s in Ioc t (t + 2*π), g s := by
  have h1 := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage
    (measurableSet_Ioc (a := t + c) (b := t + c + 2*π)) hg
  have h2 : (fun s : ℝ => s + c) ⁻¹' Ioc (t + c) (t + c + 2*π) = Ioc t (t + 2*π) := by
    ext s
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [h2] at h1
  rw [h1]
  have h3 : ∀ (v : AddSubgroup.zmultiples (2*π)) (s : ℝ), g (v +ᵥ s) = g s := by
    rintro ⟨v, hv⟩ s
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hv
    change g (n • (2*π) + s) = g s
    rw [add_comm]
    exact (hper.zsmul n) s
  exact (isAddFundamentalDomain_Ioc Real.two_pi_pos (t + c) volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos t volume) g h3

/-- The integral over a set B times one period does not change under translations of the second variable. -/
theorem shift_period {B : Set ℝ} {f : ℝ × ℝ → ℝ≥0∞} (hm : Measurable f) (hper : ∀ x s, f (x, s + 2*π) = f (x, s)) (t c : ℝ) :
    ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f (p.1, p.2 + c) = ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f p := by
  have hc : Measurable fun p : ℝ × ℝ => f (p.1, p.2 + c) := hm.comp (by fun_prop)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hc.aemeasurable, lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun x => shift_circle (g := fun s => f (x, s)) (hm.comp (by fun_prop)) (fun s => hper x s) t c

/-- **Reverse Fatou and translation invariance** (09_segments.tex:164-167): let f_L ≤ 1 be functions with period 2π in s such that
limsup_L Σ_{j<n} f_L(x, s+ja) ≤ 1 for every n at almost every point.  Then their integrals over B times one period tend to
zero, for every set B of finite measure. -/
theorem avg_zero {B : Set ℝ} (hB : volume B ≠ ⊤) {f : ℕ → ℝ × ℝ → ℝ≥0∞} (hm : ∀ L, Measurable (f L)) (h1 : ∀ L p, f L p ≤ 1)
    (hper : ∀ L x s, f L (x, s + 2*π) = f L (x, s)) (a t : ℝ)
    (h : ∀ n : ℕ, ∀ᵐ p : ℝ × ℝ, limsup (fun L => ∑ j ∈ Finset.range n, f L (p.1, p.2 + j * a)) atTop ≤ 1) :
    Tendsto (fun L => ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p) atTop (𝓝 0) := by
  set C : ℝ≥0∞ := volume (B ×ˢ Ioc t (t + 2*π)) with hC
  have hC' : C ≠ ⊤ := by
    rw [hC, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  have hj : ∀ (L j : ℕ), Measurable fun p : ℝ × ℝ => f L (p.1, p.2 + j * a) := fun L j => (hm L).comp (by fun_prop)
  -- n ∫ f_L is the integral of the sum
  have h2 : ∀ n : ℕ, limsup (fun L => (n : ℝ≥0∞) * ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p) atTop ≤ C := fun n => by
    have e1 : ∀ L, (n : ℝ≥0∞) * ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p =
        ∫⁻ p in B ×ˢ Ioc t (t + 2*π), ∑ j ∈ Finset.range n, f L (p.1, p.2 + j * a) := fun L => by
      have e2 : ∀ j ∈ Finset.range n, ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L (p.1, p.2 + j * a) =
          ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p := fun j _ => shift_period (hm L) (hper L) t (j * a)
      rw [lintegral_finsetSum _ fun j _ => hj L j, Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [e1]
    refine (limsup_lintegral_le (fun _ => (n : ℝ≥0∞)) (fun L => Finset.measurable_fun_sum _ fun j _ => hj L j)
      (fun L => Eventually.of_forall fun p => ?_) ?_).trans ?_
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => h1 L _).trans ?_
      rw [Finset.card_range, nsmul_one]
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hC'
    · refine (lintegral_mono_ae (ae_restrict_of_ae (h n))).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact Eventually.of_forall fun L => by rw [hε']; exact le_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hC'
  filter_upwards [eventually_lt_of_limsup_lt ((h2 n).trans_lt hn)] with L hL
  exact (lt_of_mul_lt_mul_left' hL).le

/-! ### Exceptional segments as subsets of the plane -/

/-- |Z_{0D} - 1| + |W_{0D} - 1| at w for the edge factors e_l and Q_l = Q(w + (2l-1)it). -/
def devP (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (D : ℕ) (w : ℂ) : ℝ :=
  Seg.dev (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) 0 D

/-- The points (x,s) at which the segment of length D that starts at the height π + s is strict and exceptional with the
threshold δ. -/
def excS (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (D : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | StrictSeg (hT α p.1 p.2) 0 D ∧ δ < devP e Q (π*α) D (wL (p.1, π + p.2))}

section One
variable {t : ℝ} {e k : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}

theorem devP_per (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (D : ℕ) (w : ℂ) :
    devP e Q t D (w + (2 * π : ℝ) * Complex.I) = devP e Q t D w := by
  obtain ⟨ς, h1, h2⟩ := he.per
  obtain ⟨ς', h3, h4⟩ := hQ
  have h0 : ς ≠ 0 := by rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  have h5 : ς' ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact zero_ne_one h3
  have e1 : (fun l : ℕ => Q (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => ς' * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l; rw [← h4]; congr 1; ring
  unfold devP
  rw [e1]
  simp only [h2]
  exact Seg.dev_smul _ _ h0 h5 0 D

theorem devP_zper (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (D : ℕ) (w : ℂ)
    (m : ℤ) : devP e Q t D (w + m * ((2 * π : ℝ) * Complex.I)) = devP e Q t D w :=
  (Function.Periodic.int_mul (f := devP e Q t D) (c := ((2 * π : ℝ) : ℂ) * Complex.I) (devP_per he hQ D) m) w

/-- The segment (i, i+D) at w is the segment (0,D) at w + 2it·i. -/
theorem dev_tr (he : EdgeP t e k) (i D : ℕ) {w : ℂ} (h0 : e i w ≠ 0) :
    Seg.dev (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) i (i + D) =
      devP e Q t D (w + (2 * i * t : ℝ) * Complex.I) := by
  have hk : k i w ≠ 0 := fun h => h0 (by have := he.tr i 0 w; rwa [zero_add, h, zero_mul] at this)
  have h1 := Seg.dev_shift (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) i 0 D
  rw [zero_add, add_comm D i] at h1
  rw [h1]
  have h2 := Seg.dev_smul (fun l => e l (w + (2 * i * t : ℝ) * Complex.I))
    (fun l : ℕ => Q (w + (2 * i * t : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) hk one_ne_zero 0 D
  unfold devP
  rw [← h2]
  congr 1
  · funext l; exact he.tr i l w
  · funext l
    rw [one_mul]; congr 1; push_cast; ring

theorem strict_shift (α x s : ℝ) (m D : ℕ) :
    StrictSeg (hT α x s) m (m + D) ↔ StrictSeg (hT α x (s + 2 * m * (π*α))) 0 D := by
  have e : ∀ l : ℕ, hT α x (s + 2 * m * (π*α)) l = hT α x s (m + l) := fun l => by
    unfold hT; congr 1; push_cast; ring
  unfold StrictSeg
  simp only [e, Nat.add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, fun l a b => h2 (m + l) (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun l a b => ?_⟩
    have h3 := h2 (l - m) (by omega) (by omega)
    rwa [show m + (l - m) = l by omega] at h3

theorem hT_meas (α : ℝ) (l : ℕ) : Measurable fun p : ℝ × ℝ => hT α p.1 p.2 l := by
  unfold hT Th
  exact (Real.measurable_log.comp (by fun_prop)).div_const 2

theorem devP_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (t : ℝ) (D : ℕ) : Measurable (devP e Q t D) := by
  have hq : ∀ l : ℕ, Measurable fun w : ℂ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := fun l => hQ.comp (by fun_prop)
  have hF : ∀ a b : ℕ, Measurable fun w : ℂ =>
      Fu (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) a b := fun a b => XiP.Fu_meas he hq a b
  have h1 : ∀ {A B C D : ℂ → ℂ}, Measurable A → Measurable B → Measurable C → Measurable D →
      Measurable fun w => ‖A w * B w / (C w * D w) - 1‖ := fun a b c d => (((a.mul b).div (c.mul d)).sub_const 1).norm
  exact (h1 (hF 0 D) (hq (0+1)) (he 0) (hq D)).add (h1 (hF (0+1) (D+1)) (hq D) (he D) (hq (0+1)))

theorem excS_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (α : ℝ) (D : ℕ) (δ : ℝ) :
    MeasurableSet (excS e Q α D δ) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | StrictSeg (hT α p.1 p.2) 0 D} := by
    have h2 : {p : ℝ × ℝ | StrictSeg (hT α p.1 p.2) 0 D} = {_p : ℝ × ℝ | 0 < D} ∩ ⋂ l : ℕ, {p : ℝ × ℝ | 0 < l → l < D →
        hT α p.1 p.2 l < hT α p.1 p.2 0 ∧ hT α p.1 p.2 l < hT α p.1 p.2 D} := by
      ext p; simp only [StrictSeg, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [h2]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun l => ?_)
    by_cases hl : 0 < l ∧ l < D
    · simp only [hl.1, hl.2, true_imp_iff]
      exact (measurableSet_lt (hT_meas α l) (hT_meas α 0)).inter (measurableSet_lt (hT_meas α l) (hT_meas α D))
    · have h3 : {p : ℝ × ℝ | 0 < l → l < D → hT α p.1 p.2 l < hT α p.1 p.2 0 ∧ hT α p.1 p.2 l < hT α p.1 p.2 D} = univ :=
        eq_univ_of_forall fun p a b => absurd ⟨a, b⟩ hl
      rw [h3]; exact MeasurableSet.univ
  refine h1.inter (measurableSet_lt measurable_const ((devP_meas he hQ _ D).comp (wL_meas.comp ?_)))
  fun_prop

theorem excS_per (he : EdgeP (π*α) e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (D : ℕ) (δ : ℝ)
    (x s : ℝ) : (x, s + 2*π) ∈ excS e Q α D δ ↔ (x, s) ∈ excS e Q α D δ := by
  have h1 : hT α x (s + 2*π) = hT α x s := funext fun l => by
    unfold hT
    rw [← Th_per x (s + 2 * l * (π*α)) 1]; congr 1; push_cast; ring
  have h2 : wL (x, π + (s + 2*π)) = wL (x, π + s) + (2 * π : ℝ) * Complex.I := by unfold wL; push_cast; ring
  unfold excS
  simp only [mem_ofPred_eq]
  rw [h1, h2, devP_per he hQ]

end One

/-! ### The count along a sequence of samples -/

section Seq
variable {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {e k : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
  (hL : IsLen α ⊤) (he : ∀ L, EdgeP (π*α) (e L) (k L)) (hG : ∀ r : ℕ, 1 ≤ r → Gap α H r)
  (h : ∀ᵐ p : ℝ × ℝ, PtF α H ⊤ p.1 p.2 N (fun L l => e L l (wL (p.1, π + p.2)))
    (fun L l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)))
include hL he hG h

open Classical in
/-- **At most one exceptional segment among the translates** (09_segments.tex:155-163): if the limits (3.15) hold along the
sequence of samples at almost every point and the exponents of a_L and a_R are negative in every row (`Gap`), then for almost
every (x,s) and all n, D, for large N at most one of the segments of length D that start at the heights π + s + 2la, 0 ≤ l < n,
is strict with |Z - 1| + |W - 1| > e^{-√N}. -/
theorem count_ae : ∀ᵐ p : ℝ × ℝ, ∀ n D : ℕ, ∀ᶠ L in atTop, (Finset.filter (fun l : ℕ =>
    (p.1, p.2 + l * (2 * (π*α))) ∈ excS (e L) (Q L) α D (Real.exp (-√(N L)))) (Finset.range n)).card ≤ 1 := by
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a2 : ∀ᵐ p : ℝ × ℝ, Gen α p.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_gen α)
  have a3 := ae_all_iff.2 fun M : ℕ => ae_sh (-(2 * M * (π*α))) h
  have a4 := ae_all_iff.2 fun M : ℕ => ae_sh (-(2 * M * (π*α)))
    (ae_all_iff.2 fun R : ℕ => Pos_ae (α := α) (H := H) (R := R) fun r h1 _ => hG r h1)
  filter_upwards [a1, a2, a3, a4] with p b1 b2 b3 b4 n D
  simp only [← sub_eq_add_neg] at b3 b4
  obtain ⟨M, hM⟩ := count_at hL b1 b2 (e := fun M L l => e L l (wL (p.1, π + (p.2 - 2 * M * (π*α)))))
    (q := fun M L l => Q L (wL (p.1, π + (p.2 - 2 * M * (π*α))) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) b3 b4 n D
  filter_upwards [hM] with L hL'
  refine (Finset.card_le_card fun l hl => ?_).trans hL'
  rw [Finset.mem_filter] at hl ⊢
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, ?_, ?_⟩
  · rw [strict_shift]
    convert h2 using 2; push_cast; ring
  · rw [dev_tr (he L) (M + l) D ((b3 M).he L (M + l))]
    convert h3 using 2; unfold wL; push_cast; ring

/-- **limsup_L Σ_{l<n} χ_L(x, s+2la) ≤ 1** at almost every point, for one sample of each length and under the premises of
`count_ae` (09_segments.tex:157-163).  The display of the text has the mean E_M χ_L: `mean_count`. -/
theorem limsup_count (D n : ℕ) : ∀ᵐ p : ℝ × ℝ, limsup (fun L => ∑ l ∈ Finset.range n,
    (excS (e L) (Q L) α D (Real.exp (-√(N L)))).indicator (fun _ => (1:ℝ≥0∞)) (p.1, p.2 + l * (2 * (π*α)))) atTop ≤ 1 := by
  classical
  filter_upwards [count_ae hL he hG h] with p hp
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hp n D] with L hL'
  have e1 : ∑ l ∈ Finset.range n, (excS (e L) (Q L) α D (Real.exp (-√(N L)))).indicator (fun _ => (1:ℝ≥0∞))
      (p.1, p.2 + l * (2 * (π*α))) = ((Finset.filter (fun l : ℕ =>
        (p.1, p.2 + l * (2 * (π*α))) ∈ excS (e L) (Q L) α D (Real.exp (-√(N L)))) (Finset.range n)).card : ℝ≥0∞) := by
    simp only [indicator_apply]
    rw [Finset.sum_boole]
  rw [e1]
  exact_mod_cast hL'

variable (hQ : ∀ L, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L (w + (2 * π : ℝ) * Complex.I) = ς * Q L w)
  (hem : ∀ L l, Measurable (e L l)) (hQm : ∀ L, Measurable (Q L))
include hQ hem hQm

/-- **The exceptional sets have vanishing area** (09_segments.tex:164-167): over a set B of finite measure and one period in s,
for one sample of each length and under the premises of `count_ae`. -/
theorem excS_zero {B : Set ℝ} (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (D : ℕ) (t : ℝ) :
    Tendsto (fun L => volume (excS (e L) (Q L) α D (Real.exp (-√(N L))) ∩ B ×ˢ Ioc t (t + 2*π))) atTop (𝓝 0) := by
  have h1 := avg_zero hB' (f := fun L => (excS (e L) (Q L) α D (Real.exp (-√(N L)))).indicator fun _ => (1:ℝ≥0∞))
    (fun L => measurable_const.indicator (excS_meas (hem L) (hQm L) α D _)) (fun L p => indicator_le_self' (fun _ _ => zero_le) p)
    (fun L x s => by
      classical
      simp only [indicator_apply, excS_per (he L) (hQ L)])
    (2 * (π*α)) t fun n => limsup_count hL he hG h D n
  refine h1.congr fun L => ?_
  rw [lintegral_indicator_const (excS_meas (hem L) (hQm L) α D _), one_mul,
    Measure.restrict_apply (excS_meas (hem L) (hQm L) α D _)]

/-- **|Z - 1| + |W - 1| ≤ e^{-√N} outside a set of vanishing area** (09_segments.tex:150-167): for irrational α, every row R and
a compact subset K of the strip |y| < πc_R, for one sample of each length and under the premises of `count_ae`. -/
theorem exc_vol {R : ℕ} (hR : 1 ≤ R) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c) :
    Tendsto (fun L => volume {p ∈ K | Real.exp (-√(N L)) <
      devP (e L) (Q L) (π*α) ((row α R).u + (row α R).v) (wP α R p)}) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0:ℝ)
  have hu1 := u_pos α R hR
  have hv1 := v_pos α R
  have hI := (hL.adm hR le_top).inv R le_rfl
  have hA := (hL.adm hR le_top).arc R hR le_rfl |>.A_lt hI hu1
  set b := (row α R).σ * π * (row α R).d with hb
  have h1 := excS_zero hL he hG h hQ hem hQm (measurableSet_closedBall (x := (0:ℝ)) (ε := C)) measure_closedBall_lt_top.ne
    ((row α R).u + (row α R).v) (-π)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le) fun L => ?_
  set S := excS (e L) (Q L) α ((row α R).u + (row α R).v) (Real.exp (-√(N L))) ∩
    Metric.closedBall (0:ℝ) C ×ˢ Ioc (-π) (-π + 2*π) with hS
  have mS : MeasurableSet S :=
    (excS_meas (hem L) (hQm L) α _ _).inter (measurableSet_closedBall.prod measurableSet_Ioc)
  rw [← Exc.vol_shift mS (-b)]
  refine measure_mono_ae ?_
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  filter_upwards [a1] with p hx hp
  obtain ⟨hpK, hp2⟩ := hp
  have hy := hKs p hpK
  have hs : p.2 - -b + 2 * ((0:ℕ):ℝ) * (π*α) = p.2 + (row α R).σ * π * (row α R).d + ((0:ℤ):ℝ) * (2*π) := by
    rw [hb]; push_cast; ring
  have hbd : |b| ≤ π * (row α R).d := by
    rw [hb]
    rcases Plane.sg_cases α R with h2 | h2 <;> rw [h2]
    · rw [one_mul, abs_of_nonneg (mul_nonneg hπ.le hI.d_nonneg)]
    · rw [abs_of_nonpos (by nlinarith [mul_nonneg hπ.le hI.d_nonneg])]; linarith
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  obtain ⟨b1, b2⟩ := abs_le.1 hbd
  have hdA : (row α R).d = (row α R).A - (row α R).c := rfl
  have hπA : π * (row α R).A < π := by nlinarith [hI.c_pos]
  have hπd : π * (row α R).d = π * (row α R).A - π * (row α R).c := by rw [hdA]; ring
  refine ⟨⟨?_, ?_⟩, hC ⟨p, hpK, rfl⟩, ?_⟩
  · exact (strict_hT hL hx _ (by omega)).2 ⟨R, hR, le_top, by omega, p.2, hy, 0, hs⟩
  · obtain ⟨m, hm⟩ := wP_eq α R 0 0 (x := p.1) hs
    have hm' : wL (p.1, π + (p.2 - -b)) = wP α R p + m * ((2 * π : ℝ) * Complex.I) := by
      rw [← hm]; push_cast; ring
    change _ < devP (e L) (Q L) (π*α) _ (wL (p.1, π + (p.2 - -b)))
    rw [hm', devP_zper (he L) (hQ L)]
    exact hp2
  · constructor <;> change _ <;> linarith

end Seq

/-! ### (5.3) from the count -/

/-- If [z] → E ≠ 0, then |z - 1| ≥ 1/2 for large N. -/
theorem far_of_lm {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {z : ℕ → ℂ} {E : ℝ} (h : Seg.Lm N z E) (hE : E ≠ 0) :
    ∀ᶠ L in atTop, 1/2 ≤ ‖z L - 1‖ := by
  have h2 : (0:ℝ) < 1/2 := by norm_num
  rcases lt_or_gt_of_ne hE with h0 | h0
  · have h1 := (Seg.tendsto_zero hN h.2 h0).norm
    rw [norm_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds h2)] with L hL
    have h3 := norm_sub_norm_le (1:ℂ) (z L)
    rw [norm_one, norm_sub_rev] at h3
    linarith
  · have h1 := (Seg.tendsto_zero hN (Seg.lm_one.div h).2 (by linarith)).norm
    rw [norm_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds h2), h.1] with L hL hz
    have h3 := norm_sub_norm_le (z L) (1:ℂ)
    rw [norm_div, norm_one, div_lt_div_iff₀ (norm_pos_iff.2 hz) two_pos] at hL
    rw [norm_one] at h3
    linarith

/-- **(5.3) at irrational angles from the count of exceptional segments** (09_segments.tex:150-167), for the limit potential V
of a sequence of samples with the limits (3.15) and (5.2) at almost every point, if the exponents of a_L and a_R are negative in
every row (`Gap`, proved in `XiP.gap_ae`).  In measure, for the potentials of the samples: `diff_count`. -/
theorem ED_count (hL : IsLen α ⊤) {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ → ℝ} {N κ : ℕ → ℝ} {e k : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
    (he : ∀ L, EdgeP (π*α) (e L) (k L)) (hG : ∀ r : ℕ, 1 ≤ r → Gap α H r)
    (hQ : ∀ L, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L (w + (2 * π : ℝ) * Complex.I) = ς * Q L w)
    (hem : ∀ L l, Measurable (e L l)) (hQm : ∀ L, Measurable (Q L)) (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2)
    (hVp : ∀ (x s : ℝ) (m : ℤ), V x (s + m * (2*π)) = V x s)
    (h : ∀ᵐ p : ℝ × ℝ, PtL α H ⊤ (V p.1) p.1 p.2 N κ (fun L l => e L l (wL (p.1, π + p.2)))
      (fun L l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) {R : ℕ} (hR : 1 ≤ R) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c → ED α H (V p.1) R p.1 p.2 = 0 := by
  have hu1 := u_pos α R hR
  have hv1 := v_pos α R
  have mE : Measurable fun p : ℝ × ℝ => ED α H (V p.1) R p.1 p.2 := Exc.E_meas hV (Exc.XDh_meas α H R) _ _
  -- it suffices to treat compact parts of the strip
  suffices key : ∀ m : ℕ, volume {p ∈ Icc (-(m:ℝ)) m ×ˢ Icc (-(π * (row α R).c - 1/((m:ℝ)+1))) (π * (row α R).c - 1/((m:ℝ)+1)) |
      ED α H (V p.1) R p.1 p.2 ≠ 0} = 0 by
    filter_upwards [ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (key m)] with p hp hy
    by_contra h0
    obtain ⟨m1, hm1⟩ := exists_nat_ge |p.1|
    obtain ⟨m2, hm2⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
    refine hp (max m1 m2) ⟨⟨abs_le.1 (hm1.trans (by exact_mod_cast le_max_left _ _)), abs_le.1 ?_⟩, h0⟩
    have h1 : 1/(((max m1 m2 : ℕ):ℝ)+1) ≤ 1/((m2:ℝ)+1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (m2:ℝ) ≤ ((max m1 m2 : ℕ) : ℝ) := by exact_mod_cast le_max_right m1 m2
      linarith
    linarith
  intro m
  set K : Set (ℝ × ℝ) := Icc (-(m:ℝ)) m ×ˢ Icc (-(π * (row α R).c - 1/((m:ℝ)+1))) (π * (row α R).c - 1/((m:ℝ)+1)) with hK
  have cK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hm0 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  have sK : ∀ p ∈ K, |p.2| < π * (row α R).c := fun p hp => (abs_le.2 hp.2).trans_lt (by linarith)
  have h1 := exc_vol hL he hG (h.mono fun p hp => hp.toPtF) hQ hem hQm hR cK sK
  set S : ℕ → Set (ℝ × ℝ) := fun L => {p ∈ K | Real.exp (-√(N L)) <
      devP (e L) (Q L) (π*α) ((row α R).u + (row α R).v) (wP α R p)} with hS
  have mS : ∀ L, MeasurableSet (S L) := fun L => cK.measurableSet.inter
    (measurableSet_lt measurable_const ((devP_meas (hem L) (hQm L) _ _).comp (XiP.wP_meas α R)))
  set E : Set (ℝ × ℝ) := {p ∈ K | ED α H (V p.1) R p.1 p.2 ≠ 0} with hE
  have mE' : MeasurableSet E := cK.measurableSet.inter (mE (measurableSet_singleton 0).compl)
  -- almost every point of E is exceptional for large N
  have h2 : Tendsto (fun L => volume (E \ S L)) atTop (𝓝 0) := by
    refine XiP.vol_zero cK (fun L => mE'.diff (mS L)) (fun L p hp => hp.1.1) ?_
    filter_upwards [ae_sh ((row α R).σ * π * (row α R).d) h] with p hp hpK
    by_cases h0 : ED α H (V p.1) R p.1 p.2 = 0
    · exact Eventually.of_forall fun L h3 => h3.1.2 h0
    have hy := sK p hpK
    set s := p.2 + (row α R).σ * π * (row α R).d with hs
    have hs' : s + 2 * ((0:ℕ):ℝ) * (π*α) = p.2 + (row α R).σ * π * (row α R).d + ((0:ℤ):ℝ) * (2*π) := by
      rw [hs]; push_cast; ring
    obtain ⟨a1, -⟩ := hp.lF R hR le_top 0 0 p.2 hy hs'
    have a2 : Seg.Lm N (fun L => e L 0 (wL (p.1, π + s))) (Th p.1 (p.2 + (row α R).σ * π * (row α R).d)) := by
      refine ⟨Eventually.of_forall fun L => hp.he L 0, ?_⟩
      have a3 := hp.le 0
      rwa [show s + 2 * ((0:ℕ):ℝ) * (π*α) = p.2 + (row α R).σ * π * (row α R).d by rw [hs]; push_cast; ring] at a3
    have a4 := hp.lq 1
    have a5 := hp.lq ((row α R).u + (row α R).v)
    have a6 := Seg.lm_ratio a1 a2 (fun L => hp.hq L _) (fun L => hp.hq L _) a4 a5
    obtain ⟨mφ, hmφ⟩ := phD_int α R
    have hd : phD α R = π * (1 - (row α R).σ * (row α R).d) - ((row α R).u + (row α R).v) * (π * α) := rfl
    -- the exponent of Z is ED
    have a7 : Seg.Lm N (fun L => Seg.Zl (fun l => e L l (wL (p.1, π + s)))
        (fun l : ℕ => Q L (wL (p.1, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) 0 ((row α R).u + (row α R).v))
        (ED α H (V p.1) R p.1 p.2) := by
      have b1 : V p.1 (s + (2 * ((1:ℕ):ℝ) - 1) * (π*α)) = V p.1 (p.2 + (row α R).σ * π * (row α R).d + π*α) := by
        congr 1; rw [hs]; push_cast; ring
      have b2 : V p.1 (s + (2 * (((row α R).u + (row α R).v : ℕ):ℝ) - 1) * (π*α)) =
          V p.1 (p.2 - (row α R).σ * π * (row α R).d - π*α) := by
        rw [← hVp p.1 (p.2 - (row α R).σ * π * (row α R).d - π*α) (1 - mφ)]
        congr 1; rw [hs]; push_cast; linear_combination 2 * hd - 2 * hmφ
      rw [b1, b2] at a6
      unfold ED
      simpa only [Seg.Zl, Nat.zero_add] using a6
    -- so |Z - 1| does not tend to zero
    have a8 : ∀ᶠ L in atTop, 1/2 ≤ ‖Seg.Zl (fun l => e L l (wL (p.1, π + s)))
        (fun l : ℕ => Q L (wL (p.1, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) 0 ((row α R).u + (row α R).v) - 1‖ :=
      far_of_lm hp.hN a7 h0
    have a9 : Tendsto (fun L => Real.exp (-√(N L))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hp.hN))
    filter_upwards [a8, a9.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with L b1 b2 b3
    refine b3.2 ⟨hpK, ?_⟩
    obtain ⟨m', hm'⟩ := wP_eq α R 0 0 (x := p.1) hs'
    have hw : wL (p.1, π + s) = wP α R p + m' * ((2 * π : ℝ) * Complex.I) := by
      rw [← hm']; push_cast; ring
    rw [← devP_zper (he L) (hQ L) _ _ m', ← hw]
    exact b2.trans_le (b1.trans (le_add_of_nonneg_right (norm_nonneg _)))
  have h3 : volume E ≤ 0 := by
    refine ge_of_tendsto' (by simpa using h2.add h1) fun L => ?_
    refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
    by_cases h4 : p ∈ S L
    · exact Or.inr h4
    · exact Or.inl ⟨hp, h4⟩
  exact le_antisymm h3 zero_le

/-! ### In probability -/

section Prob
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] (hL : IsLen α ⊤) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hL hI hI0 hId hr hν h315

/-- **The exceptional segments in probability** (09_segments.tex:150-167): for irrational α, every row R and a compact subset K of
the strip |y| < πc_R, the mean over the samples of the area of the points of K with |Z - 1| + |W - 1| > e^{-√(rL)} tends to
zero.  The premises are those of `diff_prob`: (3.15) in measure, (3.16) for I, roots symmetric under conjugation, and M/(rL) → ν
in probability. -/
theorem exc_prob {R : ℕ} (hR : 1 ≤ R) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | Real.exp (-√((e.r * L : ℕ) : ℝ)) <
      devP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
        ((row α R).u + (row α R).v) (wP α R p)} ∂P L) atTop (𝓝 0) := by
  refine XiP.mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
  refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
  have h2 := exc_vol (N := fun k => ((e.r * φ k : ℕ) : ℝ))
    (e := fun k => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) hL (fun k => Edge.edgeP e (π*α) (φ k))
    (fun j h1 => XiP.gap_ae P hL b z hI hI0 hId e r hr hν h315 h1 le_top) (h7.mono fun p hp => hp.toPtF)
    (fun k => Qplane_per (r (φ k) (ω k))) (fun k l => XiP.h_meas e _ _ l) (fun k => XiP.Qplane_meas _) hR hK hKs
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

end Prob

#print axioms avg_zero
#print axioms limsup_count
#print axioms exc_vol
#print axioms ED_count
#print axioms exc_prob

end XXZ.AnnalsGibbs.TBA.Ang
end

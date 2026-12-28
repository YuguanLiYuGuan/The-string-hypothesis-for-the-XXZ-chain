import AFOSixArcs
import AnnalsGibbs.ClaudeTBATruncM

/-! Uniformity in x and in the vertical displacement, then passage to
the almost-everywhere estimates of Trunc.common_plane_prob. We need
continuity only for the differences, including at irrational zero field. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Original.AF
open Lim Seg Plane Ang Ang.Tie Har Trunc
open Axis (Cyl VC mC)
variable {α : ℝ} {Λ : ℕ∞}

open Metric
variable {μ : Measure Cyl} [IsFiniteMeasure μ]
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ}
  {x₁ x₂ : ℝ} {q : ℂ × ℕ × ℕ}

def gap (α : ℝ) (μ : Measure Cyl) (q : ℂ × ℕ × ℕ) (k : ℕ) (w : ℂ) : ℝ :=
  min (edgePlane (π*α) (VC μ) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
      (edgePlane (π*α) (VC μ) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
    edgePlane (π*α) (VC μ) (w + q.1).re ((w + q.1).im + 2*k*(π*α))

/-- Measurability for the Fubini step, as in Trunc.margin_uniform. -/
theorem meas_edges {V : Circ → ℝ → ℝ} (hV : Measurable fun a : Circ × ℝ => V a.1 a.2) (t : ℝ) (q : ℂ × ℕ × ℕ) :
    ∀ s : ℝ, Measurable fun w : ℂ => edgePlane t V (w + q.1).re ((w + q.1).im + s) := by
  have m0 : ∀ s : ℝ, Measurable fun w : ℂ => edgePlane t V (w + q.1).re ((w + q.1).im + s) := fun s => by
    unfold edgePlane
    have m1 : ∀ u : ℝ, Measurable fun w : ℂ => V (((w + q.1).im + s + u : ℝ) : Circ) (w + q.1).re := fun u =>
      hV.comp ((coe_circ_cont.comp (by fun_prop : Continuous fun w : ℂ => (w + q.1).im + s + u)).measurable.prodMk
        (by fun_prop : Continuous fun w : ℂ => (w + q.1).re).measurable)
    have m2 : Measurable fun w : ℂ => Real.log ‖Complex.sinh ((((w + q.1).re : ℂ) + ((w + q.1).im + s : ℝ) * Complex.I) / 2)‖ :=
      Real.measurable_log.comp (by fun_prop : Continuous fun w : ℂ =>
        ‖Complex.sinh ((((w + q.1).re : ℂ) + ((w + q.1).im + s : ℝ) * Complex.I) / 2)‖).measurable
    have m3 := m1 (-t)
    simp only [← sub_eq_add_neg] at m3
    exact (m2.sub m3).sub (m1 t)
  exact m0

theorem gap_meas (k : ℕ) : Measurable (gap α μ q k) := by
  let t := π * α
  have m0 := meas_edges (V := VC μ) (VC_meas μ) t q
  exact ((m0 (2*q.2.1*t)).min (m0 (2*q.2.2*t))).sub (m0 (2*k*t))

/-- First compare one edge to both ends. On every horizontal line
the common additive function in DV cancels from the difference. -/
theorem one_gap (hD : ∀ n, DV α μ (U n) G n D) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hq : StrictOnArc U D q) {k : ℕ} (hk : q.2.1 < k) (hk' : k < q.2.2) :
    ∃ ε > 0, ∀ᵐ w : ℂ, w ∈ Rect x₁ x₂ 0 ε → ε ≤ gap α μ q k w := by
  classical
  obtain ⟨hr,p,hi,n,hp,hn,h⟩ := hq
  obtain ⟨δ,hδ,-,hK⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  let K := Icc (x₁ - δ) (x₂ + δ)
  have hc : ∀ x ∈ K, ∀ i ≤ n, ContinuousAt (fun a : ℝ × ℝ => D a.1 i a.2) (p,x) :=
    fun x hX i hI => (hD n).cont _ hp _ hI x ((hD n).good _ _ (good_of_ne (hK hX) _)) (good_of_ne (hK hX) _)
  let f : ℝ × ℝ → ℝ := fun a => min (D a.1 q.2.1 a.2) (D a.1 q.2.2 a.2) - D a.1 k a.2
  obtain ⟨ε,hε,hf⟩ := unif (g := f) (p := p) (K := K) isCompact_Icc
    (fun x hX => ((hc x hX _ (by omega)).min (hc x hX _ hn)).sub (hc x hX _ (by omega)))
    (fun x hX => sub_pos.mpr (h x (hK hX) k hk hk'))
  obtain ⟨η,hη,hp'⟩ := Metric.mem_nhds_iff.mp ((hD n).op.mem_nhds hp)
  let m := min δ (min ε η)
  have hm : 0 < m := lt_min hδ (lt_min hε hη)
  have key : ∀ y : ℝ, |y| < m → p+y/π ∈ U n ∧ |y/π| ≤ ε := by
    intro y hy
    have h1 : |y/π| < min ε η := by
      rw [abs_div, abs_of_pos Real.pi_pos]
      exact (div_le_self (abs_nonneg y) (by linarith [Real.pi_gt_three])).trans_lt (hy.trans_le (min_le_right _ _))
    exact ⟨hp' (by rw [mem_ball,Real.dist_eq,add_sub_cancel_left]; exact (lt_min_iff.mp h1).2), (lt_min_iff.mp h1).1.le⟩
  refine ⟨m,hm,ae_plane (Rect_open _ _ _ _).measurableSet (gap_meas k)
    (G' := fun w => if |w.im| < m then f (p+w.im/π,w.re) else gap α μ q k w) ?_ ?_⟩
  · intro w hw
    have hy : |w.im| < m := by simpa using hw.2
    have hK' : w.re ∈ K := by
      have hd : m ≤ δ := min_le_left _ _
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    rw [ite_eq_left hy]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (hf _ hK' _ (key _ hy).2))
  intro y
  by_cases hy : |y| < m
  · obtain ⟨c,he⟩ := (hD n).ae _ (key _ hy).1
    filter_upwards [he q.2.1 (by omega), he q.2.2 hn, he k (by omega)] with x h1 h2 h3
    have e : ∀ i : ℕ, edgePlane (π*α) (VC μ) x (y + q.1.im + 2*i*(π*α)) =
        LP α μ (π * (p + y/π + 2*i*α)) x := by
      intro i
      change edgePl α (VC μ) _ x = _
      rw [edgePl_LP,hi]
      congr 1; field_simp; ring
    simp only [gap, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, hr, ite_eq_left hy,
      f, h1,h2,h3,e]
    rw [min_sub_sub_right, sub_sub_sub_cancel_right]
  · exact ae_of_all _ fun x => by simp [hy]

theorem finite_gap (hD : ∀ n, DV α μ (U n) G n D) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    {B : Finset (ℂ × ℕ × ℕ)} (hB : ∀ q ∈ B, StrictOnArc U D q) :
    ∃ ε > 0, (∀ q ∈ B, ∀ w ∈ Rect x₁ x₂ 0 ε, (w + q.1).re ≠ 0) ∧
      ∀ q ∈ B, ∀ k, q.2.1 < k → k < q.2.2 → ∀ᵐ w : ℂ, w ∈ Rect x₁ x₂ 0 ε → ε ≤ gap α μ q k w := by
  classical
  let P := fun (q : ℂ × ℕ × ℕ) (k : ℕ) (ε : ℝ) =>
    ∀ᵐ w : ℂ, w ∈ Rect x₁ x₂ 0 ε → ε ≤ gap α μ q k w
  have anti : ∀ q k ε ε', ε' ≤ ε → P q k ε → P q k ε' :=
    fun q k _ _ h h' => h'.mono fun _ h1 hw => h.trans (h1 (Rect_mono h hw))
  obtain ⟨ε, hε, he⟩ := fin_unif B (P := fun q ε => ∀ k ∈ Finset.Ioo q.2.1 q.2.2, P q k ε)
    (fun q _ _ h h' k hk => anti q k _ _ h (h' k hk)) fun q hq =>
      fin_unif _ (P := P q) (anti q) fun k hk => one_gap hD h12 hx (hB q hq) (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2
  obtain ⟨δ,hδ,hδε,hK⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx hε
  refine ⟨δ,hδ,fun q hq w hw => ?_, fun q hq k h1 h2 => anti q k _ _ hδε.le (he q hq k (Finset.mem_Ioo.mpr ⟨h1,h2⟩))⟩
  rw [Complex.add_re, (hB q hq).1, add_zero]
  exact hK (Ioo_subset_Icc_self hw.1)

#print axioms meas_edges
#print axioms AF.gap_meas
#print axioms AF.one_gap
#print axioms AF.finite_gap
end XXZ.AnnalsGibbs.TBA.Original.AF

import AnnalsGibbs.ClaudeTBATruncK
import AnnalsGibbs.ClaudeTBATruncL
import AnnalsGibbs.ClaudeTBAGapC16
import AnnalsGibbs.ClaudeTBAGapC17

/-!
The common contours and the premises of Lemma B.1 near a compact real interval, from the estimates of Section 3.2
(13b_precision.tex:60-87, 205-250, 259-278 and 312-350; appendices/fus_roots.tex:22-42), Δ ≥ 1.

In `count_isotropic_prob` and `count_easyAxis_prob` the bound O(L) for the number of the zeros of 1 + Ψ_U and (6.2) are
hypotheses.  Here they follow from the bounds Re p_U' ≥ c₁ > 0, |p_U'| ≤ C of `Har.phase_isotropic_of_est` and
`Har.phase_easyAxis_of_est`.  For every compact interval [x₁,x₂] without excluded points and every N there is a closed rectangle K
about it on which the common contours of all rows j ≤ N have the required properties.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw
open Har (dph PsiO EdgeReg ZeroFree arcsO Rect Rect_open Rect_mono PhaseBd c₀_good)
open Inv (HolExt CRect CRect_compact mem_CRect Rect_sub SecEst UnitTwist)

/-! ### Rectangles and phases -/

theorem CRect_sub {x₁ x₂ s τ τ' : ℝ} (h : τ < τ') : CRect x₁ x₂ s τ ⊆ Rect x₁ x₂ s τ' := fun w hw => by
  obtain ⟨h1, h2⟩ := mem_CRect hw
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2.trans_lt h⟩

theorem mem_CRect₀ {x₁ x₂ τ : ℝ} {w : ℂ} (hw : w ∈ CRect x₁ x₂ 0 τ) : w.re ∈ Icc (x₁ - τ) (x₂ + τ) ∧ |w.im| ≤ τ := by
  have h := mem_CRect hw
  rwa [add_zero] at h

theorem dph_shift (σ N : ℝ) (Ψ : ℂ → ℂ) (a w : ℂ) : dph σ N (fun w => Ψ (w + a)) w = dph σ N Ψ (w + a) := by
  unfold dph
  rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]

theorem PhaseOn.congr {U : Set ℂ} {σ N b₀ M : ℝ} {Ψ Ψ' : ℂ → ℂ} (h : PhaseOn U σ N b₀ M Ψ) (hU : IsOpen U)
    (he : ∀ w ∈ U, Ψ' w = Ψ w) : PhaseOn U σ N b₀ M Ψ' := by
  have h1 : ∀ w ∈ U, dph σ N Ψ' w = dph σ N Ψ w := fun w hw => by
    have h2 : Ψ' =ᶠ[𝓝 w] Ψ := by filter_upwards [hU.mem_nhds hw] with v hv using he v hv
    unfold dph
    rw [logDeriv_apply, logDeriv_apply, h2.deriv_eq, he w hw]
  exact ⟨h.hol.congr he, fun w hw => by rw [he w hw]; exact h.ne w hw, fun w hw => by rw [h1 w hw]; exact h.low w hw,
    fun w hw => by rw [h1 w hw]; exact h.up w hw⟩

/-- Under `ZeroFree` the function Ψ_U of an ordinary row is holomorphic without zeros. -/
theorem psiO_good (e : Ends) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    {U : Set ℂ} (hreg : ∀ w ∈ U, EdgeReg s c η w) {t : ℝ} {L : ℕ} {Q : ℂ → ℂ} {u v : ℕ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree (e.h s c η L) Q t (arcsO u v) U F) :
    DifferentiableOn ℂ (PsiO (e.h s c η L) F u v) U ∧ ∀ w ∈ U, PsiO (e.h s c η L) F u v w ≠ 0 := by
  have hh : ∀ l, DifferentiableOn ℂ (e.h s c η L l) U ∧ ∀ w ∈ U, e.h s c η L l w ≠ 0 := fun l => by
    obtain ⟨g1, g2⟩ := c₀_good e hs hc hη hreg l
    have h2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*η) := hs.comp (by fun_prop)
    refine ⟨(g2.fun_mul (h2.differentiableOn.fun_pow (e.r * L))).congr fun w _ => e.h_eq s c η L l w, fun w hw => ?_⟩
    rw [e.h_eq]
    exact mul_ne_zero (g1 w hw) (pow_ne_zero _ ((hreg w hw).s_ne l))
  have hF : ∀ i j, (i,j) ∈ arcsO u v → DifferentiableOn ℂ (F i j) U ∧ ∀ w ∈ U, F i j w ≠ 0 :=
    fun i j h => ⟨(hZ _ h).1, fun w hw => ((hZ _ h).2 w hw).1⟩
  obtain ⟨a1, b1⟩ := hF v (u+v) (by simp [arcsO])
  obtain ⟨a2, b2⟩ := hF 0 (u+2*v) (by simp [arcsO])
  obtain ⟨a3, b3⟩ := hF (u+v+1) (u+2*v+1) (by simp [arcsO])
  obtain ⟨a4, b4⟩ := hF 0 v (by simp [arcsO])
  obtain ⟨a5, b5⟩ := hh (u+v)
  obtain ⟨a6, b6⟩ := hh (u+2*v)
  have h0 : ∀ w ∈ U, e.h s c η L (u+v) w * e.h s c η L (u+2*v) w * F 0 v w ≠ 0 := fun w hw =>
    mul_ne_zero (mul_ne_zero (b5 w hw) (b6 w hw)) (b4 w hw)
  exact ⟨((a1.fun_mul a2).fun_mul a3).fun_div ((a5.fun_mul a6).fun_mul a4) h0, fun w hw =>
    div_ne_zero (mul_ne_zero (mul_ne_zero (b1 w hw) (b2 w hw)) (b3 w hw)) (h0 w hw)⟩

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {x₁ x₂ : ℝ} {q : ℕ}

/-- The bounds `Har.PhaseBd` for a function Ψ without zeros on a rectangle about the interval [x₁,x₂] at the height -s, written in
the coordinate of the real interval. -/
theorem phaseOn_of {σ : ℝ} {Ψ : ∀ L, Ω L → ℂ → ℂ} {s τ : ℝ} (hτ : 0 < τ)
    (hZ : ∀ᶠ a : Σ L, Ω L in likely ℙ, DifferentiableOn ℂ (Ψ a.1 a.2) (Rect x₁ x₂ s τ) ∧
      ∀ w ∈ Rect x₁ x₂ s τ, Ψ a.1 a.2 w ≠ 0)
    (h : PhaseBd ℙ σ (fun L => ((q * L : ℕ) : ℝ)) Ψ x₁ x₂ s) {a₀ : ℂ} (h1 : a₀.re = 0) (h2 : a₀.im = -s) :
    ∃ τ' b₀ M : ℝ, 0 < τ' ∧ 0 < b₀ ∧ ∀ᶠ a : Σ L, Ω L in likely ℙ,
      PhaseOn (Rect x₁ x₂ 0 τ') σ ((q * a.1 : ℕ) : ℝ) b₀ M fun w => Ψ a.1 a.2 (w + a₀) := by
  obtain ⟨τ₁, b₀, M, t1, b1, H⟩ := h
  have H' : ∀ᶠ a : Σ L, Ω L in likely ℙ, ∀ w ∈ CRect x₁ x₂ s τ₁, b₀ ≤ (dph σ ((q * a.1 : ℕ) : ℝ) (Ψ a.1 a.2) w).re ∧
    ‖dph σ ((q * a.1 : ℕ) : ℝ) (Ψ a.1 a.2) w‖ ≤ M := H
  have hm : ∀ w ∈ Rect x₁ x₂ 0 (min τ τ₁), w + a₀ ∈ Rect x₁ x₂ s (min τ τ₁) := fun w hw => by
    refine ⟨by rw [Complex.add_re, h1, add_zero]; exact hw.1, ?_⟩
    have h3 := hw.2
    rw [add_zero] at h3
    rwa [Complex.add_im, h2, neg_add_cancel_right]
  refine ⟨min τ τ₁, b₀, M, lt_min hτ t1, b1, ?_⟩
  filter_upwards [hZ, H'] with a g1 g2
  have m1 : ∀ w ∈ Rect x₁ x₂ 0 (min τ τ₁), w + a₀ ∈ Rect x₁ x₂ s τ := fun w hw => Rect_mono (min_le_left _ _) (hm w hw)
  have m2 : ∀ w ∈ Rect x₁ x₂ 0 (min τ τ₁), w + a₀ ∈ CRect x₁ x₂ s τ₁ := fun w hw =>
    Rect_sub _ _ _ _ (Rect_mono (min_le_right _ _) (hm w hw))
  exact ⟨g1.1.comp (by fun_prop) m1, fun w hw => g1.2 _ (m1 w hw), fun w hw => by rw [dph_shift]; exact (g2 _ (m2 w hw)).1,
    fun w hw => by rw [dph_shift]; exact (g2 _ (m2 w hw)).2⟩

/-- One rectangle and one pair of bounds for finitely many types. -/
theorem phaseOn_unif {κ : Type*} (T : Finset κ) {Ψ : κ → (Σ L, Ω L) → ℂ → ℂ} {σ : κ → ℝ} (h : ∀ j ∈ T, ∃ τ b₀ M : ℝ, 0 < τ ∧
      0 < b₀ ∧ ∀ᶠ a in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) (σ j) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ τ b₀ M : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧ 0 < b₀ ∧
      ∀ᶠ a in likely ℙ, ∀ j ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ j) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨τ₀, 1, 1, hτ₀, le_rfl, one_pos, .of_forall fun a j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert i T hi ih =>
    obtain ⟨τ₁, b₁, M₁, h1, h2, h3, h4⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨τ₂, b₂, M₂, g1, g3, g4⟩ := h i (Finset.mem_insert_self i T)
    refine ⟨min τ₁ τ₂, min b₁ b₂, max M₁ M₂, lt_min h1 g1, (min_le_left _ _).trans h2, lt_min h3 g3, ?_⟩
    filter_upwards [h4, g4] with a k1 k2 j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact k2.mono (Rect_mono (min_le_right _ _)) (min_le_right _ _) (le_max_right _ _)
    · exact (k1 j hj).mono (Rect_mono (min_le_left _ _)) (min_le_left _ _) (le_max_left _ _)

/-- With probability tending to one the functions Ψ_j, j ∈ T, are holomorphic without zeros on U.  The points p are zeros of the
functions 1 + Ψ_j, and with probability tending to one they are all the zeros in U with their multiplicities. -/
def ZeroList {κ : Type*} (T : Finset κ) (Ψ : κ → (Σ L, Ω L) → ℂ → ℂ) (U : Set ℂ) {k : (Σ L, Ω L) → ℕ} (p : ∀ a, Fin (k a) → ℂ) :
    Prop :=
  (∀ᶠ a in likely ℙ, ∀ j ∈ T, DifferentiableOn ℂ (Ψ j a) U ∧ ∀ w ∈ U, Ψ j a w ≠ 0) ∧
  (∀ a i, ∃ j ∈ T, 1 + Ψ j a (p a i) = 0) ∧
    ∀ᶠ a in likely ℙ, ∀ u ∈ U, (mul (p a) u : ℕ∞) = ∑ j ∈ T, analyticOrderAt (fun z => 1 + Ψ j a z) u

/-- **The premises on the zeros of 1 + Ψ_j near [x₁,x₂]** (13b_precision.tex:76-85, 208-210): if every Ψ_j, j ∈ T, is holomorphic
without zeros and has the bounds Re p_j' ≥ b₀ > 0, |p_j'| ≤ M on some rectangle about [x₁,x₂], with probability tending to one,
then with probability tending to one the zeros of the functions 1 + Ψ_j in some rectangle of half-width 2τ about [x₁,x₂] are at
most C₂L points, and (6.2) holds on the closed rectangle of half-width τ. -/
theorem rect_zeros {κ : Type*} (T : Finset κ) {Ψ : κ → (Σ L, Ω L) → ℂ → ℂ} {σ : κ → ℝ} (hσ : ∀ i, σ i * σ i = 1) (hq : 0 < q)
    (h : ∀ j ∈ T, ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧
      ∀ᶠ a in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) (σ j) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (τ : ℝ) (k : (Σ L, Ω L) → ℕ) (p : ∀ a, Fin (k a) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ τ < τ₀ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩)) : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      ZeroList ℙ T Ψ (Rect x₁ x₂ 0 (2*τ)) p ∧ ZerosIn ℙ (T : Set κ) Ψ (Rect x₁ x₂ 0 (2*τ)) p ∧
      Separate ℙ (T : Set κ) Ψ (Rect x₁ x₂ 0 (2*τ)) (CRect x₁ x₂ 0 τ) c₃ := by
  obtain ⟨τ₁, b₀, M, h1, h2, h3, h4⟩ := phaseOn_unif ℙ T h hτ₀
  have s1 : CRect x₁ x₂ 0 (2*(τ₁/3)) ⊆ Rect x₁ x₂ 0 τ₁ := CRect_sub (by linarith)
  have s2 : Rect x₁ x₂ 0 (2*(τ₁/3)) ⊆ CRect x₁ x₂ 0 (2*(τ₁/3)) := Rect_sub _ _ _ _
  obtain ⟨k, p, C₂, g1, g2, g3, g4⟩ := exists_zeros ℙ T hσ hq (Rect_open _ _ _ _) (CRect_compact _ _ _ _) s1 h3 h4
  refine ⟨τ₁/3, k, p, C₂, min 1 b₀ / 3, by linarith, by linarith, div_pos (lt_min one_pos h3) (by norm_num), g2,
    ⟨h4.mono fun a h5 j hj => ⟨(h5 j hj).hol.mono (s2.trans s1), fun w hw => (h5 j hj).ne w (s2.trans s1 hw)⟩,
      fun a i => (g1 a i).2, g3.mono fun a h5 u hu => h5 u (s2 hu)⟩, g4.mono fun a h5 j hj z hz => h5 j hj z (s2 hz),
    separate_of ℙ hσ hq (Rect_open _ _ _ _) (CRect_compact _ _ _ _) (CRect_sub (by linarith)) h3 (h4.mono fun a h5 j hj =>
      (h5 j hj).mono (s2.trans s1) le_rfl le_rfl)⟩

/-! ### Δ = 1 -/

section Rows
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ}

/-- The bounds of p_j' for a row j ≥ 1 at Δ = 1, in the coordinate w of the line of the string centres. -/
theorem phaseOn_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a : Σ L, Ω L in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) 1 ((e.r * a.1 : ℕ) : ℝ) b₀ M
      (psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨τ, h0, h1, h2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  have hZ := Inv.zeroFree_axis (P := ℙ) (F := F) (Q := fun L ω => Qline (r L ω)) differentiable_id (differentiable_const (1:ℂ)) e
    (fun L ω => Inv.geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
    (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h32 D hD).p1) i h1 h2
  simp only [Complex.ofReal_one, one_mul] at hZ
  have hZ' : ∀ᶠ a : Σ L, Ω L in likely ℙ, ZeroFree (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) 1 (arcsO (i+1) 1)
    (Rect x₁ x₂ ((i+3:ℕ)*1) τ) (F a.1 a.2) := hZ
  exact phaseOn_of ℙ h0 (hZ'.mono fun a h3 => psiO_good (U := Rect x₁ x₂ ((i+3:ℕ)*1) τ) e differentiable_id
    (differentiable_const _) (by simp) (fun w hw => Har.reg_line (h2 (Ioo_subset_Icc_self hw.1))) h3)
    (Har.phase_isotropic_of_est ℙ hl hT e he r hr hν hF h32 i h12 hx).2 (by simp [rowSh]) (by simp [rowSh]; ring)

/-- **The common contours near a compact interval at Δ = 1, from the estimates of Section 3.2** (13b_precision.tex:60-87, 205-250,
259-278, 312-350).  Let the hypotheses of `Inv.thmA_isotropic_of_est` hold, let h_L → ∞, h_L = o(L), and let [x₁,x₂] be a compact
interval without the point 0.  Then there is a τ > 0 such that for K = {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ} the conclusions of
`count_isotropic_prob` hold for all rows j ≤ N, where p' is the list of the zeros of the functions 1 + Ψ_j, j ≤ N, in the
rectangle of half-width 2τ. -/
theorem local_isotropic_of_est {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts 1 N, Qline (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a u, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun z => Qline (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
        ∀ j ∈ Icc 1 N,
          LocalO (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) (F a.1 a.2) 1 j 1 ε η (w + rowSh 1 j) := by
  obtain ⟨τ₀, h0, h1, h2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (fun _ => one_mul 1) e.r_pos
    (fun j hj => phaseOn_isotropic ℙ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) h0
  rw [Finset.coe_Icc] at g6 g7
  have hM := lineHeights.IM_momentum fun n => (line_holes (hl z b) (hT z b) n).2
  obtain ⟨k, p₀, γ, k1, k2, k3, k4⟩ := count_isotropic_prob ℙ hh hh' (K := CRect x₁ x₂ 0 τ) hl hT hz hd hM e r hr hν
    (Inv.limitAB_isotropic ℙ e he r hr hF h32 ((dataLine_iff fun n => (line_holes (hl z b) (hT z b) n).2).2 hM)) hF
    (CRect_compact _ _ _ _) (fun w hw => by
      obtain ⟨m1, m2⟩ := mem_CRect₀ hw
      exact ⟨h2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩) N p' g4 g6 g3 g7
  exact ⟨τ, k, k', p₀, p', γ, g1, k1, k2, k3, g5, k4⟩

/-! ### Δ > 1 -/

/-- The bounds of p_j' for a row j ≥ 1, Δ > 1, in the coordinate w of the line of the string centres. -/
theorem phaseOn_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D)) (h12 : x₁ ≤ x₂)
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) {j : ℕ} (hj : 1 ≤ j) :
    ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a : Σ L, Ω L in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) 1 ((e.r * a.1 : ℕ) : ℝ) b₀ M
      (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (F a.1 a.2) (Real.arcosh Δ) j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ, h0, h1, h2⟩ := Inv.exists_margin hU h12 hx (Real.arcosh_pos hΔ)
  have h3 : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), Real.sin x ≠ 0 := fun x hx' => by
    obtain ⟨a1, a2, a3⟩ := h2 hx'
    exact Har.sin_ne a1 a2 a3
  have hZ : ∀ᶠ a : Σ L, Ω L in likely ℙ, ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1)
      (Qcirc (r a.1 a.2)) (Real.arcosh Δ) (arcsO (i+1) 1) (Rect x₁ x₂ ((i+3:ℕ)*Real.arcosh Δ) τ) (F a.1 a.2) :=
    Inv.zeroFree_axis (P := ℙ) (F := F) (Q := fun L ω => Qcirc (r L ω)) Complex.differentiable_sin Complex.differentiable_cos e
      (fun L ω => Inv.geo_circ _ (hr L ω)) hF (fun D hD => (h32 D hD).p1) i h1 h3
  exact phaseOn_of ℙ h0 (hZ.mono fun a h4 => psiO_good (U := Rect x₁ x₂ ((i+3:ℕ)*Real.arcosh Δ) τ) e Complex.differentiable_sin
    Complex.differentiable_cos (Har.sin_eta _) (fun w hw => Har.reg_circ (h3 _ (Ioo_subset_Icc_self hw.1))) h4)
    (Har.phase_easyAxis_of_est ℙ hΔ hl hT e he r hr hν hF h32 i h12 hx).2 (by simp [rowSh]) (by
      simp only [rowSh, Complex.im_ofReal_mul, Complex.I_im, mul_one]; push_cast; ring)

/-- **The common contours near a compact interval for Δ > 1, from the estimates of Section 3.2**, t = arcosh Δ: the statement of
`local_isotropic_of_est` under the hypotheses of `Inv.thmA_easyAxis_of_est`, for a compact interval [x₁,x₂] in (0,2π) without the
point π. -/
theorem local_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts (Real.arcosh Δ) N, Qcirc (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.re ∈ Ico 0 (0 + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts (Real.arcosh Δ) N, analyticOrderAt (fun z => Qcirc (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (F a.1 a.2)
        (Real.arcosh Δ) j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
        ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (Qcirc (r a.1 a.2)) (F a.1 a.2)
          (Real.arcosh Δ) j 1 ε η (w + rowSh (Real.arcosh Δ) j) := by
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ₀, h0, h1, h2⟩ := Inv.exists_margin hU h12 hx (Real.arcosh_pos hΔ)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (fun _ => one_mul 1) e.r_pos
    (fun j hj => phaseOn_easyAxis ℙ hΔ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) h0
  rw [Finset.coe_Icc] at g6 g7
  have hH := circ_holes hΔ (hl z b) (hT z b)
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  have hK : ∀ w ∈ CRect x₁ x₂ 0 τ, (0 < w.re ∧ w.re < 2*π ∧ w.re ≠ π) ∧ |w.im| < Real.arcosh Δ := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨h2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩
  obtain ⟨k, p₀, γ, k1, k2, k3, k4⟩ := count_easyAxis_prob ℙ hh hh' (K := CRect x₁ x₂ 0 τ) hΔ hl hT hz hd hM e r hr hν
    (Inv.limitAB_easyAxis ℙ hΔ e he r hr hF h32 ((dataCirc_iff hΔ hH).2 hM)) hF (CRect_compact _ _ _ _)
    (fun w hw => ⟨Har.sin_ne (hK w hw).1.1 (hK w hw).1.2.1 (hK w hw).1.2.2, (hK w hw).2⟩) (a₀ := 0)
    (fun w hw => ⟨(hK w hw).1.1, by linarith [(hK w hw).1.2.1]⟩) N p' g4 g6 g3 g7
  exact ⟨τ, k, k', p₀, p', γ, g1, k1, k2, k3, g5, k4⟩

end Rows

#print axioms psiO_good
#print axioms rect_zeros
#print axioms local_isotropic_of_est
#print axioms local_easyAxis_of_est

end XXZ.AnnalsGibbs.TBA.Trunc
end

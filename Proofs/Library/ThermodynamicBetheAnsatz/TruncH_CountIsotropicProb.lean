import AnnalsGibbs.ClaudeTBATruncP
import AnnalsGibbs.ClaudeTBATruncG
import AnnalsGibbs.ClaudeTBASplitC

/-!
The premises of Lemma B.1 for all rows on the common contours with probability tending to one, Δ ≥ 1
(13b_precision.tex:205-250, 259-263, 268-278 and 312-350; appendices/fus_roots.tex:22-42).

The hypotheses are those of Theorem A(i) in the form `Lim.thmA_isotropic`, `Lim.thmA_easyAxis`, the bound CL for the number of
the zeros of 1 + Ψ_U, and the lower bound (6.2) for |1 + Ψ_U|.  The functions Ψ_U are formed with the fused eigenvalues
F_ij as holomorphic functions, `Inv.HolExt`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw
open Har (PsiO PsiT EdgeReg c₀_good)
open Inv (HolExt open_off eq_off_countable countable_verts)

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {K U₀ : Set ℂ} {h : ℕ → ℝ} {γ t C₀ c₃ : ℝ}
  {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)] {n : ∀ L, Ω L → ℕ}

/-! ### The fused eigenvalues at the points of the contours -/

theorem h_cont (e : Ends) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    {U : Set ℂ} (hU : ∀ w ∈ U, EdgeReg s c η w) (L l : ℕ) : ContinuousOn (e.h s c η L l) U := by
  have h2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*η) ^ (e.r * L) :=
    (hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*η)).pow _
  exact (((c₀_good e hs hc hη hU l).2.mul h2.differentiableOn).congr fun w _ => e.h_eq s c _ L l w).continuousOn

/-- A fused eigenvalue F_ij is equal to the sum (2.8) at every point where the Baxter polynomial does not vanish at the
vertices i, …, j. -/
theorem hol_eq {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {E : Set ℝ} {F : ℕ → ℕ → ℂ → ℂ} (hE : IsClosed E) (hF : HolExt h Q t E F)
    (hQ : Continuous Q) (hQ0 : {v | Q v = 0}.Countable) (hh : ∀ l, ContinuousOn (h l) {w | w.re ∉ E}) {i j : ℕ} (hij : i < j)
    {w : ℂ} (hw : w.re ∉ E) (hQw : ∀ l, i ≤ l → l ≤ j → Q (w + sh t l) ≠ 0) : F i j w = fused h Q t i j w := by
  have hQl : ∀ l, Continuous fun w : ℂ => Q (w + sh t l) := fun l => hQ.comp (continuous_id.add continuous_const)
  have hV : IsOpen ({w : ℂ | w.re ∉ E} ∩ ⋂ l ∈ Finset.Icc i j, {w : ℂ | Q (w + sh t l) ≠ 0}) :=
    (open_off hE).inter (isOpen_biInter_finset fun l _ => isOpen_ne.preimage (hQl l))
  have hne : ∀ w ∈ {w : ℂ | w.re ∉ E} ∩ ⋂ l ∈ Finset.Icc i j, {w : ℂ | Q (w + sh t l) ≠ 0}, ∀ l, i ≤ l → l ≤ j →
      Q (w + sh t l) ≠ 0 := fun w hw l h1 h2 => mem_iInter₂.1 hw.2 l (Finset.mem_Icc.2 ⟨h1, h2⟩)
  refine eq_off_countable hV ((hF.hol i j hij).continuousOn.mono inter_subset_left) ?_ (countable_verts hQ0 t)
    (fun w hw hZ => hF.eq i j hij w hw.1 (not_not.1 hZ)) ⟨hw, mem_iInter₂.2 fun l hl => ?_⟩
  · refine ((hQl i).mul (hQl j)).continuousOn.mul (continuousOn_finsetSum _ fun l hl => ?_)
    rw [Finset.mem_Ico] at hl
    exact ((hh l).mono inter_subset_left).div ((hQl l).mul (hQl (l+1))).continuousOn fun w hw =>
      mul_ne_zero (hne w hw l hl.1 hl.2.le) (hne w hw (l+1) (by omega) hl.2)
  · rw [Finset.mem_Icc] at hl; exact hQw l hl.1 hl.2

/-- Ψ_j for the rows j ≥ 1, Δ ≥ 1: u = j, v = 1, at the point w of the line of the string centres. -/
def psiRow (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t : ℝ) (j : ℕ) (w : ℂ) : ℂ := PsiO h F j 1 (w + rowSh t j)

/-- The points p contain the zeros of 1 + Ψ_i in U₀ for all types i of T, with probability tending to one. -/
def ZerosIn {κ : Type*} (T : Set κ) (Ψ : κ → (Σ L, Ω L) → ℂ → ℂ) (U₀ : Set ℂ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) : Prop :=
  ∀ᶠ a in likely ℙ, ∀ j ∈ T, ∀ z ∈ U₀, 1 + Ψ j a z = 0 → ∃ i, p' a i = z

/-- **(6.2)** for the types i of T, with probability tending to one: |1+Ψ_i(w)| ≥ c₃ δ max(1,|Ψ_i(w)|) for 0 < δ < L^{-2}
at every w in K at distance at least δ from the zeros of 1 + Ψ_i in U₀. -/
def Separate {κ : Type*} (T : Set κ) (Ψ : κ → (Σ L, Ω L) → ℂ → ℂ) (U₀ K : Set ℂ) (c₃ : ℝ) : Prop :=
  ∀ᶠ a in likely ℙ, ∀ j ∈ T, ∀ δ, 0 < δ → δ < ((a.1 : ℝ) ^ 2)⁻¹ → ∀ w ∈ K, (∀ z ∈ U₀, 1 + Ψ j a z = 0 → δ ≤ dist w z) →
    c₃ * δ * max 1 ‖Ψ j a w‖ ≤ ‖1 + Ψ j a w‖

variable (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
include hh hh'

/-- The step from the sums over the arcs to the premises of Lemma B.1 for the rows j ≤ N, Δ ≥ 1. -/
theorem local_rows {s c : ℂ → ℂ} {η₀ : ℂ} (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η₀).re = 0)
    {Q : (Σ L, Ω L) → ℂ → ℂ} (hQ : ∀ a, Differentiable ℂ (Q a)) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {N : ℕ}
    (hF : ∀ a : Σ L, Ω L, ∀ j, ∀ w ∈ K, ∀ i k, i < k → (∀ l, i ≤ l → l ≤ k → Q a (w + rowSh t j + sh t l) ≠ 0) →
      F a.1 a.2 i k (w + rowSh t j) = fused (e.h s c η₀ a.1) (Q a) t i k (w + rowSh t j))
    (hreg : ∀ j, ∀ w ∈ K, EdgeReg s c η₀ (w + rowSh t j))
    {k : (Σ L, Ω L) → ℕ} {p₀ : ∀ a, Fin (k a) → ℂ} {p' : ∀ a : Σ L, Ω L, ι' a → ℂ}
    (hm : ∀ a, ∀ w ∈ K, (mul (p₀ a) w : ℕ∞) = ∑ σ ∈ shifts t N, analyticOrderAt (fun z => Q a (z + σ)) w)
    (hN : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩) ⊕ ι' ⟨L, ω⟩) : ℝ) ≤ C₀ * L}) atTop (𝓝 0))
    (H : OffDiscs (likely ℙ) (fun a => a.1) (fun a => bL (h a.1) a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w =>
      ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
        ArcSums (e.h s c η₀ a.1) (Q a) t ε (w + rowSh t j) i k)
    (hz : ZerosIn ℙ (Icc 1 N) (fun j a => psiRow (e.h s c η₀ a.1) (F a.1 a.2) t j) U₀ p') (hc₃ : 0 < c₃)
    (hsep : Separate ℙ (Icc 1 N) (fun j a => psiRow (e.h s c η₀ a.1) (F a.1 a.2) t j) U₀ K c₃) :
    Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w =>
      ∀ j ∈ Icc 1 N, LocalO (e.h s c η₀ a.1) (Q a) (F a.1 a.2) t j 1 ε η (w + rowSh t j) :=
  H.count (likely_fst ℙ tendsto_id) (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh') (T := Icc 1 N)
    (D := fun j a ε w => Doms (e.h s c η₀ a.1) (Q a) t (fourArcs j 1) (j+2*1+1) ε (w + rowSh t j))
    (fun _ _ _ _ _ h1 => Doms.mono h1) (Ψ := fun j a => psiRow (e.h s c η₀ a.1) (F a.1 a.2) t j)
    (show (0:ℝ) < 8 * ((N + 2*1 + 1 : ℕ) : ℝ) by positivity) (.of_forall fun a ε h0 h1 w hw hp h2 j hj => by
      have h3 : ∀ l ≤ j + 2*1 + 1, Q a (w + rowSh t j + sh t l) ≠ 0 := fun l hl => by
        rw [add_assoc]
        exact ne_of_points (hQ a) (hm a w hw) (fun i => hp (Sum.inl i)) (mem_shifts hj.1 hj.2 hl)
      exact local_ordinary hj.1 le_rfl h0 (by have := hj.2; gcongr) h1 (h2 j hj.1 hj.2 1 (j+1) (Or.inl ⟨rfl, rfl⟩))
        (ArcSums.succ h0 0) (h2 j hj.1 hj.2 0 (j+2) (Or.inr ⟨rfl, rfl⟩)) (ArcSums.succ h0 (j+1)) h3
        (fun l _ => h_ne e hs hc hη (hreg j w hw) _ _)
        (fun i k hik hk => hF a j w hw i k hik fun l _ hl => h3 l (hl.trans hk)))
    (C₀ := C₀) hN (hz.mono fun a h1 j hj z hz hz0 => by
      obtain ⟨i, hi⟩ := h1 j hj z hz hz0
      exact ⟨Sum.inr i, hi⟩) hc₃ hsep

section Rows
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)]

/-- **The premises of Lemma B.1 at Δ = 1** for the rows j ≤ N on the common contours, with probability tending to one.
The hypotheses are those of `Lim.thmA_isotropic`; F_ij are the fused eigenvalues as holomorphic functions for Re w ≠ 0; K is
compact in Re w ≠ 0, |Im w| < 1; p' are further points, at most C₂L with probability tending to one, that contain the zeros of
1 + Ψ_j, j ≤ N, in a set U₀; and (6.2) holds on K. -/
theorem count_isotropic_prob {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights ℙ I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1)
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (N : ℕ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) {C₂ : ℝ}
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
    (hz' : ZerosIn ℙ (Icc 1 N) (fun j a => psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j) U₀ p')
    (hc₃ : 0 < c₃)
    (hsep : Separate ℙ (Icc 1 N) (fun j a => psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts 1 N, Qline (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a u, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun z => Qline (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w => ∀ j ∈ Icc 1 N,
        LocalO (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) (F a.1 a.2) 1 j 1 ε η (w + rowSh 1 j) := by
  obtain ⟨k, p₀, C₀, γ, h1, h2, h3, h4, h5⟩ := common_isotropic_prob ℙ hh hh' hl hT hz hd hI e r hr hν h315 hK hK0 N p' hp'
  exact ⟨k, p₀, γ, h1, h2, h3, local_rows ℙ hh hh' (K := K) (U₀ := U₀) e differentiable_id (differentiable_const _) (by simp)
    (fun a => Qline_diff _) (fun a j w hw i k hik hQ => hol_eq isClosed_singleton (hF a.1 a.2) (Qline_diff _).continuous
      (Inv.Qline_zeros _) (h_cont e differentiable_id (differentiable_const _) (by simp) (fun w hw => Har.reg_line hw) a.1) hik
      (by simpa [rowSh] using (hK0 w hw).1) hQ)
    (fun j w hw => Har.reg_line (by simpa [rowSh] using (hK0 w hw).1)) (fun a w _ => h3 a w) h4 h5 hz' hc₃ hsep⟩

/-- **The premises of Lemma B.1 for Δ > 1**, t = arcosh Δ, as `count_isotropic_prob`, with the hypotheses of
`Lim.thmA_easyAxis`, for a compact set K in Re w ∉ πℤ, |Im w| < t, that lies in one period a₀ < Re w < a₀ + 2π. -/
theorem count_easyAxis_prob {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) ℙ I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (Qcirc (r L ω)) (Real.arcosh Δ) {x | Real.sin x = 0} (F L ω))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < Real.arcosh Δ) {a₀ : ℝ}
    (hKa : ∀ w ∈ K, w.re ∈ Ioo a₀ (a₀ + 2*π)) (N : ℕ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) {C₂ : ℝ}
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
    (hz' : ZerosIn ℙ (Icc 1 N) (fun j a => psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1)
      (F a.1 a.2) (Real.arcosh Δ) j) U₀ p') (hc₃ : 0 < c₃)
    (hsep : Separate ℙ (Icc 1 N) (fun j a => psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1)
      (F a.1 a.2) (Real.arcosh Δ) j) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts (Real.arcosh Δ) N, Qcirc (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.re ∈ Ico a₀ (a₀ + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts (Real.arcosh Δ) N, analyticOrderAt (fun z => Qcirc (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w => ∀ j ∈ Icc 1 N,
        LocalO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (Qcirc (r a.1 a.2)) (F a.1 a.2) (Real.arcosh Δ) j 1
          ε η (w + rowSh (Real.arcosh Δ) j) := by
  obtain ⟨k, p₀, C₀, γ, h1, h2, h3, h4, h5⟩ :=
    common_easyAxis_prob ℙ hh hh' hΔ hl hT hz hd hI e r hr hν h315 hK hK0 hKa N p' hp'
  exact ⟨k, p₀, γ, h1, h2, h3, local_rows ℙ hh hh' (K := K) (U₀ := U₀) e Complex.differentiable_sin Complex.differentiable_cos
    (Har.sin_eta _) (fun a => Qcirc_diff _) (fun a j w hw i k hik hQ => hol_eq
      (isClosed_eq Real.continuous_sin continuous_const) (hF a.1 a.2) (Qcirc_diff _).continuous (Inv.Qcirc_zeros _)
      (h_cont e Complex.differentiable_sin Complex.differentiable_cos (Har.sin_eta _) (fun w hw => Har.reg_circ hw) a.1) hik
      (by simpa [rowSh] using (hK0 w hw).1) hQ) (fun j w hw => Har.reg_circ (by simpa [rowSh] using (hK0 w hw).1))
    (fun a w hw => h3 a w (Ioo_subset_Ico_self (hKa w hw))) h4 h5 hz' hc₃ hsep⟩

end Rows

#print axioms count_isotropic_prob
#print axioms count_easyAxis_prob
end XXZ.AnnalsGibbs.TBA.Trunc
end

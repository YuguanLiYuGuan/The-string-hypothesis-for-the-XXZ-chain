import AnnalsGibbs.ClaudeTBASplitC6
import Bridge.SixAxis

/-!
Strings over one interval of centres at Δ = 1, 13b_precision.tex:205-327.

The premises are those of `Inv.thmA_isotropic_of_est`, the inputs of Theorem A at Δ = 1; ρ_j = T_j - H_j are the equilibrium
densities.  Let h_L → ∞, h_L = o(L), and let [x₁,x₂] be a compact interval without the point 0.

* `roots_isotropic`: Theorem A(i) as a statement about the positions of the roots in ℝ × ℝ.
* `data_isotropic`: the data `DataA` near [x₁,x₂] for the rows j ≤ N.
* `piece_isotropic`: for every finite set of lengths and every δ > 0, with probability tending to one, there are disjoint strings
  of these lengths over (x₁,x₂) whose deviations from the ideal positions are at most e^{-h_L}, whose centres are available
  positions, different for strings of one length, and whose numbers are N∫ρ_j + O(δN), N = L for periodic and N = 2L for open
  chains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Seg
open Inv (HolExt SecEst UnitTwist)
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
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
    (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D))
include hl hT hz hd he hr hν hF h32

/-- **Theorem A(i) at Δ = 1** for the positions of the roots in ℝ × ℝ: they converge weakly in probability to the measure of the
strings with the densities ρ_j = T_j - H_j. -/
theorem roots_isotropic : Dn volume (fun j : ℕ => j) (fun j x => T z b j x - holes (l z b) (T z b) j x) ∧
    RootsTo ℙ (fun L => e.r * L) (fun L ω i => posR (r L ω i))
      (strP volume (fun j : ℕ => j) (axisH 1) fun j x => T z b j x - holes (l z b) (T z b) j x) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hD := Dn.of_competitor (M := lineModel)
    (equilibrium_competitor lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b))
  have : IsFiniteMeasure (strP volume (fun j : ℕ => j) (axisH 1) fun j x => T z b j x - holes (l z b) (T z b) j x) :=
    strT_finite hD fun _ _ => strP_meas _ _
  refine ⟨hD, rootsTo_R _ ?_⟩
  rw [← target_map volume 1 _ sphR_cont.measurable]
  exact (Inv.thmA_isotropic_of_est ℙ hl hT hz hd e he r hr hν hF h32).2.2.2

variable {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂)
  (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
include hh hh' h12 hx

/-- **The data near one interval of centres at Δ = 1** for the rows j ≤ N (13b_precision.tex:45-87, 205-292). -/
theorem data_isotropic (N : ℕ) :
    ∃ (γ τ b₀ M : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ),
      DataA 1 ℙ id (fun L ω i => posR (r L ω i)) x₁ x₂ h e.r N (fun a => Sum.elim (p₀ a) (p' a))
        (fun a ε η w => ∀ j ∈ Icc 1 N,
          LocalO (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) (F a.1 a.2) 1 j 1 ε η (w + rowSh 1 j))
        (fun j a => psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j) γ τ b₀ M := by
  obtain ⟨τ₀, hτ₀, -, hS₀⟩ := Inv.exists_margin isOpen_compl_singleton h12 (fun x hx' => hx x hx') one_pos
  obtain ⟨τ₁, k, k', p₀, p', γ, hτ₁, hγ, -, hmul, hlist, hcon⟩ :=
    local_isotropic_of_est ℙ hl hT hz hd e he r hr hν hF h32 hh hh' h12 hx N
  obtain ⟨τ, b₀, M, H⟩ := data_axis (P := ℙ) (φ := id) (w := fun L ω i => posR (r L ω i)) (Q := fun L ω => Qline (r L ω)) e he
    differentiable_id (differentiable_const _) one_pos (η := Complex.I) (by rw [Complex.ofReal_one, one_mul]) (by simp)
    (fun L ω => Qline_diff _) (fun L ω => Inv.geo_line (hr L ω)) hF hτ₀ (fun x hx' => hS₀ hx') hh hh'
    (fun L ω D b l hDc _ hb h => cntQ_line hDc hb (r L ω) l h)
    (fun j hj => phaseOn_isotropic ℙ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) hτ₁ hγ
    (fun a u _ => mul_line (fun σ hσ => shifts_re hσ) (hmul a u)) hlist hcon
  exact ⟨γ, τ, b₀, M, k, k', p₀, p', H⟩

/-- **Theorem 6.1, first part, for one interval of centres at Δ = 1** (13b_precision.tex:205-327). -/
theorem piece_isotropic (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ℙ L {ω | ¬ ∃ S : Strings (fun j : ℕ => j) ℝ (n L ω),
      OnPiece volume (fun j : ℕ => j) (axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) J (Ioo x₁ x₂) (e.r * L)
          (fun i => posR (r L ω i)) (Real.exp (-h L)) δ S ∧
        (∀ i, Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 (S.t i)) (S.c i)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := roots_isotropic ℙ hl hT hz hd e he r hr hν hF h32
  obtain ⟨γ, τ, b₀, M, k, k', p₀, p', H⟩ := data_isotropic ℙ hl hT hz hd e he r hr hν hF h32 hh hh' h12 hx (J.sup id)
  have h1 := piece_axis (lam := volume) coord_line one_pos e.r_pos hw hD
    (fun j hj => Finset.mem_Icc.2 ⟨hJ j hj, Finset.le_sup (f := id) hj⟩) h12 (injOn_id _)
    (by rw [image_id]; exact (convex_Ioo x₁ x₂).addHaar_frontier volume) hh H hδ
  refine likely_imp h1 fun L ω ⟨S, h2, h3, h4⟩ => ⟨S, by rwa [image_id] at h2, fun i => ?_, h4⟩
  obtain ⟨x, -, h5, h6⟩ := h3 i
  exact h5 ▸ h6

#print axioms roots_isotropic
#print axioms data_isotropic
#print axioms piece_isotropic

end XXZ.AnnalsGibbs.TBA.Bridge.Six

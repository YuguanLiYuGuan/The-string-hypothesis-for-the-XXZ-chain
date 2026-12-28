import AnnalsGibbs.ClaudeTBAMainD

/-!
Statement file for the equivalence in Theorem 7.1 at Δ ≥ 1 (thermal/14o_scattering.tex:59-62): in the function classes of
Section 4.1 the equations (7.5), (7.6) are equivalent to the nearest-neighbour equations (4.3), (4.2), and they have
only the equilibrium densities as solution.

The class consists of integrable T_i, ρ_i, i ≥ 1, with 0 < ρ_i < T_i almost everywhere, whose potentials
ℓ_i = log((T_i - ρ_i)/ρ_i) satisfy the growth condition (4.4), sup_i ‖ℓ_i - l_i⁰‖_∞ < ∞.  Equations between such functions
hold almost everywhere.  The condition sup_i ∫(T_i - ρ_i) < ∞ of Section 4.1 is not assumed for (7.5): it follows.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

section Reduction
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] (M : Model X volume)
  {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} (hs : s = M.S.s) (ha : a = M.a) (hg : g = M.g) (h0 : ∀ x, a 0 x = 0)
  {b z : ℝ} (hz : z ≤ 0)
include hs ha hg h0 hz

/-- In the class, (7.5) at almost every point implies absolute convergence in L¹. -/
theorem density_L1 {T ρ : ℕ → X → ℝ} (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C)
    (h : ∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC a ρ i (j+1) x) ∧ T i x = a i x - ∑' j : ℕ, scatC a ρ i (j+1) x)
    {i : ℕ} (hi : 1 ≤ i) : Summable fun j : ℕ => ∫ x, |scatC a ρ i (j+1) x| := by
  subst hs ha hg
  obtain ⟨C, hC⟩ := hgrow
  have eC := fun i (hi : 1 ≤ i) (j : ℕ) x => scatC_eq M h0 ρ hi (show 1 ≤ j + 1 by omega) x
  have mT : ∀ i, 1 ≤ i → ∫ x, T i x ≤ 1 := fun i hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← M.a_mass n]
    refine integral_mono_ae (iT _ hi) (M.a_int n) ((h _ hi).mono fun x hx => ?_)
    have : 0 ≤ ∑' j : ℕ, scatC M.a ρ (n+1) (j+1) x := tsum_nonneg fun j => by
      rw [eC _ hi, conv_eq]
      refine integral_nonneg_of_ae ((hpos (j+1) (by omega)).mono fun y hy => ?_)
      exact mul_nonneg ((Axis.ker_Bk M _ _).nonneg _) hy.1.le
    change T (n+1) x ≤ M.a (n+1) x
    linarith [hx.2]
  have mρ : ∀ n : ℕ, ∫ x, |ρ (n+1) x| ≤ Real.exp C * Axis.wt n := fun n => by
    have h1 : ∫ x, |ρ (n+1) x| ≤ ∫ x, Real.exp C * Axis.wt n * T (n+1) x := by
      refine integral_mono_ae (iρ _ (by omega)).abs ((iT _ (by omega)).const_mul _) ?_
      filter_upwards [hpos (n+1) (by omega), hC (n+1) (by omega)] with x hx hx2
      have h2 : Real.exp (-potL T ρ (n+1) x) = ρ (n+1) x / (T (n+1) x - ρ (n+1) x) := by
        rw [Real.exp_neg, potL, Real.exp_log (div_pos (sub_pos.2 hx.2) hx.1), inv_div]
      have h3 := Axis.exp_bound (z := z) (n := n) hx2
      have h4 := sub_pos.2 hx.2
      rw [h2, div_le_iff₀ h4] at h3
      rw [abs_of_pos hx.1]
      refine h3.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.exp_pos _).le (Axis.wt_nonneg n)))
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Axis.wt_nonneg n)) (mT _ (by omega)))
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => abs_nonneg _) (fun j => ?_)
    ((Axis.summable_wt.mul_left (Real.exp C)).mul_left (2 * (i:ℝ)))
  simp only [eC i hi]
  refine (Axis.conv_L1 (Axis.ker_Bk M i (j+1)) (iρ _ (by omega))).trans
    (mul_le_mul ((Axis.mass_Bk_le M i (j+1)).trans ?_) (mρ j) (integral_nonneg fun x => abs_nonneg _) (by positivity))
  have : ((min i (j+1) : ℕ):ℝ) ≤ i := by exact_mod_cast min_le_left _ _
  linarith

theorem pot_class {T ρ : ℕ → X → ℝ} (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    Axis.PotClass volume z (potL T ρ) :=
  ⟨fun j hj => (((iT j hj).aemeasurable.sub (iρ j hj).aemeasurable).div (iρ j hj).aemeasurable).log.aestronglyMeasurable,
    hgrow⟩

theorem equivalence_of {T ρ : ℕ → X → ℝ} (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC a ρ i (j+1) x) ∧
        T i x = a i x - ∑' j : ℕ, scatC a ρ i (j+1) x) ↔
      (∃ C, ∀ i, 1 ≤ i → ∫ x, (T i x - ρ i x) ≤ C) ∧
        ∀ i, 1 ≤ i → ∀ᵐ x, T i x = (if i = 1 then s x else 0) + halfK s (fun j y => T j y - ρ j y) i x) ∧
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC a (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * g * a i x - z * i + ∑' j : ℕ, scatC a (potR T ρ) i (j+1) x) ↔
      ∀ i, 1 ≤ i → ∀ᵐ x, potL T ρ i x = (if i = 1 then 4 * π * b * g * s x else 0) +
        halfK s (fun j y => Real.log (1 + Real.exp (potL T ρ j y))) i x) := by
  have hL := density_L1 M hs ha hg h0 hz iT iρ hpos hgrow
  have hP := pot_class M hs ha hg h0 hz iT iρ hgrow
  subst hs ha hg
  have eC := fun (f : ℕ → X → ℝ) i (hi : 1 ≤ i) (j : ℕ) x => scatC_eq M h0 f hi (show 1 ≤ j + 1 by omega) x
  have h5 := Axis.densities_iff M iT iρ fun i hi => (hpos i hi).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  refine ⟨⟨fun h => ?_, fun h i hi => ?_⟩, ?_⟩
  · have h6 := competes_iff.2 (h5.1 fun i hi => ⟨by simpa only [eC _ i hi] using hL h hi, (h i hi).mono fun x hx => by
      have := hx.1.hasSum
      rw [show ∑' j : ℕ, scatC M.a ρ i (j+1) x = M.a i x - T i x by linarith [hx.2]] at this
      simpa only [eC _ i hi] using this⟩)
    exact ⟨h6.2.2.1, h6.2.2.2⟩
  · have h6 := (h5.2 (competes_iff.1 ⟨fun j hj => (iT j hj).sub (iρ j hj),
      fun j hj => (hpos j hj).mono fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩, h.1, h.2⟩) i hi).2
    refine h6.mono fun x hx => ?_
    simp only [eC _ i hi]
    exact ⟨hx.summable, by rw [hx.tsum_eq]; ring⟩
  · have h6 := Axis.potentials_iff M hP hz b
    have e1 : ∀ i, 1 ≤ i → ∀ x, ((Summable fun j : ℕ => scatC M.a (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * M.g * M.a i x - z * i + ∑' j : ℕ, scatC M.a (potR T ρ) i (j+1) x) ↔
        HasSum (fun j => conv volume (Axis.Bk M i (j+1)) (fun y => Real.log (1 + Real.exp (-potL T ρ (j+1) y))) x)
          (potL T ρ i x + z * i - 4 * π * b * M.g * M.a i x) := fun i hi x => by
      simp only [eC _ i hi]
      constructor
      · rintro ⟨h7, h8⟩
        have := h7.hasSum
        rwa [show ∑' j : ℕ, conv volume (Axis.Bk M i (j+1)) (potR T ρ (j+1)) x =
          potL T ρ i x + z * i - 4 * π * b * M.g * M.a i x by linarith [h8]] at this
      · intro h7
        exact ⟨h7.summable, by
          have := h7.tsum_eq
          change ∑' j : ℕ, conv volume (Axis.Bk M i (j+1)) (potR T ρ (j+1)) x = _ at this
          rw [this]; ring⟩
    refine Iff.trans (forall₂_congr fun i hi => eventually_congr (Eventually.of_forall (e1 i hi))) (h6.trans ?_)
    refine forall₂_congr fun i _ => eventually_congr (Eventually.of_forall fun x => ?_)
    rw [src_eq, halfK_eq]

/-- In the class, (7.5) and (7.6) hold only for the equilibrium densities. -/
theorem unique_of {l₀ T₀ : ℕ → X → ℝ} (hl : Class44 z l₀) (h42 : Eq42 s g b l₀) (hT : BddRows T₀) (h43 : Eq43 s l₀ T₀)
    {T ρ : ℕ → X → ℝ} (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC a ρ i (j+1) x) ∧
        T i x = a i x - ∑' j : ℕ, scatC a ρ i (j+1) x) ∧
      ∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC a (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * g * a i x - z * i + ∑' j : ℕ, scatC a (potR T ρ) i (j+1) x) ↔
    ∀ i, 1 ≤ i → ∀ᵐ x, T i x = T₀ i x ∧ ρ i x = T₀ i x - hole l₀ T₀ i x := by
  have hL := density_L1 M hs ha hg h0 hz iT iρ hpos hgrow
  have hP := pot_class M hs ha hg h0 hz iT iρ hgrow
  subst hs ha hg
  have eC := fun (f : ℕ → X → ℝ) i (hi : 1 ≤ i) (j : ℕ) x => scatC_eq M h0 f hi (show 1 ≤ j + 1 by omega) x
  have h5 := (M.scattering hz (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩)).solution T ρ iT iρ hpos hP
  constructor
  · rintro ⟨h6, h7⟩ i hi
    have h8 := h5.1 (fun i hi => ⟨by simpa only [eC _ i hi] using hL h6 hi, (h6 i hi).mono fun x hx => by
        have := hx.1.hasSum
        rw [show ∑' j : ℕ, scatC M.a ρ i (j+1) x = M.a i x - T i x by linarith [hx.2]] at this
        simpa only [eC _ i hi] using this, (h7 i hi).mono fun x hx => by
        have := hx.1.hasSum
        rw [show ∑' j : ℕ, scatC M.a (potR T ρ) i (j+1) x =
          potL T ρ i x - (4 * π * b * M.g * M.a i x - z * i) by linarith [hx.2]] at this
        simp only [eC _ i hi] at this
        exact this⟩) i hi
    filter_upwards [h8.1, h8.2] with x h9 h10
    exact ⟨h9, h10⟩
  · intro h
    have h8 := h5.2 fun i hi => ⟨(h i hi).mono fun x hx => hx.1, (h i hi).mono fun x hx => hx.2⟩
    refine ⟨fun i hi => (h8 i hi).2.1.mono fun x hx => ?_, fun i hi => (h8 i hi).2.2.mono fun x hx => ?_⟩
    · simp only [eC _ i hi]
      exact ⟨hx.summable, by rw [hx.tsum_eq]; ring⟩
    · simp only [eC _ i hi]
      refine ⟨hx.summable, ?_⟩
      have := hx.tsum_eq
      change ∑' j : ℕ, conv volume (Axis.Bk M i (j+1)) (potR T ρ (j+1)) x = potL T ρ i x - _ at this
      rw [this]; ring

end Reduction

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex:59-62) at Δ = 1, the equivalence.
Let z ≤ 0 and let T_i, ρ_i be integrable, 0 < ρ_i < T_i almost everywhere, with sup_i ‖ℓ_i - log(χ_i χ_{i+2})‖_∞ < ∞.  Then
(7.5) holds if and only if (4.3), T = e₁ s + 𝒦(T - ρ), holds and sup_i ∫(T_i - ρ_i) < ∞; and
(7.6) holds if and only if (4.2), ℓ = 4πb e₁ s + 𝒦 log(1 + e^ℓ), holds.  The equations hold for almost every x. -/
theorem thm_7_1_equivalence_isotropic {b z : ℝ} (hz : z ≤ 0) {T ρ : ℕ → ℝ → ℝ}
    (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC aLin ρ i (j+1) x) ∧
        T i x = aLin i x - ∑' j : ℕ, scatC aLin ρ i (j+1) x) ↔
      (∃ C, ∀ i, 1 ≤ i → ∫ x, (T i x - ρ i x) ≤ C) ∧
        ∀ i, 1 ≤ i → ∀ᵐ x, T i x = (if i = 1 then sLin x else 0) + halfK sLin (fun j y => T j y - ρ j y) i x) ∧
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC aLin (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * aLin i x - z * i + ∑' j : ℕ, scatC aLin (potR T ρ) i (j+1) x) ↔
      ∀ i, 1 ≤ i → ∀ᵐ x, potL T ρ i x = (if i = 1 then 4 * π * b * sLin x else 0) +
        halfK sLin (fun j y => Real.log (1 + Real.exp (potL T ρ j y))) i x) := by
  have h := equivalence_of lineModel (g := 1) (b := b) sLin_eq aLin_eq rfl aLin_zero hz iT iρ hpos hgrow
  simpa only [mul_one] using h

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex:59-62) for Δ > 1, the equivalence; the assertions are those of
`thm_7_1_equivalence_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ and g = sinh t. -/
theorem thm_7_1_equivalence_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ} (hz : z ≤ 0)
    {T ρ : ℕ → AddCircle (2 * π) → ℝ}
    (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC (aCir t) ρ i (j+1) x) ∧
        T i x = aCir t i x - ∑' j : ℕ, scatC (aCir t) ρ i (j+1) x) ↔
      (∃ C, ∀ i, 1 ≤ i → ∫ x, (T i x - ρ i x) ≤ C) ∧
        ∀ i, 1 ≤ i → ∀ᵐ x, T i x = (if i = 1 then sCir t x else 0) + halfK (sCir t) (fun j y => T j y - ρ j y) i x) ∧
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC (aCir t) (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * Real.sinh t * aCir t i x - z * i +
          ∑' j : ℕ, scatC (aCir t) (potR T ρ) i (j+1) x) ↔
      ∀ i, 1 ≤ i → ∀ᵐ x, potL T ρ i x = (if i = 1 then 4 * π * b * Real.sinh t * sCir t x else 0) +
        halfK (sCir t) (fun j y => Real.log (1 + Real.exp (potL T ρ j y))) i x) := by
  subst ht
  exact equivalence_of (circleModel Δ hΔ) (sCir_eq _) rfl rfl (aCir_zero _) hz iT iρ hpos hgrow

/-- **Theorem 7.1** at Δ = 1, uniqueness.  In the class of `thm_7_1_equivalence_isotropic` the equations (7.5), (7.6) hold
almost everywhere if and only if T_i and ρ_i are, for every i, almost everywhere equal to the equilibrium densities. -/
theorem thm_7_1_unique_isotropic {b z : ℝ} (hz : z ≤ 0) {l₀ T₀ : ℕ → ℝ → ℝ} (hl : Class44 z l₀) (h42 : Eq42 sLin 1 b l₀)
    (hT : BddRows T₀) (h43 : Eq43 sLin l₀ T₀) {T ρ : ℕ → ℝ → ℝ}
    (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC aLin ρ i (j+1) x) ∧
        T i x = aLin i x - ∑' j : ℕ, scatC aLin ρ i (j+1) x) ∧
      ∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC aLin (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * aLin i x - z * i + ∑' j : ℕ, scatC aLin (potR T ρ) i (j+1) x) ↔
    ∀ i, 1 ≤ i → ∀ᵐ x, T i x = T₀ i x ∧ ρ i x = T₀ i x - hole l₀ T₀ i x := by
  have h := unique_of lineModel (g := 1) sLin_eq aLin_eq rfl aLin_zero hz hl h42 hT h43 iT iρ hpos hgrow
  simpa only [mul_one] using h

/-- **Theorem 7.1** for Δ > 1, uniqueness; the assertion is that of `thm_7_1_unique_isotropic` on the circle ℝ/2πℤ. -/
theorem thm_7_1_unique_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ} (hz : z ≤ 0)
    {l₀ T₀ : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 z l₀) (h42 : Eq42 (sCir t) (Real.sinh t) b l₀)
    (hT : BddRows T₀) (h43 : Eq43 (sCir t) l₀ T₀) {T ρ : ℕ → AddCircle (2 * π) → ℝ}
    (iT : ∀ i, 1 ≤ i → Integrable (T i)) (iρ : ∀ i, 1 ≤ i → Integrable (ρ i))
    (hpos : ∀ i, 1 ≤ i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, 1 ≤ i → ∀ᵐ x, |potL T ρ i x - Real.log (chiJ i z * chiJ (i+2) z)| ≤ C) :
    ((∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC (aCir t) ρ i (j+1) x) ∧
        T i x = aCir t i x - ∑' j : ℕ, scatC (aCir t) ρ i (j+1) x) ∧
      ∀ i, 1 ≤ i → ∀ᵐ x, (Summable fun j : ℕ => scatC (aCir t) (potR T ρ) i (j+1) x) ∧
        potL T ρ i x = 4 * π * b * Real.sinh t * aCir t i x - z * i +
          ∑' j : ℕ, scatC (aCir t) (potR T ρ) i (j+1) x) ↔
    ∀ i, 1 ≤ i → ∀ᵐ x, T i x = T₀ i x ∧ ρ i x = T₀ i x - hole l₀ T₀ i x := by
  subst ht
  exact unique_of (circleModel Δ hΔ) (sCir_eq _) rfl rfl (aCir_zero _) hz hl h42 hT h43 iT iρ hpos hgrow

#print axioms thm_7_1_equivalence_isotropic
#print axioms thm_7_1_equivalence_easyAxis
#print axioms thm_7_1_unique_isotropic
#print axioms thm_7_1_unique_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end

import AnnalsGibbs.ClaudeTBAMainHd

/-!
Theorem A(i) implies Theorem A(ii), in the coordinates of ℂ/pℤ, for Δ ≥ 1; the passage from fixed sectors to the full ensemble
for Theorem A(i).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Main
namespace Regime
open Raw Axis Lim Asg Ang
open scoped LogQuad

section Sphere
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- (1.6) on ℂ/pℤ gives the weak convergence on a compact space S with a continuous map ℂ/pℤ → S. -/
theorem sphere_of {ψ : ℂ → S} (hc : Continuous ψ) (hψ : ∀ x, ψ (x + R.p) = ψ x) {ξ : ℂ ⊕ R.E → S} (h1 : ∀ x, ξ (.inl x) = ψ x)
    {μ : Measure ℂ} (h : R.RootsConverge P e w μ) (f : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, f (ξ (w n ω i)) - ∫ x, f (ψ x) ∂μ|}) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, |f s| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    exact ⟨C, fun s => hC s (mem_univ s)⟩
  have hC' : ∀ s, |f s| ≤ |C| + 1 := fun s => (hC s).trans ((le_abs_self C).trans (by linarith))
  have hC0 : 0 < |C| + 1 := by positivity
  have lim := (h.weak (fun x => f (ψ x)) (f.continuous.comp hc) ⟨_, fun x => hC' (ψ x)⟩ (fun x => by rw [hψ]) (ε/2)
    (by positivity)).add (h.ends (ε / (2 * (|C| + 1))) (by positivity))
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun n =>
    (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h5
  rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le, not_le] at h5
  obtain ⟨h5, h6⟩ := h5
  rw [mem_ofPred_eq] at hω
  rw [integral_rootMeasure] at h5
  set N : ℝ := ((e.r * (n+2) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by
    have : 0 < e.r := by cases e <;> simp [Bdry.r]
    positivity
  have e1 : |N⁻¹ * ∑ i, f (ξ (w n ω i)) - N⁻¹ * ∑ i, Sum.elim (fun x => f (ψ x)) (fun _ => 0) (w n ω i)| ≤
      (|C| + 1) * (({i | ∃ a, w n ω i = .inr a}.ncard : ℝ) / N) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 hN0.le), mul_div_assoc', inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN0.le
    have e2 : ∀ y : ℂ ⊕ R.E, |f (ξ y) - Sum.elim (fun x => f (ψ x)) (fun _ => 0) y| ≤
        if ∃ a, y = .inr a then |C| + 1 else 0 := by
      rintro (x | a)
      · rw [h1, Sum.elim_inl, sub_self, abs_zero]; split_ifs <;> positivity
      · rw [Sum.elim_inr, sub_zero, ite_eq_left ⟨a, rfl⟩]; exact hC' _
    refine (Finset.sum_le_sum fun i _ => e2 (w n ω i)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) hC0.le
    simpa using hi
  rw [lt_div_iff₀ (by positivity)] at h6
  rw [abs_le] at e1
  rw [abs_lt] at h5
  rcases le_abs.1 hω with h7 | h7 <;> nlinarith [e1.1, e1.2, h5.1, h5.2]

end Sphere

section Axial
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}

/-- (i) implies (ii) at Δ = 1. -/
theorem strings_line {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} {t : ℝ} {ρ : ℕ → ℝ → ℝ} (hD : Dn volume (fun j : ℕ => j) ρ)
    (h : rational.RootsConverge P e w (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) ρ)) :
    ∃ S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω),
      rational.StringsCover P e w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) ρ S := by
  have hψ : Continuous fun x : ℂ => (x : OnePoint ℂ) := OnePoint.continuous_coe
  have hT : rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) ρ =
      strT volume (fun j : ℕ => j) (fun j k (x : ℝ) => (x:ℂ) + (((2 * (k:ℝ) - j - 1) * t : ℝ) : ℂ) * Complex.I) ρ := by
    rw [target_eq]; congr 1; exact Measure.restrict_univ
  suffices h1 : _ by
    obtain ⟨S, hS⟩ := (assigned_R (P := fun L => P (L-2)) (n := fun L => m (L-2)) (e.toEnds 0) t hD
      (r := fun L ω i => toSph (w (L-2) ω i)) h1).strings
    exact cover_rational hS
  intro f ε hε
  refine (tendsto_add_atTop_iff_nat 2).1 ((sphere_of (R := rational) hψ (fun x => ?_) (ξ := toSph) (fun _ => rfl) h f hε).congr
    fun n => ?_)
  · change ((x + 0 : ℂ) : OnePoint ℂ) = x
    rw [add_zero]
  · simp only [integral_rootM _ _ f.continuous.measurable, e.toEnds_r, hT]
    rw [← integral_map hψ.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      strT_map volume _ ρ (fun i k => by fun_prop) hψ.measurable]
    rfl

/-- (i) implies (ii) for Δ > 1. -/
theorem strings_circ {Δ : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {t : ℝ} {ρ : ℕ → Circ → ℝ} (hD : Dn volume (fun j : ℕ => j) ρ)
    (hρ : ∀ j, 1 ≤ j → Measurable (ρ j))
    (h : (trigonometric Δ).RootsConverge P e w
      ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) fun j x => ρ j (x : Circ))) :
    ∃ S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω), (trigonometric Δ).StringsCover P e w (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * t) (fun j x => ρ j (x : Circ)) S := by
  let κ : ℂ → Cyl := fun x => .inl (((x.re : ℝ) : Circ), x.im)
  have hκ : Measurable κ := measurable_inl.comp ((AddCircle.measurable_mk'.comp Complex.measurable_re).prodMk
    Complex.measurable_im)
  have hT : ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t) fun j x => ρ j (x : Circ)).map κ =
      Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)) := by
    rw [target_eq, strT_map _ _ _ (pt_meas _) hκ]
    refine Eq.trans ?_ (strT_pull mk_preserving (fun j : ℕ => j) (pt := fun j k x => (Sum.inl (x, (2 * (k:ℝ) - j - 1) * t) : Cyl))
      (fun i k => by fun_prop) hρ).symm
    congr 1
    funext j k x
    change (Sum.inl ((((x + (((2 * (k:ℝ) - j - 1) * t : ℝ) : ℂ) * Complex.I).re : ℝ) : Circ),
      (x + (((2 * (k:ℝ) - j - 1) * t : ℝ) : ℂ) * Complex.I).im) : Cyl) = _
    simp
  suffices h1 : _ by
    obtain ⟨S, hS⟩ := (assigned_C (P := fun L => P (L-2)) (n := fun L => m (L-2)) (e.toEnds 0) t hD
      (r := fun L => w (L-2)) h1).strings
    exact cover_trigonometric hS
  intro f ε hε
  refine (tendsto_add_atTop_iff_nat 2).1 ((sphere_of (R := trigonometric Δ) sphT_cont (fun x => ?_) (ξ := fun i => zeta (cyl i))
    (fun _ => rfl) h f hε).congr fun n => ?_)
  · have e1 : (((x + (trigonometric Δ).p).re : ℝ) : Circ) = ((x.re : ℝ) : Circ) := by
      have := coe_add_int x.re 1
      rw [← this]; congr 1; change (x + ((2 * π : ℝ) : ℂ)).re = _; simp
    have e2 : (x + (trigonometric Δ).p).im = x.im := by change (x + ((2 * π : ℝ) : ℂ)).im = _; simp
    unfold sphT
    rw [e1, e2]
  · have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    simp only [integral_rootM _ _ hm, e.toEnds_r, ← hT, integral_map hκ.aemeasurable hm.aestronglyMeasurable]
    rfl

end Axial

end Regime

#print axioms Regime.sphere_of
#print axioms Regime.strings_line
#print axioms Regime.strings_circ
end XXZ.AnnalsGibbs.TBA.Main
end

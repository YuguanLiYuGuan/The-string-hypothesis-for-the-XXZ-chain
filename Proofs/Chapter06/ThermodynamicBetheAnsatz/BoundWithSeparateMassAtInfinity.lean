import AnnalsGibbs.ClaudeTBAMainA
import AnnalsGibbs.ClaudeTBALemma53
import AnnalsGibbs.ClaudeTBADiff

/-!
Statement file for Lemma 5.3 (thermal/10_axisroots.tex:94-103) and for Lemma 6.4 at Δ ≥ 1
(thermal/13c_distinct.tex:129-132).

Lemma 5.3 concerns Δ = 1, where φ(w) = w/2 and rapidities range over the plane ℂ, compactified by one point ∞.  A finite
positive measure on ℂ ∪ {∞} is given by its restriction μ to ℂ and its mass m at ∞.  The kernel of the potential (5.1)
is zero at ∞.  Hence m does not enter the potential, but it is part of the mass ν = μ(ℂ) + m in (5.8).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real OnePoint

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### Lemma 5.3 -/

/-- (5.1) for the plane, φ(w) = w/2: V(w) = ∫ (log|(w-w')/2| - log((1+|w'|)/2)) dμ(w'). -/
def potV (μ : Measure ℂ) (w : ℂ) : ℝ := ∫ w', (Real.log ‖(w - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2)) ∂μ

/-- (5.8) at Δ = 1: f_x(u) = V(x+iu) - ν log u. -/
def potF (μ : Measure ℂ) (ν x u : ℝ) : ℝ := potV μ (x + u * I) - ν * Real.log u

/-- The sample points b_n = n + y_n, n ≥ 0, with y_{n+1} = 1 - y_n and y_n = y for n = n₀, that is, y_n = y if n - n₀ is
even and y_n = 1 - y if it is odd (thermal/10_axisroots.tex:33-34, 91-92). -/
def sampB (n₀ n : ℕ) (y : ℝ) : ℝ := n + if Even (n + n₀) then y else 1 - y

theorem sampB_start (n₀ : ℕ) (y : ℝ) : sampB n₀ n₀ y = n₀ + y := by simp [sampB]

/-- b_{n-1} = n - y_n. -/
theorem sampB_pred (n₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : sampB n₀ (n-1) y = n - (sampB n₀ n y - n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : Even (k + 1 + n₀) ↔ ¬ Even (k + n₀) := by rw [add_right_comm, Nat.even_add_one]
  unfold sampB
  rw [Nat.add_sub_cancel]
  by_cases hk : Even (k + n₀) <;> simp [h, hk] <;> ring

section Compact
open scoped LogQuad

/-- The measure on ℂ ∪ {∞} with restriction μ to ℂ and mass m at ∞. -/
def withInfty (μ : Measure ℂ) (m : ℝ) : Measure (OnePoint ℂ) := μ.map (↑) + ENNReal.ofReal m • Measure.dirac ∞

variable (μ : Measure ℂ) [IsFiniteMeasure μ] {m : ℝ}

instance (m : ℝ) : IsFiniteMeasure (withInfty μ m) := by
  unfold withInfty
  have : IsFiniteMeasure (ENNReal.ofReal m • (Measure.dirac ∞ : Measure (OnePoint ℂ))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem fin_withInfty (m : ℝ) : LogQuad.fin (withInfty μ m) = μ := by
  ext A hA
  rw [LogQuad.fin, LogQuad.coe_embedding.comap_apply, withInfty, add_apply,
    LogQuad.coe_embedding.map_apply, preimage_image_eq _ LogQuad.coe_embedding.injective]
  simp

theorem mass_withInfty (hm : 0 ≤ m) : (withInfty μ m).real univ = μ.real univ + m := by
  rw [LogQuad.mass_split, fin_withInfty]
  congr 1
  rw [measureReal_def, withInfty, add_apply, LogQuad.coe_embedding.map_apply]
  simp [hm]

theorem withInfty_conj (h : μ.map (starRingEnd ℂ) = μ) (m : ℝ) :
    (withInfty μ m).map (OnePoint.map (starRingEnd ℂ)) = withInfty μ m := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hm : Measurable (OnePoint.map (starRingEnd ℂ)) :=
    (OnePoint.continuous_map Complex.continuous_conj
      Complex.conjCLE.toHomeomorph.map_coclosedCompact.le).measurable
  have e : (OnePoint.map (starRingEnd ℂ)) ∘ ((↑) : ℂ → OnePoint ℂ) = (↑) ∘ (starRingEnd ℂ) := rfl
  unfold withInfty
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_dirac' hm,
    Measure.map_map hm LogQuad.coe_embedding.measurable, e,
    ← Measure.map_map LogQuad.coe_embedding.measurable hc, h]
  · rfl
  · exact hm.aemeasurable

theorem integrable_withInfty (m : ℝ) (w : ℂ) : Integrable (LogQuad.kerInf w) (withInfty μ m) ↔
    Integrable (fun w' => Real.log ‖(w - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2)) μ := by
  rw [LogQuad.integrable_split, fin_withInfty]
  rfl

theorem V_withInfty (m : ℝ) (w : ℂ) : LogQuad.V (withInfty μ m) w = potV μ w := by
  by_cases h : Integrable (LogQuad.kerInf w) (withInfty μ m)
  · rw [LogQuad.V_eq (LogQuad.integrable_split.1 h), fin_withInfty]
    rfl
  · rw [LogQuad.V, integral_undef h, potV, integral_undef (fun h1 => h ((integrable_withInfty μ m w).2 h1))]

end Compact

/-- **Lemma 5.3** (lem:logquad, thermal/10_axisroots.tex:94-103), Δ = 1.  There is a constant C with the following property.
Let μ be a finite positive measure on ℂ, invariant under complex conjugation, let m ≥ 0 be the mass at infinity and
ν = μ(ℂ) + m.  For almost every x the integral V(x+iu) converges absolutely for every real u.  For every bounded interval
K = [A,B], every N and every starting index n₀ of the sample points,
(5.10) ∫_K ∫_0^1 (Σ_{n=1}^N n [f_x(b_n) - f_x(b_{n-1})])₊ dy dx ≤ C_K ν with C_K = C(B-A),
and the integrand is integrable on K × [0,1].  C depends neither on μ, m, K nor on N, n₀. -/
theorem lemma_5_3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], μ.map (starRingEnd ℂ) = μ →
    ∀ m : ℝ, 0 ≤ m → ∀ ν : ℝ, ν = μ.real univ + m →
    (∀ᵐ x : ℝ, ∀ u : ℝ,
      Integrable (fun w' => Real.log ‖((x + u * I : ℂ) - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2)) μ) ∧
    ∀ A B : ℝ, A ≤ B → ∀ n₀ N : ℕ,
      IntegrableOn (fun p : ℝ × ℝ => max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (potF μ ν p.1 (sampB n₀ n p.2) - potF μ ν p.1 (sampB n₀ (n-1) p.2))) 0) (Icc A B ×ˢ Icc 0 1) ∧
      ∫ x in A..B, ∫ y in (0:ℝ)..1, max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (potF μ ν x (sampB n₀ n y) - potF μ ν x (sampB n₀ (n-1) y))) 0 ≤ C * (B - A) * ν := by
  obtain ⟨C, hC, h⟩ := LogQuad.lemma_5_3
  refine ⟨C, hC, fun μ _ hμ m hm ν hν => ?_⟩
  have h1 := h (withInfty μ m) (withInfty_conj μ hμ m)
  have e : ∀ x u, LogQuad.fx (withInfty μ m) x u = potF μ ν x u := fun x u => by
    unfold LogQuad.fx potF
    rw [V_withInfty, mass_withInfty μ hm, hν]
  simp only [integrable_withInfty, e, mass_withInfty μ hm, ← hν] at h1
  exact h1

/-! ### Lemma 6.4 for Δ ≥ 1 -/

/-- **Lemma 6.4** (lem:different, thermal/13c_distinct.tex:129-132) at Δ = 1: for all real b, z the total densities T_j and
T_k of two distinct rows are not proportional on any open interval (u,v), that is, p T_j + q T_k = 0 on (u,v) only for
p = q = 0. -/
theorem lemma_6_4_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : Class44 z l) (h42 : Eq42 sLin 1 b l)
    (hT : BddRows T) (h43 : Eq43 sLin l T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) {u v : ℝ} (huv : u < v)
    {p q : ℝ} (h : ∀ x ∈ Ioo u v, p * T j x + q * T k x = 0) : p = 0 ∧ q = 0 := by
  rw [sLin_eq] at h42 h43
  exact Smooth.lemma_6_4_isotropic (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩) hj hk hjk huv h

/-- **Lemma 6.4** (lem:different, thermal/13c_distinct.tex:129-132) for Δ > 1: for all real b, z the total densities T_j and
T_k of two distinct rows are not proportional on any open interval of the circle ℝ/2πℤ. -/
theorem lemma_6_4_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ}
    {l T : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 z l) (h42 : Eq42 (sCir t) (Real.sinh t) b l)
    (hT : BddRows T) (h43 : Eq43 (sCir t) l T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) {u v : ℝ} (huv : u < v)
    {p q : ℝ} (h : ∀ x : ℝ, x ∈ Ioo u v → p * T j (x : AddCircle (2 * π)) + q * T k (x : AddCircle (2 * π)) = 0) :
    p = 0 ∧ q = 0 := by
  subst ht
  rw [sCir_eq] at h42 h43
  exact Smooth.lemma_6_4_easyAxis hΔ (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩) hj hk hjk huv h

#print axioms lemma_5_3
#print axioms lemma_6_4_isotropic
#print axioms lemma_6_4_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end

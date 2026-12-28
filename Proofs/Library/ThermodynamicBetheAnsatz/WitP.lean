import AnnalsGibbs.ClaudeTBAWitS
import AnnalsGibbs.ClaudeTBATiePV

/-!
Roots for the easy plane, 0 < α ≤ 1/2, Δ = cos πα.

For every rational or irrational angle and every b, z there are lists of points on the cylinder with its two ends, invariant under
conjugation, whose measures converge weakly to the string measure (1.6).  After the members of the strings are moved to their
ideal positions the lists satisfy all hypotheses of Corollary 1.2 for Δ < 1, `Asg.fixed_fraction_easyPlane`
(13b_precision.tex:5-14, 13c_distinct.tex:2-7).

Main results: `Ang.roots_exist_plane`, `Asg.fixed_fraction_easyPlane_inst`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw
open scoped LogQuad

variable {α : ℝ} {Λ : ℕ∞} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-- A representative, with imaginary part in (0, 2π], of the point of the cylinder ℝ × ℝ/2πℤ with its ends whose coordinate on the
sphere is p. -/
def lftP (p : OnePoint ℂ) : ℂ ⊕ Bool := Sum.map (fun q : Circ × ℝ => (q.2 : ℂ) + secC q.1 * Complex.I) id (zinv p)

theorem cylP_lftP (p : OnePoint ℂ) : cylP (lftP p) = zinv p := by
  unfold lftP
  rcases zinv p with ⟨θ, x⟩ | b
  · change (Sum.inl (((((x:ℂ) + secC θ * Complex.I).im : ℝ) : Circ), ((x:ℂ) + secC θ * Complex.I).re) : Cyl) = _
    simp [secC_coe]
  · rfl

/-- The string measure has mass ν(ρ) = Σ_i u_i ∫ρ_i, for finite and for infinite tables. -/
theorem targetN_real (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) : (Plane.target α Λ ρ τ).real univ = nuS α Λ ρ τ := by
  induction Λ using ENat.recTopCoe with
  | top => exact target_real hL C
  | coe J => exact targetJ_real hL.complete C

theorem cylT_real (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) : (cylT α Λ ρ τ).real univ = nuS α Λ ρ τ := by
  have hm : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  unfold cylT
  rw [measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ, ← measureReal_def, targetN_real hL C]

/-- **Roots with the limit (1.6) for Δ < 1.**  Let 0 < α ≤ 1/2, and let ρ_i be the equilibrium densities of (4.22) at (b,z).  For
every kind of ends there are lists r_L of n_L ≤ ν rL points of the cylinder with its two ends, invariant under conjugation, with
n_L/(rL) → ν(b,z), whose measures (rL)⁻¹ Σ_i δ_{r_i} converge weakly to the measure of the strings. -/
theorem roots_exist_plane (hL : IsLen α Λ) (b z : ℝ) (e : Ends) :
    ∃ (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → ℂ ⊕ Bool), (∀ L, (n L : ℝ) ≤ nuE Λ α b z * (e.r * L : ℕ)) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, cylP (r L (σ i)) = reflCyl (cylP (r L i))) ∧
      Tendsto (fun L => (n L : ℝ) / (e.r * L : ℕ)) atTop (𝓝 (nuE Λ α b z)) ∧
      ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun L => ∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L))) atTop
        (𝓝 (∫ q, f (zeta q) ∂(cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)))) := by
  have C := eqComp hL b z
  have hfin := cylT_fin hL C
  have hν : (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)).real univ = nuE Λ α b z := cylT_real hL C
  set m₀ := cylT α Λ (rhoE Λ α b z) (tauE Λ α b z) with hm₀
  have hinv : (m₀.map zeta).map (OnePoint.map (starRingEnd ℂ)) = m₀.map zeta := by
    rw [Measure.map_map conj_cont.measurable zeta_meas]
    conv_rhs => rw [hm₀, ← cylT_refl, ← hm₀, Measure.map_map zeta_meas meas_reflCyl]
    congr 1
    exact (funext fun c => zeta_refl c).symm
  obtain ⟨n, p, h1, h2, h3, h4⟩ := exists_lists conj_cont conj_conj (m₀.map zeta) hinv e.tendsto_rL
  have hν' : (m₀.map zeta).real univ = nuE Λ α b z := by
    rw [measureReal_def, Measure.map_apply zeta_meas MeasurableSet.univ, preimage_univ, ← measureReal_def, hν]
  rw [hν'] at h3
  refine ⟨n, fun L i => lftP (p L i), fun L => by rw [← hν']; exact h1 L, fun L => ?_, h3, fun f => ?_⟩
  · obtain ⟨σ, hσ⟩ := h2 L
    refine ⟨σ, fun i => ?_⟩
    rw [cylP_lftP, cylP_lftP, hσ]
    conv_lhs => rw [← zeta_zinv (p L i), ← zeta_refl, zinv_zeta]
  · have h6 := h4 f
    rw [integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable] at h6
    refine h6.congr fun L => ?_
    rw [integral_rootM _ _ f.continuous.measurable,
      integral_rootM _ _ (f := fun q => f (zeta q)) (f.continuous.measurable.comp zeta_meas)]
    simp only [Function.comp, cylP_lftP, zeta_zinv]

end XXZ.AnnalsGibbs.TBA.Ang

namespace XXZ.AnnalsGibbs.TBA.Asg
open Axis Lim Plane Smooth Seg Species Raw Ang
open scoped LogQuad

/-- **All hypotheses of `fixed_fraction_easyPlane` hold together.**  For every 0 < α ≤ 1/2, rational or irrational, every b, every
0 < ν ≤ 1/2 and every kind of ends there are a field z ≤ 0, roots and strings, with one-point sample spaces, that satisfy the
hypotheses of Corollary 1.2 for Δ = cos πα.  The deviation of the strings also satisfies the bound of Theorem 6.1 for
h_L = √L + (log 2)/2. -/
theorem fixed_fraction_easyPlane_inst {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (e : Ends) :
    ∃ (z : ℝ) (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → ℂ ⊕ Bool) (S : ∀ L, Strings (fun i : Sp N => i.1.len α) ℝ (n L)), z ≤ 0 ∧
      HasDerivAt (fun z => Pr α b z) (ν - 1/2) z ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |(n L : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
      ExpAccurate (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) e.r volume (fun i : Sp N => i.1.len α)
        (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => spd (rhoE N α b z) (tauE N α b z) i.1) (halfR e) {0}
        (fun L _ i => posP (r L i)) (fun L _ => S L) ∧
      Tendsto (fun L : ℕ => (Measure.dirac () : Measure Unit)
        {_ω | ¬ (S L).Near (fun i k => ((angle α i.1 k : ℝ) : Circ)) (halfR e) (fun i => posP (r L i)) (Real.exp (-√L) / √2)})
          atTop (𝓝 0) := by
  obtain ⟨z, ⟨hz, hd⟩, -⟩ := exists_unique_field hL b h0 h1
  have hν : nuE N α b z = ν := by
    have := ((variational hL b (z := z) fun _ => hz).deriv_z).unique hd
    linarith
  obtain ⟨n, r, -, -, a3, a4⟩ := roots_exist_plane hL b z e
  rw [hν] at a3
  obtain ⟨S, hS⟩ := (assigned_P e (Dn_of_competitor hL (eqComp hL b z)) (Ω := fun _ => Unit) (P := fun _ => Measure.dirac ())
    (n := fun L _ => n L) (r := fun L _ => r L) fun f ε hε => dirac_tendsto (a4 f) hε).strings
  obtain ⟨u, -, -, h2, h3⟩ := hS.snap (pos := posP) (sec := fun q => Sum.inl ((q.1 : ℂ) + secC q.2 * Complex.I))
    (u := fun L _ => r L) fun q => by simp [posP, secC_coe]
  exact ⟨z, n, fun L => u L (), fun L => S L (), hz, hd, fun ε hε => dirac_tendsto a3 hε,
    ExpAccurate.of_near h2 (h3 _ fun L => (Real.exp_pos _).le), h3 _ fun L => by positivity⟩

#print axioms Ang.roots_exist_plane
#print axioms fixed_fraction_easyPlane_inst
end XXZ.AnnalsGibbs.TBA.Asg
end

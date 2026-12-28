import AnnalsGibbs.ClaudeTBAGradD

/-!
Summary of (5.2) of 09_segments.tex, for the plane (Δ = 1) and for the cylinder (Δ ≠ 1).  Weak convergence of the measures on the
compactification implies convergence of the logarithmic potentials in W^{1,p}_loc, 1 ≤ p < 2, also along converging translations,
and Δ V = 2πμ away from infinity.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad
open Axis

/-- **Formula (5.2) at Δ = 1.**  Let m_L → m₀ weakly on the sphere ℂ ∪ {∞}.  Then the potentials V_L(x+iu) and the integrals
gL₁, gL₂ of the gradient of the kernel converge in L^p on every square, 1 ≤ p < 2, along all converging translations a_L → a₀.
For every finite measure μ on the sphere the integrals converge absolutely at almost every point, V, gL₁ and gL₂ are locally in
L^p, gL₁ and gL₂ are the weak derivatives of V in x and in u, and Δ V = 2πμ on the plane in the sense of distributions. -/
theorem eq_5_2_plane {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)} (h : Tendsto m atTop (𝓝 m₀)) :
    (∀ p : ℝ, 1 ≤ p → p < 2 → ∀ (a : ℕ → ℝ × ℝ) (a₀ : ℝ × ℝ), Tendsto a atTop (𝓝 a₀) → ∀ R : ℝ,
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VL (m L) (q + a L).1 (q + a L).2 - VL m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₁ (m L) (q + a L).1 (q + a L).2 - gL₁ m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₂ (m L) (q + a L).1 (q + a L).2 - gL₂ m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0)) ∧
    ∀ (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ],
      (∀ᵐ q : ℝ × ℝ, Integrable (LogQuad.kerInf (q.1 + q.2 * Complex.I)) μ ∧ Integrable (dL₁ (q.1 + q.2 * Complex.I)) μ ∧
        Integrable (dL₂ (q.1 + q.2 * Complex.I)) μ) ∧
      (Measurable (fun q : ℝ × ℝ => VL μ q.1 q.2) ∧ Measurable (fun q : ℝ × ℝ => gL₁ μ q.1 q.2) ∧
        Measurable fun q : ℝ × ℝ => gL₂ μ q.1 q.2) ∧
      (∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R : ℝ, ∫⁻ q, ENNReal.ofReal |VL μ q.1 q.2| ^ p ∂(box R) < ⊤ ∧
        ∫⁻ q, ENNReal.ofReal |gL₁ μ q.1 q.2| ^ p ∂(box R) < ⊤ ∧ ∫⁻ q, ENNReal.ofReal |gL₂ μ q.1 q.2| ^ p ∂(box R) < ⊤) ∧
      (∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
        ∫ q : ℝ × ℝ, VL μ q.1 q.2 * fderiv ℝ g q (1, 0) = -∫ q : ℝ × ℝ, gL₁ μ q.1 q.2 * g q ∧
        ∫ q : ℝ × ℝ, VL μ q.1 q.2 * fderiv ℝ g q (0, 1) = -∫ q : ℝ × ℝ, gL₂ μ q.1 q.2 * g q) ∧
      ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ q : ℝ × ℝ, VL μ q.1 q.2 * lap g q = 2 * π * ∫ p : OnePoint ℂ, p.elim 0 (fun w => g (w.re, w.im)) ∂μ :=
  ⟨fun _ hp hp2 _ _ ha R => grad_line h hp hp2 ha R, fun μ _ => ⟨int_line μ,
    ⟨Grad.unif_log.pot_meas μ, Grad.unif_dL₁.pot_meas μ, Grad.unif_dL₂.pot_meas μ⟩, fun _ hp hp2 R => memLp_line μ hp hp2 R,
    fun _ hg hc => weak_line μ hg hc, fun _ hg hc => lap_line μ hg hc⟩⟩

/-- **Formula (5.2) for Δ ≠ 1.**  Let m_L → m₀ weakly on the cylinder with its two ends, that is on the sphere in the coordinate
e^{iw}.  Then the potentials V_L(θ+iv) and the integrals gC₁, gC₂ of the gradient of the kernel converge in L^p on every set
|v| ≤ R, 1 ≤ p < 2, along all converging translations a_L → a₀.  For every finite measure μ the integrals converge absolutely at
almost every point, and V, gC₁ and gC₂ are locally in L^p.  On the covering plane gC₁ and gC₂ are the weak derivatives of V in θ
and in v, and Δ V = 2πμ in the sense of distributions, where the test function enters through its periodization
`pz g (θ, v) = Σ_k g(θ+2πk, v)` (`pz_coe`) and the two ends do not contribute. -/
theorem eq_5_2_cylinder {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀))) :
    (∀ p : ℝ, 1 ≤ p → p < 2 → ∀ (a : ℕ → ℝ × ℝ) (a₀ : ℝ × ℝ), Tendsto a atTop (𝓝 a₀) → ∀ R : ℝ,
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VC (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        VC m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₁ (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        gC₁ m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₂ (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        gC₂ m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0)) ∧
    ∀ (μ : Measure Cyl) [IsFiniteMeasure μ],
      (∀ᵐ q : Circ × ℝ, Integrable (kerCyl q.1 q.2) μ ∧ Integrable (dC₁ q.1 q.2) μ ∧ Integrable (dC₂ q.1 q.2) μ) ∧
      (Measurable (fun q : Circ × ℝ => VC μ q.1 q.2) ∧ Measurable (fun q : Circ × ℝ => gC₁ μ q.1 q.2) ∧
        Measurable fun q : Circ × ℝ => gC₂ μ q.1 q.2) ∧
      (∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R : ℝ, ∫⁻ q, ENNReal.ofReal |VC μ q.1 q.2| ^ p ∂(boxC R) < ⊤ ∧
        ∫⁻ q, ENNReal.ofReal |gC₁ μ q.1 q.2| ^ p ∂(boxC R) < ⊤ ∧ ∫⁻ q, ENNReal.ofReal |gC₂ μ q.1 q.2| ^ p ∂(boxC R) < ⊤) ∧
      (∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
        ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * fderiv ℝ g q (1, 0) = -∫ q : ℝ × ℝ, gC₁ μ (q.1 : Circ) q.2 * g q ∧
        ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * fderiv ℝ g q (0, 1) = -∫ q : ℝ × ℝ, gC₂ μ (q.1 : Circ) q.2 * g q) ∧
      ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * lap g q = 2 * π * ∫ c : Cyl, Sum.elim (pz g) (fun _ => 0) c ∂μ :=
  ⟨fun _ hp hp2 _ _ ha R => grad_circ h hp hp2 ha R, fun μ _ => ⟨int_circ μ,
    ⟨Grad.unif_kC.pot_meas μ, Grad.unif_dC₁.pot_meas μ, Grad.unif_dC₂.pot_meas μ⟩, fun _ hp hp2 R => memLp_circ μ hp hp2 R,
    fun _ hg hc => weak_circ μ hg hc, fun _ hg hc => (lap_circ μ hg hc).2⟩⟩

namespace Grad

/-- L^p convergence on the cylinder implies L^p convergence on the squares of the covering plane. -/
theorem cover_tendsto {f : ℕ → Circ × ℝ → ℝ} {f₀ : Circ × ℝ → ℝ} (hf : ∀ L, Measurable (f L)) (hf₀ : Measurable f₀) {p R : ℝ}
    {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (h : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L (q.1 + ((a L).1 : Circ), q.2 + (a L).2) -
      f₀ (q.1 + (a₀.1 : Circ), q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L (((q.1 + (a L).1 : ℝ) : Circ), q.2 + (a L).2) -
      f₀ (((q.1 + a₀.1 : ℝ) : Circ), q.2 + a₀.2)| ^ p ∂(box R)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := cover_box R
  have h1 := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞)) h (Or.inr (ENNReal.natCast_ne_top N))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le) fun L => ?_
  have hs : ∀ (b : Circ × ℝ), Measurable fun q : Circ × ℝ => (q.1 + b.1, q.2 + b.2) := fun b =>
    (measurable_fst.add_const _).prodMk (measurable_snd.add_const _)
  exact hN (fun q => ENNReal.ofReal |f L (q.1 + ((a L).1 : Circ), q.2 + (a L).2) - f₀ (q.1 + (a₀.1 : Circ), q.2 + a₀.2)| ^ p)
    (meas_pow (((hf L).comp (hs (((a L).1 : Circ), (a L).2))).sub (hf₀.comp (hs ((a₀.1 : Circ), a₀.2)))))

end Grad

/-- The convergence of (5.2) for Δ ≠ 1 on the squares of the covering plane, where the weak derivatives are taken. -/
theorem grad_cover {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀))) {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2)
    {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VC (m L) ((q.1 + (a L).1 : ℝ) : Circ) (q.2 + (a L).2) -
        VC m₀ ((q.1 + a₀.1 : ℝ) : Circ) (q.2 + a₀.2)| ^ p ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₁ (m L) ((q.1 + (a L).1 : ℝ) : Circ) (q.2 + (a L).2) -
        gC₁ m₀ ((q.1 + a₀.1 : ℝ) : Circ) (q.2 + a₀.2)| ^ p ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₂ (m L) ((q.1 + (a L).1 : ℝ) : Circ) (q.2 + (a L).2) -
        gC₂ m₀ ((q.1 + a₀.1 : ℝ) : Circ) (q.2 + a₀.2)| ^ p ∂(box R)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := grad_circ h hp hp2 ha R
  exact ⟨Grad.cover_tendsto (f := fun L q => VC (m L) q.1 q.2) (f₀ := fun q => VC m₀ q.1 q.2)
      (fun L => Grad.unif_kC.pot_meas _) (Grad.unif_kC.pot_meas _) h1,
    Grad.cover_tendsto (f := fun L q => gC₁ (m L) q.1 q.2) (f₀ := fun q => gC₁ m₀ q.1 q.2)
      (fun L => Grad.unif_dC₁.pot_meas _) (Grad.unif_dC₁.pot_meas _) h2,
    Grad.cover_tendsto (f := fun L q => gC₂ (m L) q.1 q.2) (f₀ := fun q => gC₂ m₀ q.1 q.2)
      (fun L => Grad.unif_dC₂.pot_meas _) (Grad.unif_dC₂.pot_meas _) h3⟩

#print axioms eq_5_2_plane
#print axioms eq_5_2_cylinder
#print axioms grad_cover

end XXZ.AnnalsGibbs.TBA.Lim

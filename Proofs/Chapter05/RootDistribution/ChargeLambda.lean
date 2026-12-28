import Original56.Charge

/-!
The charges in the variable λ = x/2 of the rapidity (10_axisroots.tex:163-165): the logarithmic derivative in x is one half of
the logarithmic derivative in λ, so the limits are X_D(2λ) for the variable λ and X_D(x)/2 for the variable x.

* `logDeriv_shift_double`: ∂_λ log F(2λ - iDt) = 2(∂_x log F)(x - iDt), x = 2λ.
* `charge_isotropic_rapidity`, `charge_easyAxis_rapidity`: with D = j+1, auxiliary spin j/2, j ≥ 1, and N = rL,
  (i/2π)(N⁻¹∂_λ log F_{0D}(2λ - iDt) - ∂_λ log e_0(2λ)) → X_D(2λ) in probability, uniformly on compact sets of real λ ≠ 0
  (Δ = 1), of real λ with sin 2λ ≠ 0 (Δ > 1).  `charge_isotropic`, `charge_easyAxis` are the same statements for x.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Inv Bridge Bridge.Steps
open Axis (lineHeights circHeights)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

/-- ∂_λ log F(2λ - iDt) = 2(∂_x log F)(x - iDt) for x = 2λ. -/
theorem logDeriv_shift_double (F : ℂ → ℂ) (t φ : ℝ) (D : ℕ) (w : ℂ) :
    logDeriv (fun w' : ℂ => F (shiftD t φ D (2 * w'))) w = 2 * logDeriv F (shiftD t φ D (2 * w)) := by
  rw [logDeriv_double fun w' => F (shiftD t φ D w')]
  simp only [logDeriv_apply, shiftD, deriv_comp_add_const]

/-- The passage from x to λ = x/2 in the statement of convergence. -/
theorem halve {F e : ℂ → ℂ} {t : ℝ} {D : ℕ} {N : ℂ} {X δ u : ℝ}
    (h : ‖Complex.I / (2 * π) * (logDeriv F (shiftD t 0 D ((2 * u : ℝ) : ℂ)) / N - logDeriv e ((2 * u : ℝ) : ℂ)) -
      ((X / 2 : ℝ) : ℂ)‖ < δ / 2) :
    ‖Complex.I / (2 * π) * (logDeriv (fun w : ℂ => F (shiftD t 0 D (2 * w))) u / N - logDeriv (fun w : ℂ => e (2 * w)) u) -
      (X : ℂ)‖ < δ := by
  rw [logDeriv_shift_double, logDeriv_double]
  have h1 : ((2 * u : ℝ) : ℂ) = 2 * (u:ℂ) := by push_cast; ring
  rw [h1] at h
  have h2 : Complex.I / (2 * π) * (2 * logDeriv F (shiftD t 0 D (2 * u)) / N - 2 * logDeriv e (2 * u)) - (X:ℂ) =
      2 * (Complex.I / (2 * π) * (logDeriv F (shiftD t 0 D (2 * u)) / N - logDeriv e (2 * u)) - ((X / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h2, norm_mul, Complex.norm_ofNat]
  linarith

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-- **The charges in the rapidity λ = x/2, Δ = 1** (10_axisroots.tex:163-165), D ≥ 2, 0 < ν < 1:
(i/2π)(N⁻¹∂_λ log F_{0D}(2λ - iD) - ∂_λ log e_0(2λ)) → X_D(2λ) in probability, uniformly on compact sets of real λ ≠ 0. -/
theorem charge_isotropic_rapidity (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
    {D : ℕ} (hD : 2 ≤ D) {K : Set ℝ} (hK : IsCompact K) (hKs : ∀ u ∈ K, u ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ u ∈ K,
      fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D (shiftD 1 0 D (2 * u : ℝ)) ≠ 0 ∧
      ‖Complex.I / (2 * π) *
          (logDeriv (fun w : ℂ => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D (shiftD 1 0 D (2 * w))) u /
            (((ends per a g).r * L : ℕ) : ℂ) - logDeriv (fun w : ℂ => edge0 id 1 0 D (2 * w)) u) -
        (lineModel.XAx (holes (l z b) (T z b)) D (2 * u) : ℂ)‖ < δ}) atTop (𝓝 0) := by
  have key := charge_isotropic hF hm hl hT hν hν' hn hz hD (K := (fun u : ℝ => 2 * u) '' K)
    (hK.image (by fun_prop)) (by rintro _ ⟨u, hu, rfl⟩; simpa using hKs u hu) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le) fun L =>
    measure_mono fun i hi hB => hi fun u hu => ?_
  obtain ⟨h1, h2⟩ := hB _ (mem_image_of_mem _ hu)
  exact ⟨h1, halve (e := edge0 id 1 0 D) h2⟩

/-- **The charges in the rapidity λ = x/2, Δ > 1** (10_axisroots.tex:163-165), t = arcosh Δ, D ≥ 2, 0 < ν < 1:
(i/2π)(N⁻¹∂_λ log F_{0D}(2λ - iDt) - ∂_λ log e_0(2λ)) → X_D(2λ) in probability, uniformly on compact sets of real λ with
sin 2λ ≠ 0. -/
theorem charge_easyAxis_rapidity {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
    (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    {D : ℕ} (hD : 2 ≤ D) {K : Set ℝ} (hK : IsCompact K) (hKs : ∀ u ∈ K, Real.sin (2 * u) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ u ∈ K,
      fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D
          (shiftD (Real.arcosh Δ) 0 D (2 * u : ℝ)) ≠ 0 ∧
      ‖Complex.I / (2 * π) *
          (logDeriv (fun w : ℂ => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D
              (shiftD (Real.arcosh Δ) 0 D (2 * w))) u /
            (((ends per a g).r * L : ℕ) : ℂ) - logDeriv (fun w : ℂ => edge0 Complex.sin (Real.arcosh Δ) 0 D (2 * w)) u) -
        ((circleModel Δ hΔ).XAx (holes (l z b) (T z b)) D ((2 * u : ℝ) : Circ) : ℂ)‖ < δ}) atTop (𝓝 0) := by
  have key := charge_easyAxis hF hΔ hm hl hT hν hν' hn hz hD (K := (fun u : ℝ => 2 * u) '' K)
    (hK.image (by fun_prop)) (by rintro _ ⟨u, hu, rfl⟩; exact hKs u hu) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le) fun L =>
    measure_mono fun i hi hB => hi fun u hu => ?_
  obtain ⟨h1, h2⟩ := hB _ (mem_image_of_mem _ hu)
  exact ⟨h1, halve (e := edge0 Complex.sin (Real.arcosh Δ) 0 D) h2⟩

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.charge_isotropic_rapidity
#print axioms XXZ.AnnalsGibbs.TBA.Original.charge_easyAxis_rapidity

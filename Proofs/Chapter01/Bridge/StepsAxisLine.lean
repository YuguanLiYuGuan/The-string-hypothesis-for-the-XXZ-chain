import Bridge.StepsAxisSeg
import AnnalsGibbs.ClaudeTBAWitA
import AnnalsGibbs.ClaudeTBAExam

/-!
Section 5.2 for the finite chains, second part (10_axisroots.tex:143-175), and the first example of the introduction, for Δ = 1
and Δ > 1.

The chains, the sample sequences and the weak limits are those of `StepsAxisSeg.lean`, with 0 < ν ≤ 1/2, so that the field z with
p_z(b,z) = ν - 1/2 is not positive (`z_nonpos`).  l, T solve (4.2)-(4.4), H_j = `holes l T j` and ρ_j = T_j - H_j.

* `target_*`: the measures μ_L converge weakly to the string measure (1.6) along almost every sequence of samples.
* `vertex_*`: the two formulas for the potential of a weak limit on the two sides of an edge (10_axisroots.tex:143-152).
* `jump_*`: (5.13) and the line measures of a weak limit (10_axisroots.tex:153-175).
* `fraction_*`: at b = z = 0 the selected strings of length j contain the fraction 2/((j+1)(j+2)) of the roots
  (01_introduction.tex:114-126).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC lineX mL mC jumpX)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

/-- p_z(b,z) = ν - 1/2 with 0 < ν ≤ 1/2 holds for no positive z (01_statement.tex:126-127). -/
theorem z_nonpos {Δ b z ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) : z ≤ 0 := by
  obtain ⟨y, hy, -, h, -⟩ := Gibbs.Bond.physical_reference b Δ hν hν'
  rw [h z hz]; exact hy

/-- A sequence converges to σ if each subsequence has a convergent subsequence and σ is the only limit of subsequences. -/
theorem tendsto_of_limits {E : Type*} [TopologicalSpace E] {x : ℕ → E} {σ : E}
    (h1 : ∀ χ : ℕ → ℕ, StrictMono χ → ∃ (θ : ℕ → ℕ) (μ : E), StrictMono θ ∧ Tendsto (fun k => x (χ (θ k))) atTop (𝓝 μ))
    (h2 : ∀ (χ : ℕ → ℕ) (μ : E), StrictMono χ → Tendsto (fun k => x (χ k)) atTop (𝓝 μ) → μ = σ) : Tendsto x atTop (𝓝 σ) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨κ, hκ, h3⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨θ, μ, hθ, h4⟩ := h1 _ h3
  obtain rfl := h2 _ μ (h3.comp hθ) h4
  exact ⟨κ ∘ θ, h4⟩

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

/-- The number rm_L of the lifted roots divided by r is the number m_L of the physical roots. -/
theorem count_phys (L : ℕ) : (((ends per a g).r * m L : ℕ) : ℝ) / (ends per a g).r = m L := by
  have h5 : ((ends per a g).r : ℝ) ≠ 0 := by exact_mod_cast (ends per a g).r_pos.ne'
  push_cast; field_simp

/-! ### Δ = 1 -/

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))

include hl hT in
/-- Σ_j j∫ρ_j = ν at the field z with p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2, Δ = 1. -/
theorem rho_sum_isotropic (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b 1) (ν-1/2) z) :
    densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
  have h1 := (field_isotropic hl hT).deriv_z z (z_nonpos hν hν' hz) b
  have h2 := h1.unique (hz.congr_of_eventuallyEq
    (Eventually.of_forall fun y => (pressure_isotropic (hl y) b).symm.trans (press_eq 1 b y)))
  linarith

variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L)

section Limit
variable (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hl hT hF hr hm hν hν' hn hz hφ

/-- **(1.6) along almost every sequence of samples, Δ = 1** (01_statement.tex:131-138, 10_axisroots.tex:169-175).  The string
measure σ = Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1))_*(ρ_j dx) has the mass Σ_j j∫ρ_j = ν and no mass at infinity.  Every subsequence φ
of the lengths has a further one φ∘ψ such that μ_L converges weakly on the sphere to σ along almost every sequence of samples. -/
theorem target_isotropic : ∃ σ : FiniteMeasure (OnePoint ℂ),
    (σ : Measure (OnePoint ℂ)) = Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) ∧
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    (σ : Measure (OnePoint ℂ)).real univ = ν ∧ (σ : Measure (OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      Tendsto (fun k => rootF ((ends per a g).r * φ (ψ k)) (r (φ (ψ k)) (ω k))) atTop (𝓝 σ) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl z b; have hT' := hT z b
  rw [← hs] at hl' hT'
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have hfin := Lim.target_finite (Axis.equilibrium_competitor lineModel hl' hT') 1
    (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt
  obtain ⟨I, hI⟩ := data_isotropic hl hT b z
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := thmA_isotropic hl hT hF hm hν (by linarith) hn (z_nonpos hν hν' hz) hz r hr
  obtain ⟨ψ, hψ, h4⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨⟨_, hfin⟩, rfl, h1, h3, h2, ψ, hψ, h4.mono fun ω h5 =>
    tendsto_of_limits (fun χ hχ => ?_) fun χ (μ : FiniteMeasure (OnePoint ℂ)) hχ hμ => ?_⟩
  · obtain ⟨θ, μ, hθ, h6, -⟩ := exists_weak_isotropic hF hr hn (hφ.comp (hψ.comp hχ)) fun k => ω (χ k)
    exact ⟨θ, μ, hθ, h6⟩
  · obtain ⟨c1, c2, c3⟩ := h5 χ μ hχ hμ
    have h7 := Axis.strings_isotropic (hl z b) (hT z b) (momentum_line hl hT hI) c1
      (c2.trans (rho_sum_isotropic hl hT hν hν' hz).symm) c3
    exact Subtype.ext h7

/-- **The two sides of an edge, Δ = 1** (10_axisroots.tex:143-152): for every weak limit μ of the root measures and its potential
V, at almost every (x,y), |y| < 1, and for all j ≥ 1, V(j-1+y) - V(j+1+y) is equal to I_j(x,y) - I_{j+1}(x,1+y) for y < 0 and to
-I_{j+2}(x,y) - I_{j+1}(x,1-y) for y > 0. -/
theorem vertex_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
          (-1 < p.2 → p.2 < 0 →
            VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
          (0 < p.2 → p.2 < 1 →
            VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2)) := by
  obtain ⟨ψ, hψ, h1⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  exact Axis.vertex_isotropic (hl z b) (hT z b) (momentum_line hl hT hI) c1
    (c2.trans (rho_sum_isotropic hl hT hν hν' hz).symm) c3

/-- **(5.13) and the line measures, Δ = 1** (10_axisroots.tex:153-175).  Let μ be a weak limit of the root measures and μ_k its
restriction to the height k.  Then μ_{j-1} - μ_{j+1} = ½(2CX_{j+1} - X_j - X_{j+2})dx = ρ_j dx for all j ≥ 1,
μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, … for all integers k, and μ has no mass at other heights or at infinity. -/
theorem jump_isotropic :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (∀ j : ℕ, 1 ≤ j → ∀ A, MeasurableSet A →
          (lineX (mL μ) ((j:ℝ) - 1)).real A - (lineX (mL μ) ((j:ℝ) + 1)).real A =
            ∫ x in A, jumpX lineModel (holes (l z b) (T z b)) j x ∧
          ∫ x in A, jumpX lineModel (holes (l z b) (T z b)) j x = ∫ x in A, (T z b j x - holes (l z b) (T z b) j x)) ∧
        (∀ k : ℤ, lineX (mL μ) k = Measure.sum fun i : ℕ => volume.withDensity fun x =>
          ENNReal.ofReal (T z b (k.natAbs + 1 + 2*i) x - holes (l z b) (T z b) (k.natAbs + 1 + 2*i) x)) ∧
        mL μ {p | ∀ k : ℤ, p.2 ≠ k} = 0 ∧ (μ : Measure (OnePoint ℂ)) {OnePoint.infty} = 0 := by
  obtain ⟨I, hI⟩ := data_isotropic hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  exact Axis.axisjump_isotropic (hl z b) (hT z b) (momentum_line hl hT hI) c1
    (c2.trans (rho_sum_isotropic hl hT hν hν' hz).symm) c3
end Limit

include hl hT hF hr hm in
/-- **The fractions of the roots in the strings of length j at Δ = 1 and b = z = 0** (01_introduction.tex:114-122): for the
uniform law on the sectors N = m_L, m_L/L → 1/2, strings with the properties of Theorem A(ii) can be selected, and those of length
j contain the fraction 2/((j+1)(j+2)) of the m_L physical roots in the limit, in probability, for periodic and for open ends. -/
theorem fraction_isotropic (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (1/2))) :
    ∃ S : ∀ L (_ : Sector L (m L)), Asg.Strings (fun j : ℕ => j) ℝ ((ends per a g).r * m L),
      Asg.CoveredBy (gibbsD 1 per a g V 0) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH 1)
        (fun j x => T 0 0 j x - holes (l 0 0) (T 0 0) j x) (Asg.halfR (ends per a g)) (fun L i k => Asg.posR (r L i k)) S ∧
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => gibbsD 1 per a g V 0 L
        {i | ε ≤ |(j:ℝ) * (S L i).num j / m L - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ := data_isotropic hl hT 0 0
  obtain ⟨hZ, -⟩ := example_isotropic (hl 0 0) (hT 0 0)
  have h1 := (field_isotropic hl hT).deriv_z 0 le_rfl 0
  rw [hZ.density] at h1
  have hz : HasDerivAt (pressure 0 1) (1/2 - 1/2) 0 := h1.congr_of_eventuallyEq
    (Eventually.of_forall fun y => ((pressure_isotropic (hl y) 0).symm.trans (press_eq 1 0 y)).symm)
  obtain ⟨S, h2, h3⟩ := Asg.fraction_isotropic hl hT (momentum_line hl hT hI) (ends per a g) (gibbsD 1 per a g V 0) r
    (conj_isotropic hF hr) (num hn _ _) (lim_isotropic hF hr hm hl hT (by norm_num) (by norm_num) hn hz hI)
  refine ⟨S, h2, fun j hj ε hε => (h3 j hj ε hε).congr fun L => ?_⟩
  simp only [count_phys]
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))

include hΔ hl hT in
/-- Σ_j j∫ρ_j = ν at the field z with p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2, Δ > 1. -/
theorem rho_sum_easyAxis (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) :
    densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
  have h1 := (field_easyAxis hΔ hl hT).deriv_z z (z_nonpos hν hν' hz) b
  have h2 := h1.unique (hz.congr_of_eventuallyEq
    (Eventually.of_forall fun y => (pressure_easyAxis hΔ (hl y) b).symm.trans (press_eq Δ b y)))
  linarith

variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L)

section Limit
variable (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hΔ hl hT hF hr hm hν hν' hn hz hφ

/-- **(1.6) along almost every sequence of samples, Δ > 1** (01_statement.tex:131-138, 10_axisroots.tex:169-175), t = arcosh Δ.
The string measure σ = Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1)t)_*(ρ_j dx) has the mass Σ_j j∫ρ_j = ν and no mass at the two ends.
Every subsequence φ of the lengths has a further one φ∘ψ such that μ_L converges weakly to σ, on the cylinder with its two ends,
along almost every sequence of samples. -/
theorem target_easyAxis : ∃ (σ : Measure Cyl) (_ : IsFiniteMeasure σ),
    σ = Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) ∧
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    σ.real univ = ν ∧ (∀ i : Bool, σ {Sum.inr i} = 0) ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ k)) (cyl ∘ r (φ (ψ k)) (ω k)))) atTop (𝓝 (sph σ)) := by
  have hfin := Lim.target_finite (Axis.equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b)) (Real.arcosh Δ)
    (pt := fun x v => (Sum.inl (x, v) : Cyl)) measurable_inl
  obtain ⟨I, hI⟩ := data_easyAxis hΔ hl hT b z
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := thmA_easyAxis hΔ hl hT hF hm hν (by linarith) hn (z_nonpos hν hν' hz) hz r hr
  obtain ⟨ψ, hψ, h4⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨_, hfin, rfl, h1, h3, h2, ψ, hψ, h4.mono fun ω h5 => ?_⟩
  -- a subsequence with a weak limit has the limit σ
  have h6 : ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
      Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
      μ = Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)) := fun χ μ _ hχ hμ => by
    obtain ⟨c1, c2, c3⟩ := h5 χ μ hχ hμ
    exact Axis.strings_easyAxis hΔ (hl z b) (hT z b) (momentum_circle hΔ hl hT hI) c1
      (c2.trans (rho_sum_easyAxis hΔ hl hT hν hν' hz).symm) c3
  refine tendsto_of_limits (fun χ hχ => ?_) fun χ μ' hχ hμ' => ?_
  · obtain ⟨θ, μ, hμ, hθ, h7, -⟩ := exists_weak_easyAxis hF hr hn (hφ.comp (hψ.comp hχ)) fun k => ω (χ k)
    exact ⟨θ, sph μ, hθ, h7⟩
  · obtain ⟨θ, μ, hμ, hθ, h7, -⟩ := exists_weak_easyAxis hF hr hn (hφ.comp (hψ.comp hχ)) fun k => ω (χ k)
    obtain rfl := tendsto_nhds_unique (hμ'.comp hθ.tendsto_atTop) h7
    have h8 := h6 (χ ∘ θ) μ (hχ.comp hθ) h7
    simp only [h8]

/-- **The two sides of an edge, Δ > 1** (10_axisroots.tex:143-152), t = arcosh Δ: for every weak limit μ of the root measures and
its potential V, at almost every (x,y), |y| < t, and for all j ≥ 1, V((j-1)t+y) - V((j+1)t+y) is equal to
I_j(x,y) - I_{j+1}(x,t+y) for y < 0 and to -I_{j+2}(x,y) - I_{j+1}(x,t-y) for y > 0. -/
theorem vertex_easyAxis {I : ℕ → Circ → ℝ → ℝ}
    (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
          (-Real.arcosh Δ < p.2 → p.2 < 0 →
            VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
              I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
          (0 < p.2 → p.2 < Real.arcosh Δ →
            VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
              -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2)) := by
  obtain ⟨ψ, hψ, h1⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  exact Axis.vertex_easyAxis hΔ (hl z b) (hT z b) (momentum_circle hΔ hl hT hI) c1
    (c2.trans (rho_sum_easyAxis hΔ hl hT hν hν' hz).symm) c3

/-- **(5.13) and the line measures, Δ > 1** (10_axisroots.tex:153-175), t = arcosh Δ.  Let μ be a weak limit of the root measures
and μ_k its restriction to the height kt.  Then μ_{j-1} - μ_{j+1} = ½(2CX_{j+1} - X_j - X_{j+2})dx = ρ_j dx for all j ≥ 1,
μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, … for all integers k, and μ has no mass at other heights or at the two ends. -/
theorem jump_easyAxis :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        (∀ j : ℕ, 1 ≤ j → ∀ A, MeasurableSet A →
          (lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ)).real A - (lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ)).real A =
            ∫ x in A, jumpX (circleModel Δ hΔ) (holes (l z b) (T z b)) j x ∧
          ∫ x in A, jumpX (circleModel Δ hΔ) (holes (l z b) (T z b)) j x =
            ∫ x in A, (T z b j x - holes (l z b) (T z b) j x)) ∧
        (∀ k : ℤ, lineX (mC μ) (k * Real.arcosh Δ) = Measure.sum fun i : ℕ => volume.withDensity fun x =>
          ENNReal.ofReal (T z b (k.natAbs + 1 + 2*i) x - holes (l z b) (T z b) (k.natAbs + 1 + 2*i) x)) ∧
        mC μ {p | ∀ k : ℤ, p.2 ≠ k * Real.arcosh Δ} = 0 ∧ ∀ i : Bool, μ {Sum.inr i} = 0 := by
  obtain ⟨I, hI⟩ := data_easyAxis hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  exact Axis.axisjump_easyAxis hΔ (hl z b) (hT z b) (momentum_circle hΔ hl hT hI) c1
    (c2.trans (rho_sum_easyAxis hΔ hl hT hν hν' hz).symm) c3
end Limit

include hΔ hl hT hF hr hm in
/-- **The fractions of the roots in the strings of length j for Δ > 1 and b = z = 0** (01_introduction.tex:114-126), as
`fraction_isotropic`: the limits are the same numbers 2/((j+1)(j+2)). -/
theorem fraction_easyAxis (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (1/2))) :
    ∃ S : ∀ L (_ : Sector L (m L)), Asg.Strings (fun j : ℕ => j) Circ ((ends per a g).r * m L),
      Asg.CoveredBy (gibbsD Δ per a g V 0) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH (Real.arcosh Δ))
        (fun j x => T 0 0 j x - holes (l 0 0) (T 0 0) j x) (Asg.halfC (ends per a g)) (fun L i k => Asg.posC (r L i k)) S ∧
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => gibbsD Δ per a g V 0 L
        {i | ε ≤ |(j:ℝ) * (S L i).num j / m L - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ := data_easyAxis hΔ hl hT 0 0
  obtain ⟨hZ, -⟩ := example_easyAxis hΔ (hl 0 0) (hT 0 0)
  have h1 := (field_easyAxis hΔ hl hT).deriv_z 0 le_rfl 0
  rw [hZ.density] at h1
  have hz : HasDerivAt (pressure 0 Δ) (1/2 - 1/2) 0 := h1.congr_of_eventuallyEq
    (Eventually.of_forall fun y => ((pressure_easyAxis hΔ (hl y) 0).symm.trans (press_eq Δ 0 y)).symm)
  obtain ⟨S, h2, h3⟩ := Asg.fraction_easyAxis hΔ hl hT (momentum_circle hΔ hl hT hI) (ends per a g) (gibbsD Δ per a g V 0) r
    (conj_easyAxis hF hr) (num hn _ _) (lim_easyAxis hF hr hΔ hm hl hT (by norm_num) (by norm_num) hn hz hI)
  refine ⟨S, h2, fun j hj ε hε => (h3 j hj ε hε).congr fun L => ?_⟩
  simp only [count_phys]
end EasyAxis

#print axioms target_isotropic
#print axioms vertex_isotropic
#print axioms jump_isotropic
#print axioms fraction_isotropic
#print axioms target_easyAxis
#print axioms vertex_easyAxis
#print axioms jump_easyAxis
#print axioms fraction_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

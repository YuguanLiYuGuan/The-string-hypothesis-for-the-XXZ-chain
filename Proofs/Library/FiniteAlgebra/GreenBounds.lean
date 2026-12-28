import XXZ.PhaseThreeGreen
import XXZ.PhaseThreeHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 61, lead §6. Bound the Green function by the imaginary part
on S₀. Use only sqrt(3 |Im z|) for the numerical corollary. -/
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace XXZ.Arithmetic

private theorem norm_id (z : ℂ) :
    ‖2*z^2-1‖^2 = (2*‖z‖^2-1)^2 + 8*z.im^2 ∧
    ‖z^2-1‖^2 = (‖z‖^2-1)^2 + 4*z.im^2 := by
  simp only [←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,sq,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im]
  constructor <;> ring

theorem S₀_im {z : ℂ} (hz : z ∈ S₀) : ‖z‖^2-1 ≤ 2*|z.im| := by
  by_cases h : ‖z‖ ≤ 1
  · nlinarith [norm_nonneg z,abs_nonneg z.im]
  have hh := pow_le_pow_left₀ (by positivity) (Or.resolve_left hz h) 2
  rw [(norm_id z).1] at hh
  have ha : 0 ≤ ‖z‖^2-1 := by nlinarith [lt_of_not_ge h]
  have ht : 2*(‖z‖^2-1)^2 ≤ 8*z.im^2 := by
    linarith only [hh,pow_nonneg ha 4,pow_nonneg ha 3]
  nlinarith [sq_abs z.im,abs_nonneg z.im]

theorem green_sq (z : ℂ) : green z ^2 ≤ focal z ^2 - 1 := by
  have h := Real.self_le_sinh_iff.mpr (green_nonneg z)
  have hx := pow_le_pow_left₀ (green_nonneg z) h 2
  have he := Real.cosh_sq_sub_sinh_sq (green z)
  rw [green,Real.cosh_arcosh (focal_ge z)] at he
  unfold green at hx ⊢
  linarith

theorem green_im {z : ℂ} (hz : z ∈ S₀) : green z ^2 ≤ 3*|z.im| := by
  have hh := S₀_im hz
  have ht : ‖z^2-1‖ ≤ 5*|z.im|-(‖z‖^2-1) := by
    have h1 := mul_le_mul_of_nonneg_right hh (abs_nonneg z.im)
    apply le_of_sq_le_sq _ (by linarith [abs_nonneg z.im])
    linarith only [h1,sq_abs z.im,(norm_id z).2,sq_nonneg z.im]
  have he : ‖z^2-1‖=‖z+1‖*‖z-1‖ := by
    rw [←norm_mul,show (z+1)*(z-1)=z^2-1 by ring]
  rw [he] at ht
  have e := parallelogram_law_with_norm ℝ z (1:ℂ)
  rw [norm_one] at e
  refine (green_sq z).trans ?_
  unfold focal
  nlinarith only [e,ht,abs_nonneg z.im]

theorem green_disk (z : ℂ) : green z ≤ ‖z‖ + 1 := by
  have hf : focal z ≤ ‖z‖ + 1 := by
    unfold focal; linarith [norm_sub_le z 1,norm_add_le z 1,norm_one (α := ℂ)]
  nlinarith [focal_ge z,green_sq z,norm_nonneg z]

def greenCap (R : ℝ) (hR : 0 ≤ R) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (R+1) (green z), continuous_const.min green_continuous⟩ (R+1) (by
      intro x y
      rw [Real.dist_eq,abs_le]
      change _ ≤ min (R+1) (green x)-min (R+1) (green y) ∧
        min (R+1) (green x)-min (R+1) (green y) ≤ _
      have h (z : ℂ) := le_min (show 0 ≤ R+1 by linarith) (green_nonneg z)
      constructor <;> linarith [h x,h y,min_le_left (R+1) (green x),min_le_left (R+1) (green y)])

theorem greenCap_eq {R : ℝ} (hr : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    greenCap R hr z = green z := by
  change min (R+1) (green z) = _
  exact min_eq_right ((green_disk z).trans (by linarith))

theorem green_of_limit {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}
    (d : RootLimit P μ) {b : ℝ} (hb : ∀ᶠ n in atTop, b ≤ rootAvg (P n) green) :
    ∃ (R : ℝ) (hr : 0 ≤ R), b ≤ ∫ z, greenCap R hr z ∂(μ : Measure ℂ) := by
  obtain ⟨R,hR,hu⟩ := d.radiusBound
  refine ⟨R,hR.le,ge_of_tendsto (d.integrals (greenCap R hR.le)) ?_⟩
  filter_upwards [hb] with n hn
  have e : (polyC (P n)).roots.map (fun z => greenCap R hR.le (z/2)) =
      (polyC (P n)).roots.map (fun z => green (z/2)) :=
    Multiset.map_congr rfl (fun z hz => greenCap_eq _ _ (hu n z hz))
  rwa [e]


open scoped ENNReal NNReal
-- Local copy of the compactness argument from ArithmeticCompact.
private theorem disk_subsequence {μ : ℕ → ProbabilityMeasure ℂ} {R : ℝ}
    (hr : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ R) :
    ∃ ν : ProbabilityMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let K := Metric.closedBall (0 : ℂ) R
  have hK := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ => K) (u := fun _ => (0 : ℝ≥0)) tendsto_const_nhds
    (fun _ => isCompact_closedBall _ _) (Or.inl inferInstance)
  have hmem (n : ℕ) : μ n ∈ {ρ : ProbabilityMeasure ℂ | ∀ _ : ℕ, ρ Kᶜ ≤ 0} := by
    intro _
    apply le_of_eq
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    have hae : ∀ᵐ z ∂(μ n : Measure ℂ), z ∈ K :=
      (hr n).mono (fun z hz => by simpa [K, Metric.mem_closedBall] using hz)
    exact ae_iff.mp hae
  obtain ⟨ν, _, φ, hφ, ht⟩ := hK.tendsto_subseq hmem
  exact ⟨ν, φ, hφ, ht⟩


theorem eventually_open_of_disk {μ : ℕ → ProbabilityMeasure ℂ} {R c : ℝ} (hc : 0 ≤ c)
    {G : Set ℂ} (ho : IsOpen G)
    (hr : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ R)
    (h : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ ν : ProbabilityMeasure ℂ,
      Tendsto (μ ∘ j) atTop (𝓝 ν) → c < (ν : Measure ℂ).real G) :
    ∀ᶠ n in atTop, c ≤ (μ n : Measure ℂ).real G := by
  by_contra hneg
  have hbad (k : ℕ) : ∃ n, k ≤ n ∧ (μ n : Measure ℂ).real G < c := by
    by_contra! hgood
    exact hneg (eventually_atTop.2 ⟨k,hgood⟩)
  choose j hge hj using hbad
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨ν,φ,hφ,hw⟩ := disk_subsequence (μ := μ ∘ j) (fun k => hr (j k))
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho
  have he : ∀ᶠ n in atTop, ((μ ∘ j) (φ n) : Measure ℂ) G ≤ ENNReal.ofReal c := by
    filter_upwards with n
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hj (φ n)).le
  have hh := hl.trans (liminf_le_liminf he)
  rw [liminf_const] at hh
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hc] at hn
  exact not_lt_of_ge hn (h (j ∘ φ) (hjt.comp hφ.tendsto_atTop) ν hw)

theorem green_mass {R a ε b : ℝ} (hR : 0 ≤ R) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ S₀) (ha : 0 ≤ a) (he : 3*ε ≤ a^2)
    (hl : b ≤ ∫ z, greenCap R hR z ∂μ) :
    b ≤ a + 3 * μ.real {z | ε < |z.im|} := by
  let E := {z : ℂ | ε < |z.im|}
  have hm : MeasurableSet E := (isOpen_lt continuous_const Complex.continuous_im.abs).measurableSet
  have hi : Integrable (E.indicator (fun _ => (3:ℝ))) μ := (integrable_const _).indicator hm
  have hle : (greenCap R hR : ℂ → ℝ) ≤ᵐ[μ] (fun z => a + E.indicator (fun _ => (3:ℝ)) z) := by
    filter_upwards [hs] with z hz
    refine (min_le_right (R+1) (green z)).trans ?_
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE]
      have hb : radius ≤ 2 := by
        unfold radius
        have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
        rw [Real.sqrt_le_iff];constructor <;> linarith
      linarith only [green_disk z,norm_le_radius hz,hb,ha]
    · rw [Set.indicator_of_notMem hE,add_zero]
      have hj : |z.im| ≤ ε := le_of_not_gt hE
      nlinarith only [green_im hz,hj,ha,he]
  have ub := hl.trans (integral_mono_ae ((greenCap R hR).integrable μ)
    ((integrable_const _).add hi) hle)
  simp only [Pi.add_apply] at ub
  rw [integral_add (integrable_const a) hi,integral_const,integral_indicator_const _ hm,
    probReal_univ,one_smul,smul_eq_mul,mul_comm] at ub
  exact ub

theorem off_axis_explicit (hr : RadiusBound) (hs : ExteriorSupport) :
    ∀ᶠ k in atTop,
      0.00000000008 ≤ (jointLaw k : Measure ℂ).real {z | 0.000000000000000000001 < |z.im|} := by
  refine eventually_open_of_disk (by norm_num) (isOpen_lt continuous_const Complex.continuous_im.abs)
    (R:=coarseRadius) (of_radius hr).ae_bound ?_
  intro j hj μ hw
  have ht : Tendsto (fun k => j k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (j k) 2) hj
  have d := (limit_of_radius hr hj hw).rootLimit
  obtain ⟨R,hR,hg⟩ := green_of_limit d (ht.eventually joint_green)
  have hu := green_mass (ε:=0.000000000000000000001) (a:=0.00000000006)
    hR (hs j hj μ hw) (by norm_num) (by norm_num) hg
  linarith

end XXZ.Arithmetic

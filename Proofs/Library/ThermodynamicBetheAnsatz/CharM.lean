import AnnalsGibbs.ClaudeTBAChars
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
Finite measures on X × ℝ, X the line or the circle, are determined by the integrals of
c_k(x) e^{iqv}: these functions span a star algebra that separates points.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Chars
variable (Γ : Chars X μ)

/-- The function c_k(x) e^{iqv} on X × ℝ. -/
def wave (k : Γ.ι) (q : ℝ) (p : X × ℝ) : ℂ := Γ.c k p.1 * Complex.exp (q * p.2 * Complex.I)

theorem continuous_wave (k : Γ.ι) (q : ℝ) : Continuous (Γ.wave k q) := by
  have := Γ.cont k
  unfold wave
  fun_prop

theorem norm_wave (k : Γ.ι) (q : ℝ) (p : X × ℝ) : ‖Γ.wave k q p‖ = 1 := by
  unfold wave
  rw [norm_mul, Γ.norm, one_mul, show (q * p.2 * Complex.I : ℂ) = ((q * p.2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The bundled function. -/
def waveB (k : Γ.ι) (q : ℝ) : (X × ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Γ.wave k q) (Γ.continuous_wave k q) 1
    fun p => (Γ.norm_wave k q p).le

theorem waveB_apply (k : Γ.ι) (q : ℝ) (p : X × ℝ) : Γ.waveB k q p = Γ.wave k q p := rfl

theorem waveB_mul (k l : Γ.ι) (q r : ℝ) : Γ.waveB k q * Γ.waveB l r = Γ.waveB (k+l) (q+r) := by
  ext p
  rw [mul_apply, waveB_apply, waveB_apply, waveB_apply]
  unfold wave
  rw [Γ.mul, show ((q + r : ℝ) : ℂ) * p.2 * Complex.I = q * p.2 * Complex.I + r * p.2 * Complex.I by
    push_cast; ring, Complex.exp_add]
  ring

theorem waveB_star (k : Γ.ι) (q : ℝ) : star (Γ.waveB k q) = Γ.waveB (-k) (-q) := by
  ext p
  change (starRingEnd ℂ) (Γ.wave k q p) = Γ.wave (-k) (-q) p
  unfold wave
  rw [Γ.c_neg, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem waveB_one : Γ.waveB 0 0 = 1 := by
  ext p
  change Γ.wave 0 0 p = 1
  unfold wave
  rw [Γ.c_zero]; simp

/-- The span of the functions c_k(x) e^{iqv}. -/
def waves : StarSubalgebra ℂ ((X × ℝ) →ᵇ ℂ) where
  carrier := (Submodule.span ℂ (range fun r : Γ.ι × ℝ => Γ.waveB r.1 r.2) : Set ((X × ℝ) →ᵇ ℂ))
  mul_mem' := by
    intro f g hf hg
    have h := Submodule.mul_mem_mul hf hg
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨r', rfl⟩, rfl⟩
    exact ⟨(r.1 + r'.1, r.2 + r'.2), (Γ.waveB_mul _ _ _ _).symm⟩
  add_mem' := fun hf hg => Submodule.add_mem _ hf hg
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 0), Γ.waveB_one⟩)
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨r, rfl⟩ := hf
      exact Submodule.subset_span ⟨(-r.1, -r.2), (Γ.waveB_star _ _).symm⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg => rw [star_add]; exact Submodule.add_mem _ hf hg
    | smul c f _ hf => rw [star_smul]; exact Submodule.smul_mem _ _ hf

theorem waveB_mem (k : Γ.ι) (q : ℝ) : Γ.waveB k q ∈ Γ.waves :=
  Submodule.subset_span ⟨(k, q), rfl⟩

theorem exists_wave_ne {p p' : X × ℝ} (h : p ≠ p') : ∃ k q, Γ.wave k q p ≠ Γ.wave k q p' := by
  by_contra hne
  push Not at hne
  refine h (Prod.ext (Γ.pts _ _ fun k => ?_) ?_)
  · have := hne k 0
    simpa [wave] using this
  · have h1 : ∀ q : ℝ, Complex.exp (q * p.2 * Complex.I) = Complex.exp (q * p'.2 * Complex.I) :=
      fun q => by
        have := hne 0 q
        simpa [wave, Γ.c_zero] using this
    exact lineChars.pts p.2 p'.2 h1

theorem waves_sep : (Γ.waves.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro p p' h
  obtain ⟨k, q, hq⟩ := Γ.exists_wave_ne h
  use Γ.waveB k q
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
  exact ⟨⟨Γ.waveB k q, Γ.waveB_mem k q, rfl⟩, hq⟩

/-- Finite measures on X × ℝ with the same integrals of c_k(x) e^{iqv} are equal. -/
theorem ext_measure [PolishSpace X] {m m' : Measure (X × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ k q, ∫ p, Γ.wave k q p ∂m = ∫ p, Γ.wave k q p ∂m') : m = m' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℂ) Γ.waves_sep fun g hg => ?_
  change g ∈ Submodule.span ℂ (range fun r : Γ.ι × ℝ => Γ.waveB r.1 r.2) at hg
  induction hg using Submodule.span_induction with
  | mem f hf => obtain ⟨r, rfl⟩ := hf; exact h r.1 r.2
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [add_apply]
    rw [integral_add (f.integrable m) (g.integrable m), integral_add (f.integrable m') (g.integrable m'),
      hf, hg]
  | smul c f _ hf =>
    simp only [smul_apply]
    rw [integral_smul, integral_smul, hf]

end Chars

instance : PolishSpace Circ := inferInstance

#print axioms Chars.ext_measure
end XXZ.AnnalsGibbs.TBA.Axis
end

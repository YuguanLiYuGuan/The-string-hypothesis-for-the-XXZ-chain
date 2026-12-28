import ReadDet
import AnnalsGibbs.ClaudeTBACheckE
import StringsIX.GridIXWeak

/-!
Theorem 6.3(3), occupied positions. Reindex the centre test of Theorem 1.2(2)
on each sample. The map to centres is injective only after fixing the type.
In particular, a terminal pair can still use the same real position.
Uses Mathlib v4.36.0 (Apache 2.0), MeasureTheory/Integral/Bochner/SumMeasure.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology
set_option autoImplicit false

variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}
  {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ} {A : ∀ n, Ω n → ι → Set ℝ}
  {h : ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)} {j : ι}

omit [∀ n, MeasurableSpace (Ω n)] in
theorem occupiedBy_finite (S : ∀ n ω, Choice u (m n ω)) (j : ι) (n : ℕ) (ω : Ω n) :
    (occupiedBy S j n ω).Finite := by
  refine (finite_range (S n ω).cen).subset ?_
  rintro _ ⟨s, -, rfl⟩
  exact mem_range_self _

theorem DeterministicStrings.occupied_subset (H : DeterministicStrings R P e w u θ ρ A h S)
    (j : ι) (n : ℕ) (ω : Ω n) : occupiedBy S j n ω ⊆ R.centres e ∩ A n ω j := by
  rintro _ ⟨s, rfl, rfl⟩
  exact ⟨(H.precision n ω s).1, (H.precision n ω s).2.1⟩

open Classical in
theorem DeterministicStrings.occupied_integral (H : DeterministicStrings R P e w u θ ρ A h S)
    (j : ι) (n : ℕ) (ω : Ω n) (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N) :
    (∫ x, g x ∂(counting (occupiedBy S j n ω) N : Measure ℝ)) =
      (∑ s, if (S n ω).typ s = j then g ((S n ω).cen s) else 0) / N := by
  let I := Finset.univ.filter (fun s => (S n ω).typ s = j)
  let U := I.image (S n ω).cen
  have hU : (U : Set ℝ) = occupiedBy S j n ω := by
    ext x
    simp [U, I, occupiedBy]
  have hinj : InjOn (S n ω).cen I := by
    intro s hs t ht hst
    exact H.distinct n ω s t ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) hst
  have hf := occupiedBy_finite S j n ω
  let μ := (counting (occupiedBy S j n ω) N : Measure ℝ)
  have he : μ.restrict U = μ := by
    rw [hU]
    exact Measure.restrict_eq_self_of_ae_mem (counting_ae hf _)
  calc
    _ = ∫ x in U, g x ∂μ := by rw [he]
    _ = ∑ x ∈ U, g x / N := by
      rw [setIntegral_finset U IntegrableOn.finset]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ∈ occupiedBy S j n ω := hU ▸ (show x ∈ (U : Set ℝ) from hx)
      have hμ : μ.real {x} = 1 / N := by
        change (counting (occupiedBy S j n ω) N {x} : ℝ) = _
        rw [counting_apply hf hN, inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx'),
          ncard_singleton, Nat.cast_one]
      rw [hμ, smul_eq_mul, one_div, div_eq_inv_mul]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_image hinj, Finset.sum_filter]

/-- The same occupied set in the two normalizations, on the whole centre domain.
The tests here are restrictions of continuous functions on the full line or circle. -/
theorem DeterministicStrings.occupied_tests (H : DeterministicStrings R P e w u θ ρ A h S)
    (hj : 1 ≤ u j) (g : ℝ → ℝ) (hg : Continuous g) (hb : ∃ C, ∀ x, |g x| ≤ C)
    (hp : ∀ x, g (x + R.p.re) = g x) :
    Tendsto (fun p : Sigma Ω => ∫ x, g x ∂(counting (occupiedBy S j p.1 p.2)
      ((e.r * (p.1+2) : ℕ) : ℝ) : Measure ℝ)) (Raw.likely P)
      (𝓝 (∫ x in R.centres e, g x * ρ j x)) ∧
    Tendsto (fun p : Sigma Ω => ∫ x, g x ∂(counting (occupiedBy S j p.1 p.2)
      ((p.1+2 : ℕ) : ℝ) : Measure ℝ)) (Raw.likely P)
      (𝓝 (e.r * ∫ x in R.centres e, g x * ρ j x)) := by
  classical
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  have hl := Raw.tendsto_likely P
    (X := fun n ω => (∑ s, if (S n ω).typ s = j then g ((S n ω).cen s) else 0) / (n+2 : ℕ))
    (H.cover.cen j hj g hg hb hp)
  refine ⟨?_, hl.congr fun p => (H.occupied_integral _ _ _ _ (by positivity)).symm⟩
  have hrL := hl.div_const (e.r : ℝ)
  rw [mul_div_cancel_left₀ _ hr.ne'] at hrL
  refine hrL.congr fun p => ?_
  rw [H.occupied_integral j p.1 p.2 g (by rw [Nat.cast_mul]; positivity),
    Nat.cast_mul, div_div, mul_comm]

#print axioms occupiedBy_finite
#print axioms DeterministicStrings.occupied_subset
#print axioms DeterministicStrings.occupied_integral
#print axioms DeterministicStrings.occupied_tests
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end

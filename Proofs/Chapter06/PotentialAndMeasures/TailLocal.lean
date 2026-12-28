import AFQPositions
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Theorem 6.3(3). Extend local counts to a finite union of regular closed
intervals by inclusion and exclusion. The counting measure of available
positions is always restricted to the physical centres, including on the circle.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology ENNReal
set_option autoImplicit false

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ}

/-- For each tolerance, outside one compact subset of the regular region,
only finitely many available positions remain, of small total mass per rL.
The compact subset is deterministic. -/
def EndpointTight (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry)
    (A : ∀ n, Ω n → Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ K ⊆ R.inner e ∧
    ∀ᶠ p : Sigma Ω in Raw.likely P, ((A p.1 p.2 ∩ R.centres e) \ K).Finite ∧
      (((A p.1 p.2 ∩ R.centres e) \ K).ncard : ℝ) / ((e.r * (p.1+2) : ℕ) : ℝ) ≤ ε

/-- The full set of physical available positions, normalized by rL. -/
def availableMeasure (R : Regime) (e : Bdry) (A : ∀ n, Ω n → Set ℝ) (p : Sigma Ω) :=
  counting (A p.1 p.2 ∩ R.centres e) ((e.r * (p.1+2) : ℕ) : ℝ)

/-- The target finite measure on the whole physical centre domain. -/
def availableLimit (R : Regime) (e : Bdry) (T : ℝ → ℝ)
    (hi : IntegrableOn T (R.centres e)) (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) :
    FiniteMeasure ℝ :=
  ⟨(volume.restrict (R.centres e)).withDensity (fun x => ENNReal.ofReal (T x)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr
      ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hp).mpr hi)⟩

theorem availableLimit_apply (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) {S : Set ℝ} (hs : MeasurableSet S) :
    (availableLimit R e T hi hp : Measure ℝ).real S = ∫ x in S ∩ R.centres e, T x := by
  change ((volume.restrict (R.centres e)).withDensity (fun x => ENNReal.ofReal (T x))).real S = _
  rw [measureReal_def, withDensity_apply _ hs, ← Measure.restrict_restrict hs]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp)
    hi.aestronglyMeasurable.restrict).symm

theorem availableLimit_integral (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) (g : ℝ → ℝ) :
    (∫ x, g x ∂(availableLimit R e T hi hp : Measure ℝ)) =
    ∫ x in R.centres e, g x * T x := by
  change (∫ x, g x ∂(volume.restrict (R.centres e)).withDensity
    (fun x => ENNReal.ofReal (T x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

namespace Available
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {S U : Set ℝ}

def LocalCount (P : ∀ n, Measure (Ω n)) (e : Bdry) (A : ∀ n, Ω n → Set ℝ)
    (ν : Measure ℝ) (S : Set ℝ) : Prop :=
  (∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ S).Finite) ∧
  Tendsto (fun p : Sigma Ω => ((A p.1 p.2 ∩ S).ncard : ℝ) / ((e.r * (p.1+2) : ℕ) : ℝ))
    (Raw.likely P) (𝓝 (ν.real S))

theorem LocalCount.union (hS : LocalCount P e A ν S) (hU : LocalCount P e A ν U)
    (hI : LocalCount P e A ν (S ∩ U)) (hm : MeasurableSet S) :
    LocalCount P e A ν (S ∪ U) := by
  constructor
  · filter_upwards [hS.1, hU.1] with p hs hu
    rw [inter_union_distrib_left]
    exact hs.union hu
  have he := measureReal_union_add_inter' (μ := ν) (t := U) hm
  rw [show ν.real (S ∪ U) = ν.real S + ν.real U - ν.real (S ∩ U) by linarith]
  apply ((hS.2.add hU.2).sub hI.2).congr'
  filter_upwards [hS.1, hU.1] with p hs hu
  have h := ncard_union_add_ncard_inter _ _ hs hu
  rw [← inter_union_distrib_left, show A p.1 p.2 ∩ S ∩ (A p.1 p.2 ∩ U) =
    A p.1 p.2 ∩ (S ∩ U) by ext; simp; tauto] at h
  rw [← add_div, ← sub_div]
  congr 1
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast h.symm

theorem intervals (h : HasDensity R P e A T) (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ) (hk : ∀ i ∈ I, Icc (a i) (b i) ⊆ R.inner e) :
    LocalCount P e A (availableLimit R e T hi hp : Measure ℝ) (⋃ i ∈ I, Icc (a i) (b i)) := by
  classical
  induction I using Finset.induction_on generalizing a b with
  | empty =>
    simp only [LocalCount, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, inter_empty,
      finite_empty, ncard_empty, Nat.cast_zero, zero_div, measureReal_empty]
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_const_nhds⟩
  | @insert i I _ ih =>
    have h₁ := hk i (Finset.mem_insert_self i I)
    have h₂ : ∀ j ∈ I, Icc (a j) (b j) ⊆ R.inner e :=
      fun j hj => hk j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert]
    apply LocalCount.union _ (ih a b h₂) _ measurableSet_Icc
    · refine ⟨?_, ?_⟩
      · rcases le_or_gt (a i) (b i) with hab | hab
        · exact h.finite hab h₁
        · simp [Icc_eq_empty_of_lt hab]
      · have hc : Icc (a i) (b i) ⊆ R.centres e := fun _ hx => (h₁ hx).1
        rw [availableLimit_apply hi hp measurableSet_Icc, inter_eq_self_of_subset_left hc,
          ← setIntegral_congr_set Ioc_ae_eq_Icc]
        exact h.subcount h₁ le_rfl
    · simp only [inter_iUnion, Icc_inter_Icc]
      apply ih (fun j => max (a i) (a j)) (fun j => min (b i) (b j))
      intro j _
      exact (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)).trans h₁

/-- Cover a compact subset by regular intervals, keeping control both before
and after intersection with the closed half-line used in the distribution function. -/
theorem cover (h : HasDensity R P e A T) (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) (ho : IsOpen (R.inner e))
    {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ R.inner e)
    (J : Set ℝ) (hj : ∀ a b, ∃ c d, J ∩ Icc a b = Icc c d) :
    ∃ S : Set ℝ, K ⊆ S ∧ S ⊆ R.inner e ∧ MeasurableSet S ∧
      LocalCount P e A (availableLimit R e T hi hp : Measure ℝ) S ∧
      LocalCount P e A (availableLimit R e T hi hp : Measure ℝ) (J ∩ S) := by
  have hx : ∀ x : K, ∃ a b, Icc a b ∈ 𝓝 (x : ℝ) ∧ Icc a b ⊆ R.inner e := by
    intro x
    obtain ⟨a,b,_,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds (hk x.2))
    exact ⟨a,b,hn,hs⟩
  choose a b hn hs using hx
  obtain ⟨I, hI⟩ := hc.elim_nhds_subcover' (fun x h => Icc (a ⟨x,h⟩) (b ⟨x,h⟩)) (fun x h => hn ⟨x,h⟩)
  refine ⟨⋃ i ∈ I, Icc (a i) (b i), hI, iUnion₂_subset fun i _ => hs i,
    I.finite_toSet.measurableSet_biUnion (fun i _ => measurableSet_Icc),
    intervals h hi hp I a b (fun i _ => hs i), ?_⟩
  choose c d he using fun i => hj (a i) (b i)
  simp only [inter_iUnion, he]
  apply intervals h hi hp
  intro i _
  rw [← he]
  exact inter_subset_right.trans (hs i)

end Available
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end

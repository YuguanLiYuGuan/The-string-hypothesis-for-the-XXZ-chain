import Mathlib
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace XXZ
open Polynomial PrimeSpectrum Set Topology
open scoped Polynomial

private noncomputable def linePoint (d : ℂ) : PrimeSpectrum ℂ[X] :=
  ⟨RingHom.ker (Polynomial.evalRingHom d), RingHom.ker_isPrime _⟩

private noncomputable def coordinate {ι : Type*} (c : ι) : ℂ[X] →+* MvPolynomial ι ℂ :=
  (Polynomial.aeval (MvPolynomial.X c : MvPolynomial ι ℂ)).toRingHom

private theorem coordinate_finitePresentation {ι : Type*} [Fintype ι] (c : ι) :
    (coordinate c).FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType (Polynomial.C : ℂ →+* ℂ[X])
  · have e : (coordinate c).comp Polynomial.C = algebraMap ℂ (MvPolynomial ι ℂ) := by
      ext x
      simp [coordinate]
    rw [e]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  · apply RingHom.FiniteType.of_finitePresentation
    exact (RingHom.finitePresentation_algebraMap (A := ℂ) (B := ℂ[X])).mpr inferInstance

private theorem point_coordinate {ι : Type*} (c : ι) (x : ι → ℂ) :
    comap (coordinate c) (MvPolynomial.pointToPoint x) = linePoint (x c) := by
  have h : (MvPolynomial.eval x).comp (coordinate c) = Polynomial.evalRingHom (x c) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [coordinate]
    · simp [coordinate]
  apply PrimeSpectrum.ext
  ext p
  change (coordinate c) p ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ p.eval (x c) = 0
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  change ((MvPolynomial.eval x).comp (coordinate c)) p = 0 ↔ _
  rw [h]
  rfl

private theorem linePoint_injective : Function.Injective linePoint := by
  intro a b h
  have ha : X - C a ∈ (linePoint a).asIdeal := by
    change (X-C a).eval a = 0
    simp
  rw [h] at ha
  change (X-C a).eval b = 0 at ha
  simpa using (sub_eq_zero.mp (by simpa using ha : b-a=0)).symm

private theorem point_in_projection {ι : Type*} [Fintype ι] (c : ι)
    (F : Finset (MvPolynomial ι ℂ)) (d : ℂ) :
    linePoint d ∈ comap (coordinate c) '' PrimeSpectrum.zeroLocus (F : Set _) ↔
    ∃ x : ι → ℂ, x c = d ∧ ∀ p ∈ F, MvPolynomial.eval x p = 0 := by
  constructor
  · rintro ⟨P,hP,hc⟩
    obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    obtain ⟨x,hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hJ
    let Q : PrimeSpectrum (MvPolynomial ι ℂ) := MvPolynomial.pointToPoint x
    have hPQ : P.asIdeal ≤ Q.asIdeal := by simpa [Q,MvPolynomial.pointToPoint,←hx] using hle
    have hmax : (linePoint d).asIdeal.IsMaximal := by
      exact RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom d) (fun y => ⟨C y, by simp⟩)
    have he : linePoint d = comap (coordinate c) Q := by
      apply PrimeSpectrum.ext
      apply hmax.eq_of_le (comap (coordinate c) Q).isPrime.ne_top
      rw [← hc]
      exact Ideal.comap_mono hPQ
    refine ⟨x, linePoint_injective ((point_coordinate c x).symm.trans he.symm), ?_⟩
    intro p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp (hPQ (hP hp))
  · rintro ⟨x,rfl,hx⟩
    refine ⟨MvPolynomial.pointToPoint x, ?_, point_coordinate c x⟩
    intro p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp)

private theorem line_basic {C : PrimeSpectrum.BasicConstructibleSetData ℂ[X]} {d : ℂ} :
    linePoint d ∈ C.toSet ↔ (∀ i, (C.g i).eval d = 0) ∧ C.f.eval d ≠ 0 := by
  simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_diff, mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff]
  rfl

private theorem choose_real_nonroot {p : ℂ[X]} (hp : p ≠ 0) : ∃ d : ℝ, p.eval (d : ℂ) ≠ 0 := by
  by_contra! hn
  apply (Set.infinite_range_of_injective Complex.ofReal_injective)
  exact (Polynomial.finite_setOf_isRoot hp).subset (by
    rintro _ ⟨d,rfl⟩
    exact hn d)

/-- A complex coordinate projection of a polynomial zero set which misses the real line
is finite. Chevalley makes the image constructible; the Nullstellensatz supplies complex
points in nonempty fibers above closed points. -/
theorem finite_projection_of_no_real {ι : Type*} [Fintype ι] (c : ι)
    (F : Finset (MvPolynomial ι ℂ)) (h : ∀ (d : ℝ) (x : ι → ℂ), x c = (d : ℂ) →
      ¬ ∀ p ∈ F, MvPolynomial.eval x p = 0) :
    {d : ℂ | ∃ x : ι → ℂ, x c = d ∧ ∀ p ∈ F, MvPolynomial.eval x p = 0}.Finite := by
  classical
  have hZ : IsConstructible (PrimeSpectrum.zeroLocus (F : Set (MvPolynomial ι ℂ))) := by
    rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl F.finite_toSet).isConstructible (isClosed_zeroLocus _).isOpen_compl
  obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.mpr
    (isConstructible_comap_image (coordinate_finitePresentation c) hZ)
  have eqv (d : ℂ) : (∃ C ∈ S, linePoint d ∈ C.toSet) ↔
      ∃ x : ι → ℂ, x c = d ∧ ∀ p ∈ F, MvPolynomial.eval x p = 0 := by
    rw [← point_in_projection, ← hS, ConstructibleSetData.toSet]
    simp
  have each (C : BasicConstructibleSetData ℂ[X]) (hC : C ∈ S) :
      {d : ℂ | linePoint d ∈ C.toSet}.Finite := by
    by_cases hg : ∃ i, C.g i ≠ 0
    · obtain ⟨i,hi⟩ := hg
      exact (Polynomial.finite_setOf_isRoot hi).subset (fun d hd => (line_basic.mp hd).1 i)
    · push_neg at hg
      by_cases hf : C.f = 0
      · apply Set.finite_empty.subset
        intro d hd
        exact (line_basic.mp hd).2 (by simp [hf])
      · obtain ⟨d,hd⟩ := choose_real_nonroot hf
        obtain ⟨x,hx,hp⟩ := (eqv (d:ℂ)).mp ⟨C,hC,line_basic.mpr ⟨by simp [hg],hd⟩⟩
        exact False.elim (h d x hx hp)
  apply (S.finite_toSet.biUnion each).subset
  intro d hd
  obtain ⟨C,hC,hm⟩ := (eqv d).mpr hd
  exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hC,hm⟩⟩

end XXZ

import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra


/-! Finite generation for the map in finite.tex §Degree. We use
Mathlib's Nullstellensatz and its graded decomposition by a weight.
No Hilbert identity or freeness assumption is needed for this part. -/
noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37.WeightedMap

variable {σ ι : Type*} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ ℂ

/- A finite cutoff on the weights above which every homogeneous polynomial
is in the ideal. We keep it existential, with no effective degree claim. -/
omit [Fintype ι] in
theorem cutoff (w : σ → ℕ) (q : ι → A)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∀ p : A, IsWeightedHomogeneous w p k →
      p ∈ Ideal.span (Set.range q) := by
  classical
  let I := Ideal.span (Set.range q)
  have hx (i : σ) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x he
    unfold I at he
    rw [zeroLocus_span] at he
    have he0 := hv x (fun j => by
      simpa only [aeval_eq_eval] using he (q j) (Set.mem_range_self j))
    rw [aeval_X, he0]
    rfl
  have hx' (i : σ) : ∃ m : ℕ, (X i : A) ^ m ∈ I := hx i
  choose m hm using hx'
  refine ⟨(∑ i, m i * w i) + 1, ?_⟩
  intro k hk p hp
  rw [← hp.weightedHomogeneousComponent_same, weightedHomogeneousComponent_apply]
  apply Ideal.sum_mem
  intro d hd
  have he := (Finset.mem_filter.mp hd).2
  have hbig : ∃ i, m i ≤ d i := by
    by_contra! h
    have hle : (weight w d) ≤ ∑ i, m i * w i := by
      rw [weight_eq_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (h i).le
    omega
  obtain ⟨i,hi⟩ := hbig
  have hle : Finsupp.single i (m i) ≤ d := Finsupp.single_le_iff.mpr hi
  have heq := monomial_add_single (s := d - Finsupp.single i (m i)) (n := i)
    (e := m i) (a := p.coeff d)
  rw [tsub_add_cancel_of_le hle] at heq
  rw [heq]
  exact Ideal.mul_mem_left _ _ (hm i)

omit [Fintype σ] in
theorem sumThrough (w : σ → ℕ) (p : A) (m : ℕ)
    (h : ∀ i, m < i → weightedHomogeneousComponent w i p = 0) :
    (∑ j ∈ Finset.range (m+1), weightedHomogeneousComponent w j p) = p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum]
  by_cases hl : weight w d ≤ m
  · rw [Finset.sum_eq_single_of_mem (weight w d) (Finset.mem_range.mpr (by omega))]
    · rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_weightedHomogeneousComponent, ite_eq_right hi.symm]
  · have hz := congrArg (fun q : A => q.coeff d) (h (weight w d) (by omega))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at hz
    simp [coeff_weightedHomogeneousComponent,hz]

theorem finite (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (f : ι → A) (hb : ∀ i k, d i < k → weightedHomogeneousComponent w k (f i) = 0)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (weightedHomogeneousComponent w (d i) (f i)) = 0) →
      x = 0) :
    Module.Finite (Algebra.adjoin ℂ (Set.range f)) (A) := by
  classical
  let S := Algebra.adjoin ℂ (Set.range f)
  let q := fun i => weightedHomogeneousComponent w (d i) (f i)
  have hq (i) : IsWeightedHomogeneous w (q i) (d i) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  obtain ⟨N,hN⟩ := cutoff w q hv
  let B := N + ∑ i, d i
  let W (k : Fin B) := weightedHomogeneousSubmodule ℂ w k.val
  have hfg : (⨆ k, W k).FG := Submodule.fg_iSup _ (fun k =>
    weightedHomogeneousSubmodule_fg ℂ w hw k.val)
  obtain ⟨s,hs⟩ := hfg
  let V := Submodule.span S (s : Set (A))
  have hin (k : ℕ) (p : A) (hp : IsWeightedHomogeneous w p k) : p ∈ V := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      by_cases hk : k < B
      · have hlow : p ∈ ⨆ k, W k := (le_iSup W (⟨k,hk⟩ : Fin B)) hp
        rw [← hs] at hlow
        exact Submodule.span_le_restrictScalars ℂ S _ hlow
      have hI := hN k ((Nat.le_add_right N _).trans (le_of_not_gt hk)) p hp
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
      have he := congrArg (weightedHomogeneousComponent w k) hc
      rw [map_sum, hp.weightedHomogeneousComponent_same] at he
      rw [← he]
      apply Submodule.sum_mem
      intro i _
      have hi : d i ≤ k := by
        have hdi : d i ≤ ∑ j, d j := Finset.single_le_sum (f := d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        unfold B at hk
        omega
      rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hq i) hi]
      let b := weightedHomogeneousComponent w (k - d i) (c i)
      have bh : IsWeightedHomogeneous w b (k - d i) :=
        weightedHomogeneousComponent_isWeightedHomogeneous _ _
      have hbV := ih _ (Nat.sub_lt ((hd i).trans_le hi) (hd i)) b bh
      have hsV : b * f i ∈ V := by
        rw [mul_comm]
        exact V.smul_mem (⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : S) hbV
      have hl : b * (∑ j ∈ Finset.range (d i), weightedHomogeneousComponent w j (f i)) ∈ V := by
        rw [Finset.mul_sum]
        apply V.sum_mem
        intro j hj
        exact ih (k-d i+j) (by have := Finset.mem_range.mp hj; omega) _
          (bh.mul (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
      have hsum := sumThrough w (f i) (d i) (hb i)
      rw [Finset.sum_range_succ] at hsum
      have heq : b * q i = b * f i -
          b * (∑ j ∈ Finset.range (d i), weightedHomogeneousComponent w j (f i)) := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm (q i)]
        exact congrArg (b * ·) hsum
      rw [show weightedHomogeneousComponent w (k-d i) (c i) = b from rfl, heq]
      exact V.sub_mem hsV hl
  have htop : V = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [← sumThrough w p (weightedTotalDegree w p) (fun i h =>
      weightedHomogeneousComponent_eq_zero i p h)]
    exact V.sum_mem fun k _ => hin k _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  exact Module.Finite.of_fg_top ⟨s,htop⟩

end XXZ.Step37.WeightedMap

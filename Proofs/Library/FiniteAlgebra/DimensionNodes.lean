import XXZ.PhaseThreeDimensionField
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.Analysis.Complex.Cardinality

/-! The regular tests and the ground field can be fixed *before* one
chooses the coefficients of the source. Deleting finitely many values
of the reduced orbit coordinate then works for every possible R. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P : ℂ[X]} {u a v : ℂ}

def imageSet (m d : ℕ) : Set ℂ :=
  (fun u => (orbitEll m d).eval (s u)) '' {u | Good m d 1 u}

theorem inf_image (hm : 0 < m) (d : ℕ) : (imageSet m d).Infinite := by
  classical
  intro hf
  let P := ∏ x ∈ hf.toFinset, (X - C x)
  have hn : P ≠ 0 := prod_ne_zero_iff.mpr fun x _ => X_sub_C_ne_zero x
  apply hn
  refine safe_ext hm d (Q:=1) (by simp) ?_
  intro u hu hz hr
  rw [eval_zero]
  unfold P
  rw [eval_prod]
  exact prod_eq_zero (hf.mem_toFinset.mpr ⟨u,⟨hu,hz,hr⟩,rfl⟩) (by simp)

theorem exists_probes (hm : 0 < m) (d : ℕ) :
    ∃ U : ℕ → ℂ, (∀ j, Good m d 1 (U j)) ∧
      Function.Injective (fun j => (orbitEll m d).eval (s (U j))) := by
  let v := (inf_image hm d).natEmbedding _
  have h (j : ℕ) : ∃ u, Good m d 1 u ∧ (orbitEll m d).eval (s u) = (v j).val :=
    (v j).property
  choose U hu he using h
  refine ⟨U,hu,fun i j hij => v.injective (Subtype.ext ?_)⟩
  exact (he i).symm.trans (hij.trans (he j))

theorem refine_good (hm : 0 < m) (h : Good m d 1 u) (hr : R ≠ 0)
    (he : (orbitEll m d).eval (s u) ∉ groups (orbitLambda m d) R) :
    Good m d R u := by
  refine ⟨h.1,h.2.1,fun j => ⟨(h.2.2 j).1,?_⟩⟩
  let v := u+(j.val:ℂ)*angle d m
  have hx : (orbitEll m d).eval (s u) ≠ 0 := by
    rw [orbitEll,eval_mul,eval_C,eval_sub,eval_C]
    exact mul_ne_zero (by simp) (sub_ne_zero.mpr h.2.1)
  have aux (w : ℂ) (hw : (orbitLambda m d).eval w = (orbitEll m d).eval (s v)) :
      R.eval w ≠ 0 := fun hw' => he
    ⟨⟨w,Multiset.mem_toFinset.mpr ((mem_roots hr).mpr hw'),
      hw.trans (shifted_ell (angle_eq hm d) _ _)⟩,hx⟩
  exact ⟨aux _ (orbit_values (angle_eq hm d) v).1,
    aux _ (orbit_values (angle_eq hm d) v).2⟩

def coefficients (m d : ℕ) (U : ℕ → ℂ) : Set ℂ :=
    Set.range (orbitLambda m d).coeff ∪ Set.range (orbitZ m).coeff ∪
    Set.range (derivative (orbitZ m)).coeff ∪
    Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m)) ∪
    Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m + angle d m/2)) ∪
    Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m - angle d m/2)) ∪
    Set.range (fun i => s (U i))

theorem countable_coefficients (m d : ℕ) (U : ℕ → ℂ) :
    (coefficients m d U).Countable := by
  unfold coefficients
  repeat' first | apply Set.Countable.union | apply Set.countable_range

open Cardinal in
theorem countable_ground {S : Set ℂ} (h : S.Countable) : Countable (Subfield.closure S) := by
  rw [← mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max S).trans (max_le (mk_le_aleph0_iff.mpr h) le_rfl)

open Cardinal in
theorem independent_point (K : Subfield ℂ) [Countable K] (n : ℕ) :
    ∃ y : Fin n → ℂ, AlgebraicIndependent K y := by
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K ℂ
  have hi : Infinite ι := by
    by_contra! hi
    let A := Algebra.adjoin K (Set.range x)
    let : Algebra.IsAlgebraic A ℂ := hx.isAlgebraic
    have hA : Countable A := hx.1.aevalEquiv.symm.injective.countable
    have hC : Countable ℂ := mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max A ℂ).trans
        (max_le (mk_le_aleph0_iff.mpr hA) le_rfl))
    exact not_le.mpr aleph0_lt_continuum (mk_complex ▸ mk_le_aleph0_iff.mpr hC)
  exact ⟨_,hx.1.comp (fun i : Fin n => Infinite.natEmbedding ι i.val)
    ((Infinite.natEmbedding ι).injective.comp Fin.val_injective)⟩

end XXZ.Step61.Dimension


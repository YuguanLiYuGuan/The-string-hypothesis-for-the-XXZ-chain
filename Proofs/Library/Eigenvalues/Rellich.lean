import Mathlib
import PaperLib.Analysis.Matrix.RellichPerturbation
import XXZ.Step36Pencil

/-! Step 36, general part 4. Real symmetric pencils have analytic root families.

This is the only place where the external theorem
`Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_pencil` (PaperLib, formal-papers commit
91adefe) is used. It is stated there for matrices indexed by `Fin n` and with the conclusion
"the values are a permutation of the ordered eigenvalues". Here it is turned into the form the
slope count needs: any finite index type, and the characteristic polynomial of the complexified
pencil factors through the analytic functions. Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

/-- The characteristic polynomial of a real symmetric matrix in terms of PaperLib's ordered
eigenvalues. -/
theorem charpoly_eq_prod_smallestEigenvalue {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    H.charpoly = ∏ j, (X - C (Matrix.smallestEigenvalue H hH j)) := by
  have hroots := hH.roots_charpoly_eq_eigenvalues₀
  have hcard : Multiset.card H.charpoly.roots = H.charpoly.natDegree := by
    rw [hroots, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic H) hcard
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  have hfun : Matrix.smallestEigenvalue H hH = fun j ↦ hH.eigenvalues₀ (e j) := by
    ext j
    simp only [Matrix.smallestEigenvalue_def]
    congr 1
    ext
    simp [e, Fin.val_rev]
    omega
  rw [← hprod, hroots, Multiset.map_map, hfun]
  exact (Equiv.prod_comp e (fun k => X - C (hH.eigenvalues₀ k))).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rellich's theorem in the form used by the slope count. -/
theorem exists_realFamily {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t₀ : ℝ) :
    ∃ μ : ι → ℝ → ℝ,
      RealFamily (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) t₀ μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hA' : (Matrix.reindex e e A).IsHermitian := hA.submatrix e.symm
  have hB' : (Matrix.reindex e e B).IsHermitian := hB.submatrix e.symm
  obtain ⟨δ, hδ, μ, han, hperm⟩ :=
    Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_pencil hA' hB' t₀
  refine ⟨fun i => μ (e i), fun i => han (e i) t₀ (Metric.mem_ball_self hδ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have hH : (Matrix.reindex e e A + t • Matrix.reindex e e B).IsHermitian :=
    hA'.add (hB'.smul (IsSelfAdjoint.all t))
  have h1 : (Matrix.reindex e e A + t • Matrix.reindex e e B).charpoly =
      ∏ j, (X - C (μ j t)) := by
    rw [charpoly_eq_prod_smallestEigenvalue hH]
    have hp := ((hperm t ht).map fun x : ℝ => (X - C x : ℝ[X])).prod_eq
    rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn] at hp
    exact hp.symm
  have h2 : (A + t • B).charpoly = ∏ i, (X - C (μ (e i) t)) := by
    have h3 : Matrix.reindex e e (A + t • B) =
        Matrix.reindex e e A + t • Matrix.reindex e e B := by
      ext i j
      simp
    rw [← Matrix.charpoly_reindex e (A + t • B), h3, h1]
    exact (Equiv.prod_comp e (fun j => X - C (μ j t))).symm
  have h4 : A.map (algebraMap ℝ ℂ) + (t:ℂ) • B.map (algebraMap ℝ ℂ) =
      (A + t • B).map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [h4, Matrix.charpoly_map, h2, Polynomial.map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp

end XXZ.Pencil

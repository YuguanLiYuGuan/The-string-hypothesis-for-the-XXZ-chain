import Bridge.RelGlobal
import Mathlib.Analysis.CStarAlgebra.Matrix
import StringsIX.SelectMaximum

/-!
Rellich's theorem in the form in which `StringsIX/SelectMaximum.lean` quotes it (`Selection.Rellich`).

Let S ⊂ ℝ be an open interval and A(t) a matrix whose entries are real analytic at every point of S, with an orthonormal basis of
eigenvectors at every t ∈ S; nothing is assumed on the dependence of these bases on t.  Then there are eigenvalues and orthonormal
eigenbases of A(t) whose entries are analytic at every point of S (`rellich`).  `StringsIX` quotes this from A. Rainer,
arXiv:1111.4475, as a premise.  It is used for the selection of the eigenbases at rational angles, 02_spectrum.tex:197-211.

The proof is elementary: no Puiseux series, no contour integrals, no differential equation.  Its parts are
* `RelSplit`: analytic families of projections from an analytic square root near 1;
* `RelLocal`: an analytic eigenvector near a point, by division of (A - a)P by a power of t - x;
* `RelFrame`: orthonormal frames from single eigenvectors, and the theorem near a point;
* `RelGlue`: continuation of an analytic eigenvalue along S;
* `RelAvoid`: a constant vector that is never annihilated by a given analytic family of nonzero projections on S;
* `RelGlobal`: the theorem for operators on S.

Here an operator with an orthonormal eigenbasis is seen to be normal, and the frame is indexed by J.
-/

noncomputable section
open Filter Topology Set Matrix
open scoped InnerProductSpace
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich ONB)

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel

/-- An operator with an orthonormal basis of eigenvectors is normal. -/
theorem normal_of_basis {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype J]
    (B : OrthonormalBasis J ℂ E) {T : E →L[ℂ] E} {f : J → ℂ} (h : ∀ i, T (B i) = f i • B i) : IsStarNormal T := by
  have h1 : ∀ i, (star T) (B i) = (starRingEnd ℂ (f i)) • B i := by
    intro i
    refine InnerProductSpace.ext_inner_left_basis B.toBasis fun j => ?_
    rw [B.coe_toBasis, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, h, inner_smul_left,
      inner_smul_right]
    by_cases hij : j = i
    · rw [hij]
    · rw [B.orthonormal.2 hij, mul_zero, mul_zero]
  refine ⟨ContinuousLinearMap.coe_injective (B.toBasis.ext fun i => ?_)⟩
  rw [B.coe_toBasis]
  change star T (T (B i)) = T (star T (B i))
  rw [h, h1, map_smul, map_smul, h1, h, smul_comm]

/-- If the entries of A(t) are analytic at x, then so is the operator of A(t). -/
theorem analytic_matrix {J : Type} [Fintype J] [DecidableEq J] {A : ℝ → Matrix J J ℂ} {x : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x) :
    AnalyticAt ℝ (fun t => toEuclideanCLM (n := J) (𝕜 := ℂ) (A t)) x := by
  have h : ∀ t, toEuclideanCLM (n := J) (𝕜 := ℂ) (A t) =
      ∑ i, ∑ j, A t i j • toEuclideanCLM (n := J) (𝕜 := ℂ) (Matrix.single i j 1) := by
    intro t
    conv_lhs => rw [matrix_eq_sum_single (A t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [h]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => (hA i j).smul analyticAt_const

/-- **Rellich's theorem for one real-analytic curve of normal matrices**, `Selection.Rellich`: a matrix with analytic entries on
an open interval S that has an orthonormal eigenbasis at every point of S has eigenvalues and orthonormal eigenbases with analytic
entries on S.  No premises. -/
theorem rellich (J : Type) [Fintype J] : Rellich J := by
  classical
  rintro S ho hc ⟨x, hx⟩ A hA ⟨B, f, hB⟩
  obtain ⟨n, w, a, h1, h2⟩ := global_frames (E := EuclideanSpace ℂ J)
    (A := fun t => toEuclideanCLM (n := J) (𝕜 := ℂ) (A t)) ho hc ⟨x, hx⟩ (fun t ht => analytic_matrix (hA t ht))
    (fun t ht => normal_of_basis (B t) (f := f t) fun i => WithLp.ofLp_injective 2 (hB t ht i))
  -- the frame spans the space, hence it has |J| elements
  have hspan : ∀ t ∈ S, ⊤ ≤ Submodule.span ℂ (Set.range fun i => w i t) := by
    intro t ht v _
    have h3 := congrArg (fun T : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J => T v) (h2 t ht).2.2
    simp only [sum_rankOne] at h3
    change v = _ at h3
    rw [h3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let F : ∀ t ∈ S, OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ J) := fun t ht =>
    OrthonormalBasis.mk (h2 t ht).1 (hspan t ht)
  have hcard : Fintype.card (Fin n) = Fintype.card J := by
    rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := J), Module.finrank_eq_card_basis (F x hx).toBasis]
  let e : Fin n ≃ J := Fintype.equivOfCardEq hcard
  let C : ℝ → ONB J := fun t => if h : t ∈ S then (F t h).reindex e else B x
  have hC : ∀ t ∈ S, ∀ i, C t i = w (e.symm i) t := by
    intro t ht i
    simp only [C, dite_eq_left ht, OrthonormalBasis.reindex_apply, F, OrthonormalBasis.coe_mk]
  refine ⟨C, fun t i => a (e.symm i) t, fun t ht i => ?_, fun t ht i => ⟨(h1 _).2 t ht, fun j => ?_⟩⟩
  · rw [hC t ht]
    exact congrArg WithLp.ofLp ((h2 t ht).2.1 (e.symm i))
  · have h3 : AnalyticAt ℝ (fun s => w (e.symm i) s j) t :=
      (((EuclideanSpace.proj j : EuclideanSpace ℂ J →L[ℂ] ℂ).restrictScalars ℝ).analyticAt _).comp ((h1 (e.symm i)).1 t ht)
    refine h3.congr (mem_of_superset (ho.mem_nhds ht) fun s hs => ?_)
    change w (e.symm i) s j = C s i j
    rw [hC s hs]

/-- Rellich's theorem for the sectors of the chain, in the form of the premise `hr` of `Bridge.Lines.theorem_A_rational`. -/
theorem rellich_sector (L : ℕ) (k : Fin (L + 1)) : Rellich (XXZ.Sector L k) := rellich _

#print axioms rellich
#print axioms rellich_sector
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end

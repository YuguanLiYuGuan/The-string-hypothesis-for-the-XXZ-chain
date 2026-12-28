/- Port of this project's lean/XXZ/BetheJointEigenvalue.lean with IsingSpectralCenters and BetheTransferLimit to Lean 4.36. -/
import XXZ.BetheSectorCommute
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Complex Filter Matrix Module Polynomial Finset
open scoped Topology
namespace XXZ.WallExchange
theorem spectrum_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [← AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' A, ← End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v,hv.2,hv.apply_eq_smul⟩
  · rintro ⟨v,hv,he⟩
    exact End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨End.mem_eigenspace_iff.mpr he,hv⟩
end XXZ.WallExchange

namespace XXZ.Bethe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem spectrum_iff_det (A : Matrix ι ι ℂ) (e : ℂ) :
    e ∈ spectrum ℂ A ↔ (e • (1 : Matrix ι ι ℂ) - A).det = 0 := by
  simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]

/-- Spectral membership persists along simultaneous limits of matrices and scalars.
The index can be any nontrivial filter of site parameters. -/
theorem transfer_spectrum_of_tendsto {I : Type*} {f : Filter I} [NeBot f]
    {T : I → Matrix ι ι ℂ} {t : I → ℂ} {A : Matrix ι ι ℂ} {e : ℂ}
    (hA : Tendsto T f (𝓝 A)) (he : Tendsto t f (𝓝 e))
    (hs : ∀ᶠ i in f, t i ∈ spectrum ℂ (T i)) : e ∈ spectrum ℂ A := by
  apply (spectrum_iff_det A e).2
  have h := (continuous_id.matrix_det : Continuous
      (Matrix.det : Matrix ι ι ℂ → ℂ)).continuousAt.tendsto.comp
      ((he.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ)))).sub hA)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (hs.mono fun i hi => ((spectrum_iff_det (T i) (t i)).1 hi).symm))


/-- A commuting family has a common eigenvector in any of its nonzero
invariant subspaces, without a diagonalizability hypothesis. -/
theorem exists_joint_eigenvector_in {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (k : ℕ) (A : Fin k → Module.End ℂ V) (comm : ∀ i j, Commute (A i) (A j))
    (p : Submodule ℂ V) (hp : p≠⊥) (pres : ∀ i, Set.MapsTo (A i) p p) :
    ∃ (χ : Fin k → ℂ) (w : V), w∈p ∧ w≠0 ∧ ∀ i, A i w=χ i • w := by
  classical
  induction k generalizing p with
  | zero =>
    obtain ⟨w,hw,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    exact ⟨Fin.elim0,w,hw,nz,fun i => Fin.elim0 i⟩
  | succ k ih =>
    let B := (A 0).restrict (pres 0)
    let _ : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hp
    obtain ⟨μ,hμ⟩ := End.exists_eigenvalue B
    obtain ⟨w,hw,wn⟩ := hμ.exists_hasEigenvector
    let q := p ⊓ (A 0).eigenspace μ
    have seed : (w : V)∈q := by
      refine ⟨w.2,End.mem_eigenspace_iff.mpr ?_⟩
      exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hw)
    have nq : q≠⊥ := fun e => wn (Subtype.ext (by simpa [e] using seed))
    have stay (i : Fin k) : Set.MapsTo (A i.succ) q q := by
      intro z hz
      refine ⟨pres _ hz.1,End.mem_eigenspace_iff.mpr ?_⟩
      have ex := End.mem_eigenspace_iff.mp hz.2
      calc A 0 (A i.succ z) = A i.succ (A 0 z) := DFunLike.congr_fun (comm 0 i.succ).eq z
           _ = μ • A i.succ z := by rw [ex,map_smul]
    obtain ⟨χ,z,hz,zn,all⟩ := ih (fun j => A j.succ) (fun j l => comm j.succ l.succ) q nq stay
    refine ⟨Fin.cases μ χ,z,hz.1,zn,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact End.mem_eigenspace_iff.mp hz.2
    | succ i => exact all i

/-- A linear combination selected at the limiting chain distinguishes its
given tuple from every other tuple of possible individual eigenvalues. -/
theorem exists_separating_linear_combination {k : ℕ} (S : Fin k → Finset ℂ) (χ : Fin k → ℂ) :
    ∃ t : ℂ, ∀ b : Fin k → ℂ, (∀ i, b i ∈ S i) →
      (∑ i, t^i.val*b i)=(∑ i, t^i.val*χ i) → b=χ := by
  classical
  let P (b : Fin k → ℂ) : ℂ[X] := ∑ i, monomial i.val (b i-χ i)
  have nz (b : Fin k → ℂ) (h : b≠χ) : P b≠0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    intro zero
    apply sub_ne_zero.mpr hi
    have he := congrArg (fun f : ℂ[X] => f.coeff i.val) zero
    simp only [P,finsetSum_coeff,coeff_monomial,Finsupp.single_apply, Fin.val_inj, coeff_zero] at he
    simpa using he
  let bad := (Fintype.piFinset S).biUnion (fun b => (P b).roots.toFinset)
  obtain ⟨t,ht⟩ := bad.exists_notMem
  refine ⟨t,fun b hb eq => ?_⟩
  by_contra ne
  apply ht
  refine mem_biUnion.mpr ⟨b,Fintype.mem_piFinset.mpr hb,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (nz b ne)).mpr ?_)⟩
  change (P b).eval t=0
  simp only [P,eval_finsetSum,eval_monomial,mul_sub,Finset.sum_sub_distrib,mul_comm _ (t^_)]
  exact sub_eq_zero.mpr eq

end XXZ.Bethe

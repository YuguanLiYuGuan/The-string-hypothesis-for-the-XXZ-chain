/- Port of this project's lean/XXZ/BetheSpectralApproximation.lean to Lean 4.36. -/
import XXZ.BetheJointEigenvalue

noncomputable section
open Filter Complex Polynomial Matrix
open scoped Topology
namespace XXZ.Bethe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eval_charpoly_det (A : Matrix ι ι ℂ) (e : ℂ) :
    A.charpoly.eval e=(e • (1 : Matrix ι ι ℂ)-A).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite]

theorem spectral_root_iff (A : Matrix ι ι ℂ) (e : ℂ) :
    e ∈ A.charpoly.roots ↔ e ∈ spectrum ℂ A := by
  rw [mem_roots A.charpoly_monic.ne_zero,Polynomial.IsRoot,eval_charpoly_det]
  simp [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det]

private theorem root_product_lower (r : ℝ) (hr : 0≤r) (a : ℂ) (S : Multiset ℂ)
    (h : ∀ x∈S, r ≤ ‖a-x‖) : r^S.card ≤ ‖(S.map (fun x => a-x)).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))) (by positivity) (norm_nonneg _)

/-- Every eigenvalue of a limiting finite matrix is approached by actual
eigenvalues, even when it has any algebraic or geometric multiplicity. -/
theorem exists_spectral_value_tendsto [Nonempty ι] {T : Type*} {f : Filter T}
    (A : T → Matrix ι ι ℂ) (A₀ : Matrix ι ι ℂ) (c : ℂ)
    (hc : c ∈ spectrum ℂ A₀) (hA : Tendsto A f (𝓝 A₀)) :
    ∃ b : T → ℂ, (∀ s, b s∈spectrum ℂ (A s)) ∧ Tendsto b f (𝓝 c) := by
  classical
  have nonempty (s : T) : (A s).charpoly.roots.toFinset.Nonempty := by
    obtain ⟨z,hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (A s)
    exact ⟨z,Multiset.mem_toFinset.mpr ((spectral_root_iff _ _).mpr hz)⟩
  choose b mem minimal using fun s => Finset.exists_min_image _ (fun z : ℂ => ‖c-z‖) (nonempty s)
  refine ⟨b,fun s => (spectral_root_iff _ _).mp (Multiset.mem_toFinset.mp (mem s)),?_⟩
  have zero : (c • (1 : Matrix ι ι ℂ)-A₀).det=0 := by
    simpa [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det] using hc
  have dt : Tendsto (fun s => (c • (1 : Matrix ι ι ℂ)-A s).det) f (𝓝 0) := by
    rw [←zero]
    exact (continuous_id.matrix_det : Continuous (Matrix.det : Matrix ι ι ℂ → ℂ)).continuousAt.tendsto.comp
      (tendsto_const_nhds.sub hA)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have bound := (Metric.tendsto_nhds.mp dt) (ε^(Fintype.card ι)) (pow_pos hε _)
  filter_upwards [bound] with s hs
  simp only [dist_zero_right] at hs
  rw [←eval_charpoly_det,(IsAlgClosed.splits (A s).charpoly).eval_eq_prod_roots_of_monic (A s).charpoly_monic] at hs
  have count : (A s).charpoly.roots.card=Fintype.card ι := by
    have h := (IsAlgClosed.splits (A s).charpoly).natDegree_eq_card_roots
    simpa [Matrix.charpoly_natDegree_eq_dim] using h.symm
  rw [dist_comm (b s) c,dist_eq_norm]
  apply lt_of_not_ge
  intro far
  have le := root_product_lower ε hε.le c (A s).charpoly.roots
    (fun z hz => far.trans (minimal s z (Multiset.mem_toFinset.mpr hz)))
  rw [count] at le
  exact (not_lt_of_ge le) hs

end XXZ.Bethe

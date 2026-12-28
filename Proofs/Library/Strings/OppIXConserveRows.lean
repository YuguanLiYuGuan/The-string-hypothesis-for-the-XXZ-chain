import StringsIX.OppFlux
import StringsIX.ClusterIXAssembly
import AnnalsGibbs.ReorderPair

/-! The two rows of a pair conserve the physical down-spin count plus
the sum of the two auxiliary indices. The intermediate physical count
cancels. Both contractions, with the scalar line and with its trace dual,
force the exterior sum of the auxiliary indices to be M.

We use Pass.row_count from XXZ.PhaseFourSiteStripRows and
Matrix.trace_single_eq_of_ne from Mathlib.LinearAlgebra.Matrix.Trace
(leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0, Lean 4.36). The normalization may even vanish here. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Product Product.ScalarQuotient Gibbs.Bond Gibbs.Centered.Cluster
open Matrix Finset Bethe
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 380000

variable {M n m : ℕ} {η : ℂ}

def auxDown (i : DoubleIndex M M) := i.1.val + i.2.val

theorem pair_count (η u G z : ℂ) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M M)
    (x y : Bits n) (h : auxDown i + numberDown x ≠ auxDown j + numberDown y) :
    Opp.pair M n η u G z σ i j x y = 0 := by
  rw [Opp.pair,Matrix.smul_apply,Matrix.mul_apply]
  suffices h₀ : ∀ e : Bits n, row M η (u+η+z/4) σ i.1 j.1 x e *
      row M η (u-z/4) σ i.2 j.2 e y = 0 by
    rw [sum_eq_zero (fun e _ => h₀ e),smul_zero]
  intro e
  by_cases he : i.1.val + numberDown x = j.1.val + numberDown e
  · have hy : i.2.val + numberDown e ≠ j.2.val + numberDown y := by
      unfold auxDown at h
      omega
    rw [row_count _ _ _ _ _ _ _ hy,mul_zero]
  rw [row_count _ _ _ _ _ _ _ he,zero_mul]

theorem error_count (η u G d : ℂ) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M M)
    (x y : Bits n) (h : auxDown i + numberDown x ≠ auxDown j + numberDown y) :
    Opp.error M n η u G d σ i j x y = 0 := by
  have he : (fun z => Opp.pair M n η u G z σ i j x y) = fun _ => (0:ℂ) :=
    funext fun z => pair_count η u G z σ i j x y h
  change deriv (fun z => Opp.pair M n η u G z σ i j x y) 0 -
    ((n:ℂ)*d) * Opp.pair M n η u G 0 σ i j x y = 0
  rw [he,deriv_const,pair_count η u G 0 σ i j x y h,mul_zero,sub_zero]

theorem off_antidiagonal {i : DoubleIndex M M} (h : auxDown i ≠ M) : i.1 ≠ i.2.rev := by
  intro e
  unfold auxDown at h
  rw [e,Fin.val_rev] at h
  omega

theorem unitLine_zero (η : ℂ) {i : DoubleIndex M M} (h : auxDown i ≠ M) :
    unitLine M η i = 0 := by
  change (1 : EndSpace M) i.1 i.2.rev * wt M η i.2.rev.val = 0
  rw [Matrix.one_apply_ne (off_antidiagonal h),zero_mul]

theorem dualLine_zero (hp : Interior M η) {i : DoubleIndex M M} (h : auxDown i ≠ M) :
    dualLine hp (Pi.single i 1) = 0 := by
  have he := dualLine_apply hp (Matrix.single i.1 i.2.rev 1)
  rw [pack_unit η i,map_smul,smul_eq_mul,
    Matrix.trace_single_eq_of_ne _ _ _ (off_antidiagonal h),zero_div] at he
  exact (mul_eq_zero.mp he).resolve_left (wt_ne_interior hp (by omega))

theorem columnD_count (η u d : ℂ) (i : DoubleIndex M M) (x y : Bits n)
    (hne : columnD M η u d n i x y ≠ 0) :
    auxDown i + numberDown x = M + numberDown y := by
  by_contra h
  apply hne
  rw [columnD,Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply]
  by_cases he : auxDown j = M
  · rw [derivPass,error_count η u _ d _ i j x y (by rwa [he]),smul_zero]
  rw [unitLine_zero η he,zero_smul]

theorem leftScalar_count (hp : Interior M η) (u : ℂ)
    (σ : Equiv.Perm (Fin n)) (j : DoubleIndex M M) (x y : Bits n)
    (hne : leftScalar hp u σ j x y ≠ 0) :
    M + numberDown x = auxDown j + numberDown y := by
  by_contra h
  apply hne
  rw [leftScalar,Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.smul_apply]
  by_cases he : auxDown i = M
  · rw [pass0_eq,pair_count η u _ 0 σ i j x y (by rwa [he]),smul_zero]
  rw [dualLine_zero hp he,zero_smul]

theorem down_join (r : Bool) (x : Bits (n+m)) :
    numberDown x = numberDown (first r n m x) + numberDown (last r n m x) := by
  have h := spinSum_join r x
  simp only [spinSum_count,Nat.cast_add] at h
  have he : (numberDown x : ℝ) =
      (numberDown (first r n m x) : ℝ) + (numberDown (last r n m x) : ℝ) := by linarith
  exact_mod_cast he

theorem joined_preserves (hp : Interior M η) (u d : ℂ) (r : Bool)
    (σ : Equiv.Perm (Fin m)) (n : ℕ) (i : DoubleIndex M M) :
    Preserves (Product.join r (columnD M η u d n i) (leftScalar hp u σ i)) := by
  intro x y h
  rw [Product.join,Matrix.of_apply] at h
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  have h₁ := columnD_count η u d i _ _ hx
  have h₂ := leftScalar_count hp u σ i _ _ hy
  rw [down_join r x,down_join r y]
  omega

theorem transport_preserves (e : m = n) {X : Physical m} (h : Preserves X) :
    Preserves (transport e X) := by
  subst n
  exact h

theorem sum_preserves {ι : Type} [Fintype ι] (X : ι → Physical n)
    (hX : ∀ i, Preserves (X i)) : Preserves (∑ i, X i) := by
  intro x y h
  by_contra he
  apply h
  rw [Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  by_contra hn
  exact he (hX i x y hn)

theorem response_preserves (hp : Interior M η) (u : ℂ) (k : ℕ) :
    Preserves (response hp u k) := by
  exact transport_preserves (Nat.add_comm 1 k)
    (sum_preserves _ (joined_preserves hp u 0 false (order false k) 1))

#print axioms XXZ.StringsIX.Resonance.Opp.sum_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.pair_count
#print axioms XXZ.StringsIX.Resonance.Opp.error_count
#print axioms XXZ.StringsIX.Resonance.Opp.off_antidiagonal
#print axioms XXZ.StringsIX.Resonance.Opp.unitLine_zero
#print axioms XXZ.StringsIX.Resonance.Opp.dualLine_zero
#print axioms XXZ.StringsIX.Resonance.Opp.columnD_count
#print axioms XXZ.StringsIX.Resonance.Opp.leftScalar_count
#print axioms XXZ.StringsIX.Resonance.Opp.down_join
#print axioms XXZ.StringsIX.Resonance.Opp.joined_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.transport_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.response_preserves
end XXZ.StringsIX.Resonance.Opp
end

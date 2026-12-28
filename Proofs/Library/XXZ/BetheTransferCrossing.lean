import XXZ.BetheCrossingWeights
import XXZ.BetheTransferSitePermutation

/-! The local crossing identity on the two auxiliary spins passes through all
sites of the double row. The auxiliary trace gives crossing on the physical
spin space, including spectral parameters where the local intertwiner is singular. -/

noncomputable section
open Complex Finset Filter
open scoped Topology

namespace XXZ.Bethe.Crossing

variable {I : Type*} [DecidableEq I]

private def entries (η : ℂ) (δ : I → ℂ) (bs : List I) (u : ℂ)
    (w : SpinAmplitudes I) (x : I → Bool) (a : Pair) : ℂ :=
  rowEntry η δ bs u a.1 a.2 w x

private theorem entries_cons (η u : ℂ) (δ : I → ℂ) (j : I) (bs : List I)
    (hj : j ∉ bs) (w : SpinAmplitudes I) (x : I → Bool) :
    entries η δ (j::bs) u w x =
      Matrix.mulVec (foldedWeight η u (δ j) (x j) true)
        (entries η δ bs u (cut j true w) x) +
      Matrix.mulVec (foldedWeight η u (δ j) (x j) false)
        (entries η δ bs u (cut j false w) x) := by
  funext a
  change rowEntry η δ (j::bs) u a.1 a.2 w x = _
  rw [rowEntry_folded η u δ j bs hj a w x]
  simp only [Fintype.sum_bool, entries, Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib]

private theorem crossing_entries (η u : ℂ) (hη : sinh η ≠ 0) (δ : I → ℂ)
    (bs : List I) (ds : bs.Nodup) (w : SpinAmplitudes I) (x : I → Bool) :
    Matrix.mulVec (crossingMatrix η u) (entries η δ bs u w x) =
      (sinh η-sinh (2*u+η)) • entries η δ bs (-u-η) w x := by
  induction bs generalizing w x with
  | nil =>
    funext a
    rcases a with ⟨s,t⟩
    cases s <;> cases t <;>
      simp [entries, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        crossingMatrix, rowEntry_apply, inhomogeneousSpinRow, auxKet, addAux, Function.comp_def] <;> ring
  | cons j bs ih =>
    obtain ⟨hj,tail⟩ := List.nodup_cons.mp ds
    let J : Matrix Pair Pair ℂ := crossingMatrix η u
    let W : ℂ → Bool → Matrix Pair Pair ℂ := fun t y => foldedWeight η t (δ j) (x j) y
    have move (y : Bool) : J * W u y = W (-u-η) y * J := by
      ext a b
      exact crossing_folded η u (δ j) hη (x j) y a b
    have each (y : Bool) : J.mulVec ((W u y).mulVec (entries η δ bs u (cut j y w) x)) =
        (sinh η-sinh (2*u+η)) • (W (-u-η) y).mulVec (entries η δ bs (-u-η) (cut j y w) x) := by
      rw [Matrix.mulVec_mulVec, move, ←Matrix.mulVec_mulVec, show J.mulVec
          (entries η δ bs u (cut j y w) x) = _ from ih tail (cut j y w) x, Matrix.mulVec_smul]
    rw [entries_cons η u δ j bs hj, entries_cons η (-u-η) δ j bs hj]
    rw [smul_add]
    let v (y : Bool) := (W u y).mulVec (entries η δ bs u (cut j y w) x)
    exact (Matrix.mulVec_add J (v true) (v false)).trans
      (congrArg₂ (·+·) (each true) (each false))

/-- For the entire physical-space transfer matrix the trace of the folded
identity removes its auxiliary crossing matrix up to the common scalar. -/
private theorem traced_crossing_scaled (η u : ℂ) (hη : sinh η≠0) (δ : I → ℂ)
    (bs : List I) (ds : bs.Nodup) (w : SpinAmplitudes I) (x : I → Bool) :
    (sinh η - sinh (2*u+η)) * tracedInhomogeneousRow η u δ bs w x =
      (sinh η - sinh (2*u+η)) * tracedInhomogeneousRow η (-u-η) δ bs w x := by
  have c := crossing_entries η u hη δ bs ds w x
  have c₀ := congrFun c (false,false)
  have c₁ := congrFun c (true,true)
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    crossingMatrix, entries, rowEntry_apply] at c₀ c₁
  unfold tracedInhomogeneousRow partialTrace
  linear_combination c₀ + c₁

theorem tracedInhomogeneousRow_crossing {η : ℂ} (hη : sinh η ≠ 0) (δ : I → ℂ)
    (bs : List I) (ds : bs.Nodup) (u : ℂ) (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-u-η) δ bs w = tracedInhomogeneousRow η u δ bs w := by
  funext x
  let f := fun v => tracedInhomogeneousRow η v δ bs w x
  have d : Differentiable ℂ f := holomorphic_traced_row η (fun _ => δ) id (fun _ => w)
    (fun _ => differentiable_const _) differentiable_id (fun _ => differentiable_const _) bs x
  have rd : Differentiable ℂ (fun v : ℂ => f (-v-η)) :=
    d.comp (differentiable_id.neg.sub_const η)
  have g : Continuous (fun v : ℂ => sinh η - sinh (2*v+η)) := by fun_prop
  have gn : sinh η - sinh (2*(-η/2)+η) ≠ 0 := by
    rw [show 2*(-η/2)+η = 0 by ring, sinh_zero, sub_zero]
    exact hη
  have nb : (fun v : ℂ => f (-v-η)) =ᶠ[𝓝 (-η/2)] f := by
    filter_upwards [g.continuousAt.eventually_ne gn] with v hv
    exact mul_left_cancel₀ hv (traced_crossing_scaled η v hη δ bs ds w x).symm
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr rd).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr d) nb) u

end XXZ.Bethe.Crossing

namespace XXZ.Bethe

/-- Crossing for the actual inhomogeneous transfer matrix on any magnetization sector. -/
theorem inhomogeneousSectorTransfer_crossing (L M : ℕ) {η : ℂ} (hη : sinh η ≠ 0)
    (δ : Fin L → ℂ) (u : ℂ) :
    inhomogeneousSectorTransfer L M η δ (-u-η) = inhomogeneousSectorTransfer L M η δ u := by
  ext s t
  exact congrFun (Crossing.tracedInhomogeneousRow_crossing hη δ (List.ofFn id)
    (List.nodup_ofFn.mpr Function.injective_id) u (basisAmplitude t)) (sectorBits s)

end XXZ.Bethe

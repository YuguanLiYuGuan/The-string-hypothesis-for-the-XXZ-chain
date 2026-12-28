import AnnalsGibbs.NormScalarTrace
import AnnalsGibbs.NormPack
import AnnalsGibbs.Reorder

/-! The identity for the periodic error adapts Paper117B.Periodic.error_trace
by applying the change of basis with indices 1 through m only. The open
chain uses the same scalar quotient for each of the two passes in Data.reorder.
No boundary contraction or decay is assumed in the two identities. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 850000

variable {M m n : ℕ} {η v : ℂ} {H : ℝ}

theorem error_trace_interior (hp : Interior m η) (v : ℂ) (x y : Bits n) :
    error n m η v x y = LinearMap.trace ℂ _ (induced m η v x y) := by
  rw [error, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tau_product,
    ← Matrix.trace_toLin'_eq, Inversion.Reorder.Interior.changeOfBasis_conj hp,
    LinearMap.trace_conj', split_trace, add_sub_cancel_right]

theorem periodic_error (hp : Interior m η) (v : ℂ) (n : ℕ) :
    ((scalar m η v)^n)⁻¹ • error n m η v =
      ∑ i, entry m η v (1 : Equiv.Perm (Fin n)) i i := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, error_trace_interior hp, trace_entry]
  rfl

theorem norm_periodic_error (hp : Interior (M+1) η) (n : ℕ)
    (hu : ∀ i j a b, ‖U M η v (1 : Equiv.Perm (Fin n)) i j a b‖ ≤ H) :
    ‖((scalar (M+1) η v)^n)⁻¹ • error n (M+1) η v‖ ≤
      Fintype.card (Coord (M+1)) * (2*H) := by
  rw [periodic_error hp]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => norm_entry 1 hu i i)).trans ?_
  rw [sum_const, Finset.card_univ, nsmul_eq_mul]

def fromPair (hp : Interior m η) : Before m →ₗ[ℂ] (Coord m → ℂ) :=
  coords m ∘ₗ (Inversion.Reorder.Interior.changeOfBasis hp).symm.toLinearMap

theorem fromPair_pack (hp : Interior m η) (G : EndSpace m) :
    fromPair hp (pack m η G) = coords m G :=
  congrArg (coords m) ((Inversion.Reorder.Interior.changeOfBasis hp).symm_apply_apply G)

theorem fromPair_zero (hp : Interior m η) (F : Before m) :
    fromPair hp F = 0 ↔ ∃ c : ℂ, F = c • pack m η 1 := by
  obtain ⟨G,rfl⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 F
  rw [fromPair_pack, coords_zero]
  refine exists_congr fun c => ?_
  rw [← map_smul, (Inversion.Reorder.Interior.pack_bijective hp).1.eq_iff]

theorem fromPair_surjective (hp : Interior m η) : Function.Surjective (fromPair hp) := by
  intro f
  exact ⟨pack m η (lift f),by rw [fromPair_pack, coords_lift]⟩

theorem pair_action {d : Inversion.Reorder.Data m m}
    (hp : Interior m d.η) (hg : d.g = scalar m d.η d.v)
    (σ : Equiv.Perm (Fin n)) (x y : Bits n) (F : Before m) :
    (Matrix.of fun i j => entry m d.η d.v σ i j x y) *ᵥ fromPair hp F =
      fromPair hp ((Matrix.of fun i j => d.pair σ i j x y) *ᵥ F) := by
  obtain ⟨G,rfl⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 F
  have he : (Matrix.of fun i j => d.pair σ i j x y) =
      (((scalar m d.η d.v)^n)⁻¹ • combined m m d.η d.v (words σ x) (words σ y)) := by
    ext i j
    rw [Matrix.of_apply, Inversion.Reorder.Data.pair, hg, Matrix.smul_apply, paired]
    rfl
  rw [he,packed_action hp,fromPair_pack,fromPair_pack,entry_action]

#print axioms error_trace_interior
#print axioms periodic_error
#print axioms norm_periodic_error
#print axioms fromPair_pack
#print axioms fromPair_zero
#print axioms fromPair_surjective
#print axioms pair_action
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end

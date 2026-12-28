import LocalCluster

/-! Thermal/03_gibbs.tex, lines 147–162. Use the local approximations
in `short_estimates` and the finite-volume two-point estimate through
`from_intervals`. The sign in the last trace norm is reversed using
`CFC.abs_neg` from mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered
open Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 950000

variable {n d : ℕ}

/-- Normalized trace over the selected d sites, with the identity restored.
The case where the interval does not fit is irrelevant for n ≥ d. -/
def refreshOn (r : Bool) (d : ℕ) (i : Site d n) (ρ : Physical n) : Physical n :=
  if h : i.val+d+(n-(i.val+d)) = n then
    h ▸ replaceBlock r i.val d (n-(i.val+d)) (h.symm ▸ ρ)
  else ρ

theorem refreshOn_eq {H : Product.State} (hh : IsSelfAdjoint (H n))
    (r : Bool) (i : Site d n) :
    refreshOn r d i (state (H n)) =
      interval (root H) r d n i * (interval (root H) r d n i)ᴴ := by
  have he (l k : ℕ) (h : l+d+k = n) :
      (h ▸ replaceBlock r l d k (h.symm ▸ state (H n)) : Physical n) =
        (h ▸ replaced (root H) r l d k : Physical n) *
        (h ▸ replaced (root H) r l d k : Physical n)ᴴ := by
    subst n
    rw [replaced_eq, root_eq _ hh]
  unfold refreshOn interval
  split
  next h => exact he _ _ h
  next => exact (root_eq H hh).symm

theorem refreshOn_empty (r : Bool) (i : Site 0 n) (ρ : Physical n) :
    refreshOn r 0 i ρ = ρ := by
  let : Unique (Bits 0) := ⟨⟨fun _ => false⟩,fun _ => funext fun j => Fin.elim0 j⟩
  have hu (j k : Bits 0) : Matrix.single j k (1 : ℂ) = 1 := by
    ext a b
    rw [Subsingleton.elim a j,Subsingleton.elim b j,Subsingleton.elim k j]
    simp
  have he (l k : ℕ) (h : l+0+k = n) :
      (h ▸ replaceBlock r l 0 k (h.symm ▸ ρ) : Physical n) = ρ := by
    subst n
    simp only [replaceBlock,unitBlock,pow_zero,inv_one,Fintype.sum_unique,hu,join_one,
      conjTranspose_one,one_mul,mul_one,one_smul]
  unfold refreshOn
  split
  next h => exact he _ _ h
  next => rfl

/-- The insertion D_I has expectation one. Subtract the approximation
to the centred observable from the identity to approximate D_I itself. -/
theorem gibbs_refresh_insertion (b z Δ : ℝ) (r : Bool) (R : ℕ) (hd : d ≤ n)
    (i : Site d n) :
    let H := freeExponent b z Δ
    let S := root H n
    let D := S⁻¹ * refreshOn r d i (state (H n)) * S⁻¹
    let Y := 1 - short b z Δ r d R n i
    mean (H n) D = 1 ∧ LocalObservable r d R n i Y ∧
      ‖D - Y‖ ≤ errorSize (controlSize b z Δ d) d R := by
  have hh := free_self b z Δ n
  obtain ⟨_,he,hA⟩ := short_estimates b z Δ r d R n hd i
  dsimp only
  rw [refreshOn_eq hh, ← insertion, insertion_eq hh]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [mean,Matrix.mul_sub,Matrix.mul_one,trace_sub,mean_one hh,centred_mean hh,sub_zero]
  · exact fun p hp hn a c => (Commute.one_left _).sub_left (hA.1 p hp hn a c)
  · exact (Commute.one_right _).sub_right hA.2
  · rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact he

/-- Spatial averaging and the free-end density matrix in the order
used in (3.4). The two orientations enumerate the same intervals. -/
theorem gibbs_local_refresh (b z Δ : ℝ) (r : Bool) (d : ℕ) :
    Tendsto (fun n : ℕ =>
      let ρ := state (freeExponent b z Δ n)
      traceNorm ((((n-d+1 : ℕ):ℂ))⁻¹ • (∑ i : Site d n, refreshOn r d i ρ) - ρ))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with h | hd
  · subst d
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [refreshOn_empty,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (n-0) :
        (((n-0+1 : ℕ) : ℂ)) ≠ 0),one_smul,sub_self,traceNorm,CFC.abs_zero,trace_zero,
      Complex.zero_re]
  have hv := variance_limit (from_intervals (gibbs_interval_decay b z Δ) r d hd)
  refine (refresh_limit (free_self b z Δ) hv).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  simp_rw [refreshOn_eq (free_self b z Δ n)]
  rw [Gibbs.difference,root_eq _ (free_self b z Δ n),average,traceNorm,traceNorm,
    ← CFC.abs_neg,neg_sub]

#print axioms refreshOn_eq
#print axioms refreshOn_empty
#print axioms gibbs_refresh_insertion
#print axioms gibbs_local_refresh

end XXZ.AnnalsGibbs.Original
end

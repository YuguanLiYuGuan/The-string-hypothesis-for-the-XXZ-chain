import AFTail

/- Annals final 3.1(ii). Specialize to arbitrary cuts in the actual
chain. Based on AnnalsGibbs/BondLocal.lean and FnCountCut.supported_terms.
The field at a site whose outgoing bond was removed is a singleton. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product NormedSpace Gibbs.Bond
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 900000
variable {N : ℕ} (b z Δ : ℝ) (cuts : Finset ℕ)

def cutPiece (N : ℕ) (i : ℤ) :=
  term b z Δ N (if i.toNat+1 ∈ cuts then i.toNat+1 else 0) i

theorem cutPiece_sum :
    ∑ i ∈ indices N, cutPiece b z Δ cuts N i =
      ∑ j ∈ range N, (field z N j + if j+1 < N ∧ j+1 ∉ cuts
        then pair b Δ 0 N j (j+1) else 0) := by
  have he : Function.Injective (fun i : ℕ => (i:ℤ)) := by
    intro i j h
    change (i:ℤ) = (j:ℤ) at h
    omega
  unfold indices
  rw [sum_image he.injOn]
  apply sum_congr rfl
  intro j _
  by_cases hj : j+1 ∈ cuts <;> simp [cutPiece, term, masked,hj]

def keepPhysical (N : ℕ) (s : Finset ℤ) (ℓ : ℕ) : Finset ℤ :=
  (indices N).filter fun i =>
    (∃ x ∈ s, |i-x| ≤ (ℓ : ℤ)) ∧
    (i.toNat+1 < N ∧ i.toNat+1 ∉ cuts → ∃ x ∈ s, |i+1-x| ≤ (ℓ : ℤ))

theorem cut_comm_tail (k : ℕ) (f g : ℕ → ℤ) (s : Finset ℤ)
    (hs : s = (range k).biUnion fun i => Icc (f i) (g i))
    {V : Physical N} (hV : ∀ i : ℕ, (i:ℤ) ∉ s → Away V i)
    (τ : ℂ) (ℓ : ℕ) :
    let d := ∑ i ∈ range k, (g i + 1 - f i).toNat
    let U := fun c : Finset ℤ =>
      exp (τ • ∑ i ∈ c, cutPiece b z Δ cuts N i) * V *
        exp ((-τ) • ∑ i ∈ c, cutPiece b z Δ cuts N i)
    ‖U (indices N) - U (keepPhysical cuts N s ℓ)‖ ≤
      factorialSum k d (ℓ+1) (2 * size b z Δ * ‖τ‖) ‖V‖ ∧
    ‖U (indices N)‖ ≤ factorialSum k d 0 (2 * size b z Δ * ‖τ‖) ‖V‖ := by
  refine comm_tail (T:=cutPiece b z Δ cuts N) k f g hs (filter_subset _ _)
    (fun i hi hx hy => mem_filter.mpr ⟨hi,hx,fun _ => hy⟩) ?_ ?_ (size_nonneg b z Δ)
    (fun i _ => term_norm b z Δ N _ i) τ
  · exact fun i hi hn => supported_terms b z Δ _ hV i hi hn
  · intro i hi j hj h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    rw [lt_abs] at h
    simp only [cutPiece,term,Int.toNat_natCast]
    apply masked_comm
    · apply masked_away <;> omega
    · apply masked_away <;> omega

#print axioms cutPiece_sum
#print axioms cut_comm_tail
end XXZ.AnnalsGibbs.Original.Growth
end

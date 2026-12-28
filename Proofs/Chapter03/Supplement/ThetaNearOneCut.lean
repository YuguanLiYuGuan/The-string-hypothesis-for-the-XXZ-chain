import AFTheta

/- Annals final 3.1(iii). The cut is at (c-1,c). Keep the field
at every site in the window, including the last one. Keep an uncut
pair only when both sites belong to the window. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product Gibbs.Bond
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1050000

def endsOfCut (c : ℕ) : Finset ℤ := {((c-1:ℕ):ℤ), (c:ℤ)}

def inside (c ℓ i : ℕ) : Prop := ∃ x ∈ endsOfCut c, |(i:ℤ)-x| ≤ (ℓ:ℤ)

def localExponent (b z Δ : ℝ) (N c ℓ : ℕ) : Physical N :=
  ∑ i ∈ range N, ((if inside c ℓ i then field z N i else 0) +
    if i+1 < N ∧ i+1 ≠ c ∧ inside c ℓ i ∧ inside c ℓ (i+1)
    then pair b Δ 0 N i (i+1) else 0)

variable (b z Δ : ℝ) (N c ℓ : ℕ)


def windowCuts (N c ℓ : ℕ) := insert c ((range (N+1)).filter (fun j => ¬inside c ℓ j))
def windowSites (N c ℓ : ℕ) := (indices N).filter fun i => inside c ℓ i.toNat
def windowInner (N c ℓ : ℕ) := (windowSites N c ℓ).filter fun i => inside c ℓ (i.toNat+1)

theorem sum_window :
    ∑ i ∈ windowSites N c ℓ, cutPiece b z Δ (windowCuts N c ℓ) N i =
      localExponent b z Δ N c ℓ := by
  have he : Function.Injective (fun i : ℕ => (i:ℤ)) := by
    intro i j h
    change (i:ℤ) = (j:ℤ) at h
    omega
  unfold windowSites indices localExponent
  rw [sum_filter, sum_image he.injOn]
  refine sum_congr rfl fun i hi => ?_
  simp only [cutPiece, Int.toNat_natCast, term, masked]
  have h : i+1 < N+1 := Nat.succ_lt_succ (mem_range.mp hi)
  by_cases hx : inside c ℓ i
  · by_cases hy : inside c ℓ (i+1) <;> by_cases hj : i+1 = c <;>
      simp [windowCuts, h, hx, hy, hj, show i < N from mem_range.mp hi] at *
  · simp [hx]

def costLocal (b z Δ : ℝ) :=
  total 2 8 (size b z Δ) (size b z Δ) * Real.exp (total 2 4 (size b z Δ) (size b z Δ) + 1)

theorem controls_window {a : Finset ℤ} (cuts : Finset ℕ)
    (hc : cuts = {c} ∨ cuts = windowCuts N c ℓ)
    (ha : a ⊆ indices N) (hw : windowInner N c ℓ ⊆ a) :
    let V := freeExponent b z Δ N - cutExponent b z Δ N c
    let F := fun K : Physical N => evolve K (K + V) (2:ℝ)⁻¹
    ‖F (∑ i ∈ a, cutPiece b z Δ cuts N i) -
      F (∑ i ∈ windowInner N c ℓ, term b z Δ N c i)‖ ≤ costLocal b z Δ * (2:ℝ)⁻¹^ℓ := by
  intro V F
  have hd : (endsOfCut c).card ≤ 2 := card_insert_le _ _ |>.trans (by simp)
  have hm : (outer (endsOfCut c)).card ≤ 4 := by
    refine (card_le_card sdiff_subset).trans ?_
    exact (card_union_le _ _).trans ((Nat.add_le_add hd (card_image_le.trans hd)).trans (by decide))
  have hV : ‖V‖ ≤ size b z Δ := by
    unfold V
    rw [Bond.difference]
    split
    · exact (pair_norm _ _ _ _ _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [norm_zero]; exact size_nonneg b z Δ
  have hsup : ∀ j : ℕ, (j:ℤ) ∉ endsOfCut c → Away V j := by
    intro j hj x y
    simp only [endsOfCut,mem_insert,mem_singleton] at hj
    unfold V
    rw [Bond.difference]
    split
    · exact pair_away (by omega) (by omega) b Δ 0 x y
    · exact Commute.zero_left _
  have ht : keeps a (windowInner N c ℓ) (endsOfCut c) ℓ := by
    intro i hi hi1 hi2
    have hn := ha hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨j,hj,rfl⟩,?_⟩,?_⟩
    · simpa only [inside,Int.toNat_natCast] using hi1
    · simpa only [inside,Int.toNat_natCast,Nat.cast_add,Nat.cast_one] using hi2
  have hl : localOn a (cutPiece b z Δ cuts N) (endsOfCut c) V :=
    fun i hi hn => supported_terms b z Δ _ hsup i (ha hi) hn
  have hs : separated a (cutPiece b z Δ cuts N) := by
    intro i hi j hj h
    obtain ⟨u,_,rfl⟩ := mem_image.mp (ha hi)
    obtain ⟨v,_,rfl⟩ := mem_image.mp (ha hj)
    rw [lt_abs] at h
    simp only [cutPiece,term,Int.toNat_natCast]
    apply masked_comm
    · apply masked_away <;> omega
    · apply masked_away <;> omega
  have hu := evolve_radius hw ht hl hs (size_nonneg b z Δ) (fun i _ => term_norm b z Δ N _ i) hV hd hm
  have he : (∑ i ∈ windowInner N c ℓ, cutPiece b z Δ cuts N i) =
      ∑ i ∈ windowInner N c ℓ, term b z Δ N c i := by
    refine sum_congr rfl fun i hi => ?_
    have h := (mem_filter.mp hi).2
    have eq : i.toNat+1 ∈ cuts ↔ i.toNat+1 = c := by
      rcases hc with rfl|rfl <;> simp [windowCuts,h]
    simp only [cutPiece,term,masked,eq]
    by_cases he : i.toNat+1 = c <;> simp [he]
  simp only [he] at hu
  exact hu

theorem theta_window :
    let K := cutExponent b z Δ N c
    let H := freeExponent b z Δ N
    let Kr := localExponent b z Δ N c ℓ
    let Hr := Kr + (H-K)
    ‖half (-K) * half H - half (-Kr) * half Hr‖ ≤
      2 * costLocal b z Δ * (2:ℝ)⁻¹^ℓ := by
  have h1 := controls_window b z Δ N c ℓ {c} (Or.inl rfl) (Subset.refl (indices N))
    ((filter_subset _ _).trans (filter_subset _ _))
  have h2 := controls_window b z Δ N c ℓ (windowCuts N c ℓ) (Or.inr rfl)
    (show windowSites N c ℓ ⊆ indices N from filter_subset _ _) (filter_subset _ _)
  have e : ∑ i ∈ indices N, cutPiece b z Δ {c} N i = cutExponent b z Δ N c := by
    rw [cutPiece_sum]
    simp only [mem_singleton,cutExponent,masked]
  rw [e] at h1
  rw [sum_window] at h2
  have eq : cutExponent b z Δ N c + (freeExponent b z Δ N - cutExponent b z Δ N c) =
      freeExponent b z Δ N := by abel
  simp only [eq] at h1
  dsimp only at h2 ⊢
  rw [norm_sub_rev] at h2
  rw [mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

#print axioms controls_window
#print axioms theta_window
end XXZ.AnnalsGibbs.Original.Growth
end

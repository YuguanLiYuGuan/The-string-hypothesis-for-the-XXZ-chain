import AnnalsGibbs.BondSplit

/-! With a field at each site and a field-only final term,
at most four terms meet two specified sites. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

variable (b z Δ : ℝ)

def size := |z| + pairBound b Δ

theorem pairBound_nonneg : 0 ≤ pairBound b Δ := by
  unfold pairBound
  positivity

theorem size_nonneg : 0 ≤ size b z Δ :=
  add_nonneg (abs_nonneg z) (pairBound_nonneg b Δ)

theorem masked_norm (N c i : ℕ) : ‖masked b z Δ N c i‖ ≤ size b z Δ := by
  unfold masked size
  refine (norm_add_le _ _).trans (add_le_add (field_norm z N i) ?_)
  split
  · exact pair_norm _ _ _ _ _ _
  · rw [norm_zero]; exact pairBound_nonneg b Δ

theorem masked_away (c : ℕ) {i j : ℕ} (h : i ≠ j) (h' : i+1 ≠ j) :
    Away (masked b z Δ n c i) j := by
  intro a e
  unfold masked
  apply (field_away h z a e).add_left
  split
  · exact pair_away h h' b Δ 0 a e
  · exact Commute.zero_left _

theorem masked_comm {A : Physical n} {i : ℕ} (hi : Away A i) (hj : Away A (i+1)) (c : ℕ) :
    Commute A (masked b z Δ n c i) := by
  unfold masked
  apply (hi.field_comm z).add_right
  split
  · exact hi.pair_comm hj b Δ 0
  · exact Commute.zero_right _

theorem masked_star (n c i : ℕ) : star (masked b z Δ n c i) = masked b z Δ n c i := by
  rw [masked,star_add,field_star]
  split
  · rw [pair_star _ _ _ (by omega)]
  · rw [star_zero]

def indices (n : ℕ) := (range n).image (fun i : ℕ => (i:ℤ))
def term (n c : ℕ) (i : ℤ) := masked b z Δ n c i.toNat

theorem term_star (n c : ℕ) (i : ℤ) : star (term b z Δ n c i) = term b z Δ n c i :=
  masked_star _ _ _ _ _ _

theorem term_norm (n c : ℕ) (i : ℤ) : ‖term b z Δ n c i‖ ≤ size b z Δ :=
  masked_norm _ _ _ _ _ _

theorem sum_term (n c : ℕ) : cutExponent b z Δ n c = ∑ i ∈ indices n, term b z Δ n c i := by
  have he : Function.Injective (fun i : ℕ => (i:ℤ)) := by intro i j h; change (i:ℤ) = (j:ℤ) at h; omega
  unfold indices
  rw [sum_image he.injOn]
  simp only [term,Int.toNat_natCast,cutExponent]

theorem term_commute {i j : ℤ} (c : ℕ) (hi : i ∈ indices n) (hj : j ∈ indices n)
    (h : 1 < |i-j|) : Commute (term b z Δ n c i) (term b z Δ n c j) := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  rw [lt_abs] at h
  simp only [term,Int.toNat_natCast]
  apply masked_comm
  · apply masked_away <;> omega
  · apply masked_away <;> omega

def near (x y : ℕ) : Finset ℤ := {(x:ℤ)-1,(x:ℤ),(y:ℤ)-1,(y:ℤ)}

theorem near_card (x y : ℕ) : (near x y).card ≤ 4 := by
  unfold near
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le _ _).trans (by simp)

theorem local_of_two_sites {H : Physical n} {C : ℝ} (c x y : ℕ)
    (hc : 16*size b z Δ ≤ C)
    (hv : ‖H - cutExponent b z Δ n c‖ ≤ C)
    (ha : ∀ k, x ≠ k → y ≠ k → Away (H - cutExponent b z Δ n c) k) :
    LocalCut (cutExponent b z Δ n c) H C := by
  refine ⟨hv,indices n,near x y,term b z Δ n c,size b z Δ,size_nonneg b z Δ,?_,
    sum_term _ _ _ _ _,fun i _ => term_norm _ _ _ _ _ _,
    fun _ hi _ hj => term_commute b z Δ c hi hj,?_⟩
  · have hm : ((near x y).card:ℝ) ≤ 4 := by exact_mod_cast near_card x y
    exact (mul_le_mul_of_nonneg_right (by linarith : 4*((near x y).card:ℝ) ≤ 16)
      (size_nonneg b z Δ)).trans hc
  · intro i hi hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    simp only [near,mem_insert,mem_singleton] at hn
    simp only [term,Int.toNat_natCast]
    apply masked_comm
    · apply ha <;> omega
    · apply ha <;> omega

theorem cut_local (n c : ℕ) {C : ℝ} (hc : 16*size b z Δ ≤ C) :
    LocalCut (cutExponent b z Δ n c) (freeExponent b z Δ n) C := by
  apply local_of_two_sites b z Δ c (c-1) c hc
  · rw [difference]
    have h₁ := size_nonneg b z Δ
    have h₂ : pairBound b Δ ≤ size b z Δ := le_add_of_nonneg_left (abs_nonneg _)
    split
    · exact (pair_norm _ _ _ _ _ _).trans (by linarith)
    · rw [norm_zero]; linarith
  · intro k hk hk'
    rw [difference]
    split
    · exact pair_away hk hk' b Δ 0
    · exact fun _ _ => Commute.zero_left _

theorem free_cut (o : Bool) (n d : ℕ) {C : ℝ} (hc : 16*size b z Δ ≤ C) :
    LocalCut (splitExponent o (freeExponent b z Δ n) (freeExponent b z Δ d))
      (freeExponent b z Δ (n+d)) C := by
  rw [split_eq]
  exact cut_local _ _ _ _ _ hc

#print axioms term_commute
#print axioms term_star
#print axioms local_of_two_sites
#print axioms free_cut
end XXZ.AnnalsGibbs.Gibbs.Bond
end

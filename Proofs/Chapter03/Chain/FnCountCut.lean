import FnCountSeries
import AnnalsGibbs.BondEnds

/-! Terms with l extensions cannot meet a bond more than l steps
away from the bonds incident on the initial set s. The difference
of the actual exponentials is controlled by the two factorial tails. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

def reached (b s : Finset ℤ) (k : ℕ) :=
  ∀ i ∈ touching s, ∃ j ∈ b, |i-j| ≤ (k:ℤ)

theorem reached_step {b : Finset ℤ} {k : ℕ} {i : ℤ} (hi : i ∈ outer s)
    (h : reached b s k) : reached b (grow s i) (k+1) := by
  intro x hx
  by_cases ht : x ∈ touching s
  · obtain ⟨j,hj,e⟩ := h x ht
    exact ⟨j,hj,by omega⟩
  obtain ⟨j,hj,e⟩ := h i (mem_sdiff.mp hi).1
  refine ⟨j,hj,?_⟩
  simp only [touching_iff,grow,mem_insert] at ht hx
  rw [abs_le] at e ⊢
  grind

theorem unchanged {b : Finset ℤ} {k R l : ℕ} (h : reached b s k) (hl : k+l < R)
    (n : ℕ) : groupSum a T n l s V = groupSum (bonds a b R) T n l s V := by
  induction n generalizing s V k l with
  | zero => simp [groupSum,words]
  | succ n ih =>
    have aux (t : Finset ℤ) (ht : t ⊆ touching s) : bonds a b R ∩ t = a ∩ t := by
      apply Subset.antisymm (inter_subset_inter (filter_subset _ _) (Subset.refl _))
      intro i hi
      obtain ⟨ha,hit⟩ := mem_inter.mp hi
      obtain ⟨j,hj,e⟩ := h i (ht hit)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ha,j,hj,by omega⟩,hit⟩
    simp only [groupSum,words,aux (inner s) (fun _ hj =>
      touching_iff.mpr (.inl (inner_iff.mp hj).1)),aux (outer s) sdiff_subset]
    congr 1
    · exact sum_congr rfl fun _ _ => ih h hl
    · cases l with
      | zero => rfl
      | succ l =>
        simp only [delay]
        exact sum_congr rfl fun i hi => ih (reached_step (mem_inter.mp hi).2 h) (by omega)

def remainderBound (d M : ℕ) (x y : ℝ) (R : ℕ) :=
  ∑' l, row d M x y (l+R)

open Filter
open scoped Topology

theorem remainder_zero (d M : ℕ) (x y : ℝ) :
    Tendsto (remainderBound d M x y) atTop (𝓝 0) :=
  tendsto_sum_nat_add (row d M x y)

variable {J : ℝ} {d M : ℕ}

theorem truncate (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (hd : s.card ≤ d) (hm : (outer s).card ≤ M)
    (u : ℝ) (R : ℕ) :
    ‖conjugate (∑ i ∈ a, T i) V u - ∑ l ∈ range R, layer a T s V u l‖ ≤
      remainderBound d M (2*J*|u|) ‖V‖ R := by
  have hs := (hasSum_nat_add_iff' R).mpr (regroup h hr hJ ht u)
  have hg := (summable_nat_add_iff R).mpr
    (sum_extensions d M (2*J*|u|) ‖V‖).summable
  exact hs.norm_le_of_bounded hg.hasSum (fun l => norm_layer hJ ht hd hm u (l+R))

theorem distant_bonds (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (hd : s.card ≤ d) (hm : (outer s).card ≤ M)
    (u : ℝ) (R : ℕ) :
    ‖conjugate (∑ i ∈ a, T i) V u - conjugate (cutAt a (touching s) T R) V u‖ ≤
      2 * remainderBound d M (2*J*|u|) ‖V‖ R := by
  let c := bonds a (touching s) R
  have sub : c ⊆ a := filter_subset _ _
  have hc : localOn c T s V := fun i hi => h i (sub hi)
  have hv : separated c T := fun i hi j hj => hr i (sub hi) j (sub hj)
  have he : ∑ l ∈ range R, layer a T s V u l = ∑ l ∈ range R, layer c T s V u l := by
    refine sum_congr rfl fun l hl => tsum_congr fun n => ?_
    unfold coefficient
    have h0 : reached (touching s) s 0 := fun i hi => ⟨i,hi,by simp⟩
    rw [unchanged h0 (show 0+l < R by simpa using mem_range.mp hl) n]
  have h1 := truncate h hr hJ ht hd hm u R
  have h2 := truncate hc hv hJ (fun i hi => ht i (sub hi)) hd hm u R
  rw [he] at h1
  rw [norm_sub_rev] at h2
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

#print axioms unchanged
#print axioms remainder_zero
#print axioms truncate
#print axioms distant_bonds

open Gibbs.Bond

theorem supported_terms (b z Δ : ℝ) (c : ℕ) (hs : ∀ i : ℕ, (i:ℤ) ∉ s → Away V i) :
    localOn (indices N) (term b z Δ N c) s V := by
  intro i hi hn
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rw [touching_iff,not_or] at hn
  simp only [term,Int.toNat_natCast]
  exact masked_comm b z Δ (hs j hn.1) (hs (j+1) (by simpa using hn.2)) c

def sites (N c : ℕ) : Finset ℤ :=
  {0,((N-1:ℕ):ℤ),((c-1:ℕ):ℤ),(c:ℤ)}

theorem site_sizes (N c : ℕ) :
    (sites N c).card ≤ 4 ∧ (outer (sites N c)).card ≤ 8 := by
  have h : (sites N c).card ≤ 4 := by
    unfold sites
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (card_insert_le _ _).trans (by simp)
  refine ⟨h,(card_le_card sdiff_subset).trans ?_⟩
  exact (card_union_le _ _).trans ((Nat.add_le_add h (card_image_le.trans h)).trans (by decide))

variable (b z Δ gL gR φ : ℝ) (periodic : Bool) (N) (c : ℕ)

theorem perturbation_sites (i : ℕ) (hi : (i:ℤ) ∉ sites N c) :
    Away (exponent b z Δ gL gR φ periodic N - cutExponent b z Δ N c) i := by
  simp only [sites,mem_insert,mem_singleton] at hi
  rw [exponent,add_sub_right_comm,Bond.difference]
  intro x y
  apply Commute.add_left
  · split
    · exact pair_away (by omega) (by omega) b Δ 0 x y
    · exact Commute.zero_left _
  · unfold boundary
    split
    · split
      · exact pair_away (by omega) (by omega) b Δ φ x y
      · exact (field_away (by omega) _ x y).add_left (field_away (by omega) _ x y)
    · exact Commute.zero_left _

theorem perturbation_norm :
    ‖exponent b z Δ gL gR φ periodic N - cutExponent b z Δ N c‖ ≤
      size b z Δ + bound b z Δ gL gR := by
  rw [exponent,add_sub_right_comm,Bond.difference]
  refine (norm_add_le _ _).trans (add_le_add ?_ (boundary_norm _ _ _ _ _ _ _ _))
  split
  · exact (pair_norm _ _ _ _ _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [norm_zero]; exact size_nonneg _ _ _

/-- Simultaneously remove a bond and either the twisted bond or both
end fields. The estimate holds for arbitrary radius, uniformly in the length. -/
theorem xxz (u : ℝ) (R : ℕ) :
    let K := cutExponent b z Δ N c
    let A := exponent b z Δ gL gR φ periodic N - K
    let a := indices N
    let T := term b z Δ N c
    let s := sites N c
    let x := 2 * size b z Δ * |u|
    HasSum (layer a T s A u) (conjugate K A u) ∧
      (∀ l, ‖layer a T s A u l‖ ≤ row 4 8 x ‖A‖ l) ∧
      ‖conjugate K A u‖ ≤ total 4 8 x (size b z Δ + bound b z Δ gL gR) ∧
      ‖conjugate K A u - conjugate (cutAt a (touching s) T R) A u‖ ≤
        2 * remainderBound 4 8 x ‖A‖ R := by
  intro K A a T s x
  have hl : localOn a T s A :=
    supported_terms b z Δ c (perturbation_sites N b z Δ gL gR φ periodic c)
  have hr : separated a T := fun _ hi _ hj => term_commute b z Δ c hi hj
  have ht : ∀ i ∈ a, ‖T i‖ ≤ size b z Δ := fun i _ => term_norm b z Δ N c i
  have hj := size_nonneg b z Δ
  obtain ⟨hd,hm⟩ := site_sizes N c
  have hk : K = ∑ i ∈ a, T i := sum_term _ _ _ _ _
  rw [hk]
  refine ⟨regroup hl hr hj ht u,norm_layer hj ht hd hm u,?_,
    distant_bonds hl hr hj ht hd hm u R⟩
  refine (norm_conjugate hl hr hj ht hd hm u).trans ?_
  have hy : ‖A‖ ≤ size b z Δ + bound b z Δ gL gR :=
    perturbation_norm N b z Δ gL gR φ periodic c
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le)
    (Real.exp_pos _).le

#print axioms perturbation_sites
#print axioms perturbation_norm
#print axioms xxz
end XXZ.AnnalsGibbs.Original.Growth
end

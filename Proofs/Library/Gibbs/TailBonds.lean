import AnnalsGibbs.TailCompare

/-! Apply the comparison to a finite family of range-one bonds. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product Finset
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1300000

variable {n : ℕ} {a b : Finset ℤ} {T : ℤ → Physical n} {C J : ℝ}

def cutAt (a b : Finset ℤ) (T : ℤ → Physical n) (R : ℕ) :=
  ∑ j ∈ bonds a b R, T j

theorem bracket_sum (d : ℕ) (V : Physical n) (hv : V ∈ supported a b T d) :
    V * (∑ i ∈ a, T i) - (∑ i ∈ a, T i) * V = ∑ i ∈ bonds a b d, bracket T V i := by
  rw [mul_sum,sum_mul,← sum_sub_distrib]
  refine (sum_subset (filter_subset _ _) ?_).symm
  exact fun i hi hn => sub_eq_zero.mpr (hv i hi hn).eq

variable (hJ : 0 ≤ J) (hC : 4*b.card*J ≤ C)
    (hT : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hR : ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j))

include hJ hC hT hR

-- Keep the support spaces explicit in the decomposition of GibbsChain.
theorem bond_commutator :
    LocalCommutator (∑ j ∈ a, T j) C (supported a b T) := by
  intro d V hv
  have c0 : 0 ≤ C := le_trans (by positivity) hC
  have he := bracket_sum d V hv
  have hz (r : ℕ) : (0 : Physical n) ∈ supported a b T r :=
    fun i _ _ => Commute.zero_left _
  cases d with
  | zero =>
    have hb : bonds a b 0 = ∅ := by
      ext i
      simp [bonds,not_lt_of_ge (abs_nonneg _)]
    exact ⟨0,hz 0,0,hz 1,by simpa [hb] using he,by simp,by
      simpa only [norm_zero] using mul_nonneg c0 (norm_nonneg V)⟩
  | succ d =>
    have hsub : bonds a b d ⊆ bonds a b (d+1) := by
      intro i hi
      obtain ⟨ha,j,hj,hj'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ha,j,hj,by omega⟩
    refine ⟨_,support_step hR hv (Subset.rfl (s:=bonds a b d)) le_rfl,
      _,support_step hR hv (sdiff_subset (s:=bonds a b (d+1)) (t:=bonds a b d)) (by omega),
      by rw [he,add_comm (∑ j ∈ bonds a b d, bracket T V j),sum_sdiff hsub],?_,?_⟩
    · refine (sum_bracket_bound (T:=T) (fun j hj => hT j (mem_filter.mp hj).1) V).trans ?_
      have hb : ((bonds a b d).card : ℝ) ≤ (b.card:ℝ) * (2*((d:ℝ)+1)) := by
        exact_mod_cast (count_inner a b d).trans (Nat.mul_le_mul_left _ (by omega))
      rw [Nat.cast_succ]
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * J * ‖V‖)).trans
        (by convert! mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
              (by positivity : 0 ≤ (d:ℝ)+1)) (norm_nonneg V) using 1; ring)
    · refine (sum_bracket_bound (T:=T) (fun j hj =>
        hT j (mem_filter.mp (mem_sdiff.mp hj).1).1) V).trans ?_
      have hb : ((bonds a b (d+1) \ bonds a b d).card : ℝ) ≤ (b.card:ℝ) * 2 :=
        by exact_mod_cast count_edge a b d
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * J * ‖V‖)).trans
        (by convert! mul_le_mul_of_nonneg_right hC (norm_nonneg V) using 1; ring)

theorem cut_estimate (R d : ℕ) (V : Physical n) (hv : V ∈ supported a b T d)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
    ‖conjugate (cutAt a b T R) V u‖ ≤ ‖V‖ * majorant C d u := by
  have sub : bonds a b R ⊆ a := filter_subset _ _
  have hs := bond_commutator hJ hC (T:=T) (a:=bonds a b R)
    (fun i hi => hT i (sub hi)) (fun i hi j hj => hR i (sub hi) j (sub hj))
  have hmem : V ∈ supported (bonds a b R) b T d := by
    intro i hi hn
    exact hv i (sub hi) (fun h => hn (mem_filter.mpr ⟨hi,(mem_filter.mp h).2⟩))
  simpa only [cutAt,one_mul] using uniform_conjugate (le_trans (by positivity) hC) hs d V hmem u hu

theorem cut_tail (R d : ℕ) (V : Physical n) (hv : V ∈ supported a b T d)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
    ‖conjugate (∑ i ∈ a, T i) V u - conjugate (cutAt a b T R) V u‖ ≤
      tailWeight R d * ‖V‖ * majorant (2*C) d u := by
  have hs := bond_commutator hJ hC hT hR
  have hag : ∀ e < R, ∀ X ∈ supported a b T e,
      X * (∑ i ∈ a, T i) - (∑ i ∈ a, T i) * X = X * cutAt a b T R - cutAt a b T R * X := by
    intro e he X hx
    rw [bracket_sum e X hx,cutAt,mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_subset ?_ ?_
    · intro i hi
      obtain ⟨ha,j,hj,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ha,j,hj,by omega⟩
    · exact fun i hi hn => sub_eq_zero.mpr (hx i (mem_filter.mp hi).1 hn).eq
  have hf := uniform_tail (le_trans (by positivity) hC) hs (cut_estimate hJ hC hT hR R) hag
  simpa only [one_mul] using hf d V hv u hu

#print axioms cut_tail
#print axioms cut_estimate
#print axioms bracket_sum
#print axioms bond_commutator
end XXZ.AnnalsGibbs.Gibbs
end

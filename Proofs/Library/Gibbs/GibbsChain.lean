import AnnalsGibbs.GibbsBonds

/-! All estimates are uniform in chain length. The bound C controls
the size of the perturbation and four times the number of exceptional
bonds times the maximum bond norm. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product Finset
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1250000
variable {n : ℕ} {C : ℝ} {K H : Physical n}

def LocalCut (K H : Physical n) (C : ℝ) : Prop :=
  ‖H - K‖ ≤ C ∧ ∃ (a b : Finset ℤ) (T : ℤ → Physical n) (J : ℝ),
    0 ≤ J ∧ 4*b.card*J ≤ C ∧ K = ∑ i ∈ a, T i ∧
    (∀ i ∈ a, ‖T i‖ ≤ J) ∧
    (∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j)) ∧
    (∀ i ∈ a, i ∉ b → Commute (H-K) (T i))

theorem LocalCut.perturbation (h : LocalCut K H C) : LocalPerturbation K H C 1 := by
  obtain ⟨hV,a,b,T,J,hJ,hC,hK,hT,hR,hP⟩ := h
  refine ⟨hV,supported a b T,?_,?_⟩
  case refine_2 =>
    intro i hi hn
    exact hP i hi fun h => hn (mem_filter.mpr ⟨hi,i,h,by simp⟩)
  intro d V hv
  have he : V * K - K * V = ∑ i ∈ bonds a b d, bracket T V i := by
    rw [hK,mul_sum,sum_mul,← sum_sub_distrib]
    refine (sum_subset (filter_subset _ _) ?_).symm
    exact fun i hi hn => sub_eq_zero.mpr (hv i hi hn).eq
  have hz (r : ℕ) : (0 : Physical n) ∈ supported a b T r :=
    fun i _ _ => Commute.zero_left _
  cases d with
  | zero =>
    have hb : bonds a b 0 = ∅ := by
      ext i
      simp [bonds,not_lt_of_ge (abs_nonneg _)]
    exact ⟨0,hz 0,0,hz 1,by simpa [hb] using he,by simp,by
      simpa only [norm_zero] using mul_nonneg ((norm_nonneg _).trans hV) (norm_nonneg V)⟩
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

def uniformCost (C : ℝ) := C * majorant C 1 (2:ℝ)⁻¹

theorem LocalCut.bound (h : LocalCut K H C) :
    ∀ w ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, ‖interaction K H w‖ ≤ uniformCost C :=
  interaction_bound h.perturbation

#print axioms LocalCut.perturbation
#print axioms LocalCut.bound
end XXZ.AnnalsGibbs.Gibbs
end

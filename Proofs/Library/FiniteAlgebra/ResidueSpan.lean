import XXZ.PhaseThreeResidueBasis

/-! The same lifts span for the leading forms and for the complete
polynomials. We decrease the weighted degree at each replacement. -/
noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37.WeightedMap
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ ℂ

omit [Fintype σ] in
theorem component_mul_high {w : σ → ℕ} {d k : ℕ} {q : A}
    (hq : IsWeightedHomogeneous w q d) (a : A) (hk : k < d) :
    weightedHomogeneousComponent w k (a*q) = 0 := by
  rw [← piece_sum (in_piece w a),Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  exact ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul hq
    ).weightedHomogeneousComponent_ne _ (by omega)

theorem residue_span (q f : σ → A) (w d : σ → ℕ) (hd : ∀ i, 0 < d i)
    (hq : ∀ i, IsWeightedHomogeneous w (q i) (d i))
    (he : ∀ i, f i = (∑ j ∈ Finset.range (d i), weightedHomogeneousComponent w j (f i)) + q i)
    (b : ι → A) (hb : ∀ i, ∃ k, IsWeightedHomogeneous w (b i) k)
    (hsp : Submodule.span ℂ (Set.range (modIdeal q ∘ b)) = ⊤) :
    ⊤ ≤ Submodule.span (ring f) (Set.range b) := by
  let V := Submodule.span (ring f) (Set.range b)
  have hin (k : ℕ) (p : A) (hp : IsWeightedHomogeneous w p k) : p ∈ V := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      obtain ⟨u,a,ha⟩ := residue_decompose q b hsp p
      have heq := congrArg (weightedHomogeneousComponent w k) ha
      rw [hp.weightedHomogeneousComponent_same,map_add,map_sum,map_sum] at heq
      rw [heq]
      apply V.add_mem
      · refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        obtain ⟨l,hl⟩ := hb i
        by_cases hk : k = l
        · rw [hk,hl.weightedHomogeneousComponent_same]
          exact Submodule.smul_of_tower_mem V (u i) (Submodule.subset_span (Set.mem_range_self i))
        rw [hl.weightedHomogeneousComponent_ne k hk,smul_zero]
        exact V.zero_mem
      · refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : d i ≤ k
        · rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hq i) hi]
          let r := weightedHomogeneousComponent w (k-d i) (a i)
          have hr : IsWeightedHomogeneous w r (k-d i) :=
            weightedHomogeneousComponent_isWeightedHomogeneous _ _
          have hv : r * f i ∈ V := by
            rw [mul_comm]
            exact V.smul_mem (⟨f i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : ring f)
              (ih (k-d i) (by have := hd i;omega) r hr)
          rw [he i,mul_add] at hv
          have hl : r * (∑ j ∈ Finset.range (d i), weightedHomogeneousComponent w j (f i)) ∈ V := by
            rw [Finset.mul_sum]
            refine Submodule.sum_mem _ fun j hj => ?_
            exact ih (k-d i+j) (by rw [Finset.mem_range] at hj; omega) _
              (hr.mul (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
          exact (V.add_mem_iff_right hl).mp hv
        rw [component_mul_high (hq i) _ (lt_of_not_ge hi)]
        exact V.zero_mem
  intro p _
  rw [← piece_sum (in_piece w p)]
  exact Submodule.sum_mem _ fun _ _ => hin _ _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)

end XXZ.Step37.WeightedMap

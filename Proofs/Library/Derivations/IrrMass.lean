import AFOIrrL1

/-! Proposition 4.11, Step 3. Pass finite sums to the limit using the
L¹ result obtained from tightness. For z < 0 use the uniform weighted tail,
including both terminal species. At zero field use the switch estimate. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem sp_ordinary {N : ℕ∞} (hN : IsLen α N) (b z : ℝ) {j : ℕ}
    (hj : ((j+1:ℕ):ℕ∞) < N) :
    spE N α b z j = (row α (j+1)).u * ∫ x, (particles α b z (j+1)).fn x := by
  have e : rhoE N α b z (j+1) = (particles α b z (j+1)).fn := by
    funext x
    have h := holes_eq hN b z (Nat.succ_pos j) hj.le x
    rw [holes, ite_eq_right hj.ne, add_zero] at h
    change _ = TE α b z (j+1) x - (hole α b z (j+1)).fn x
    rw [← h, sub_sub_cancel]
  exact (show spE N α b z j =
    (row α (j+1)).u * ∫ x, rhoE N α b z (j+1) x from spc_lt hj).trans (by rw [e])

theorem sp_limit (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) (j : ℕ) :
    Tendsto (fun n => spE (len (a n)) (a n) b z j) atTop (𝓝 (spE ⊤ α b z j)) := by
  have hl := (local_and_l1 hL ha0 ha2 ha b z (Nat.succ_pos j)).2.2.2.2.2.2
  have h : Tendsto (fun n => ∫ x, (particles (a n) b z (j+1)).fn x)
      atTop (𝓝 (∫ x, (particles α b z (j+1)).fn x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
    rw [← integral_sub (particles (a n) b z (j+1)).integrable
      (particles α b z (j+1)).integrable]
    exact norm_integral_le_integral_norm _
  rw [sp_ordinary hL b z (ENat.natCast_lt_top (j+1))]
  refine (h.const_mul _).congr' ?_
  filter_upwards [row_reached hL ha0 ha2 ha (j+1),
    hL.inf.agree hL.le_half ha ha2 (j+1)] with n hn hn'
  rw [sp_ordinary (isLen_len (ha0 n) (ha2 n)) b z hn, hn'.u]

theorem mass_limit (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    Tendsto (fun n => nuE (len (a n)) (a n) b z) atTop (𝓝 (nuE ⊤ α b z)) := by
  have hN := fun n => isLen_len (ha0 n) (ha2 n)
  have hS (t : ℕ) : Tendsto (fun n => ∑ j ∈ Finset.range t, spE (len (a n)) (a n) b z j)
      atTop (𝓝 (∑ j ∈ Finset.range t, spE ⊤ α b z j)) :=
    tendsto_finsetSum (Finset.range t) fun j _ => sp_limit hL ha0 ha2 ha b z j
  have hs : Tendsto (fun t => ∑ j ∈ Finset.range t, spE ⊤ α b z j) atTop (𝓝 (nuE ⊤ α b z)) :=
    (spE_summable hL b z).hasSum.tendsto_sum_nat
  rcases hz.lt_or_eq with hn | rfl
  · obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
    have hy : 0 < -z := neg_pos.mpr hn
    refine tendsto_of_tail (η := fun t => Real.exp C * C / (1 - Real.exp (- -z)) * tailB α (-z) t)
      hS (fun t => ?_) (by simpa using (tailB_tendsto hL hy).const_mul _) hs
    filter_upwards [hL.inf.agree hL.le_half ha ha2 t] with n h
    have hd (i : ℕ) := (norm_bounds (ha0 n) (ha2 n) b z i).1.trans (hC n)
    have hb : bdC (a n) ≤ C := (show bdC (a n) ≤ bdD (a n) b from
      le_mul_of_one_le_left (bdC_pos _).le (by linarith [abs_nonneg (ampl (a n) b)])).trans (hC n)
    have hu := nu_tail (hN n) hy (show z ≤ - -z by simp) hd hb t
    rw [show tailB (a n) (-z) t = tailB α (-z) t by unfold tailB; rw [h.v]] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact sub_le_iff_le_add'.mpr hu.2
  · rw [nuE_zero hL b] at hs ⊢
    exact tendsto_of_lower hS (.of_forall fun n => nuE_le (hN n) b le_rfl)
      (.of_forall fun n t => (spE_summable (hN n) _ _).sum_le_tsum _
        fun j _ => spE_nonneg (hN n) _ _ j) hs

#print axioms sp_ordinary
#print axioms sp_limit
#print axioms mass_limit
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end

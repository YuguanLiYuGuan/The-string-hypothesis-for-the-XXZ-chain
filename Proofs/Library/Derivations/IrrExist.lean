import AFOIrrMain

/-! Existence from finite solutions. Choose rational angles in (0,1/2) and
form the infinite solution from a locally uniform subsequential limit. -/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane Plane.IrrCompact

/-- The solution is obtained from a subsequence of genuinely finite tables.
The same bound applies to L∞ and L² in every row. -/
theorem irrational_exists_by_compactness {α : ℝ}
    (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α) (b z : ℝ) :
    ∃ (l T H : ℕ → ℝ → ℝ) (C : ℝ),
      Equil α b z l T H ∧
      (∀ j, 1 ≤ j → Reached α (j+1) ∧
        (∀ x, |l j x - l0P α z j| ≤ C) ∧
        eLpNorm (fun x => l j x - l0P α z j) 2 volume ≤ ENNReal.ofReal C) ∧
      ∃ a : ℕ → ℝ, (∀ n, 0 < a n ∧ a n < 1/2 ∧ ¬ Irrational (a n)) ∧
        Tendsto a atTop (𝓝 α) ∧
        ∀ j, 1 ≤ j → TendstoLocallyUniformly (fun n => (tot (a n) b z j).fn) (T j) atTop ∧
          TendstoLocallyUniformly (fun n => (hole (a n) b z j).fn) (H j) atTop := by
  have hL := inf_of_irrational h0 h.le hi
  have hd : Dense {x : ℝ | ¬ Irrational x} := by
    refine Rat.denseRange_cast.mono ?_
    rintro x ⟨q, rfl⟩
    exact Rat.not_irrational q
  have hx : α ∈ closure (Ioo 0 (1/2) ∩ {x : ℝ | ¬ Irrational x}) :=
    hd.open_subset_closure_inter isOpen_Ioo ⟨h0,h⟩
  obtain ⟨a,hq,ha⟩ := mem_closure_iff_seq_limit.mp hx
  have ha0 := fun n => (hq n).1.1
  have ha2 := fun n => (hq n).1.2.le
  obtain ⟨φ,W,U,V,hφ,hs,hc⟩ := finite_subsequence hL ha0 ha2 ha b z
  let T := Tlim α V
  let H := fun i => (row α i).σ • V i
  let l := fun i x => lP0 α z i + W i x
  obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
  have hn := fun n i => norm_bounds (ha0 (φ n)) (ha2 (φ n)) b z i
  have hW (i : ℕ) (hi : 1 ≤ i) (x : ℝ) : |l i x - l0P α z i| ≤ C := by
    unfold l
    rw [l0P_eq hL hi le_top, add_sub_cancel_left]
    exact le_of_tendsto (point (hc i hi).1 x).abs (.of_forall fun n =>
      ((dev (a (φ n)) b z i).abs_le_norm x).trans ((hn n i).1.trans (hC _)))
  have intT (i : ℕ) (hi : 1 ≤ i) : Integrable (T i) :=
    memLp_one_iff_integrable.mp ((fatou (F := fun n => tot (a (φ n)) b z i)
      (hc i hi).2.1 (fun n => (hn n i).2.1.trans (hC _)) le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hpos (i : ℕ) (hi : 1 ≤ i) (x : ℝ) : 0 ≤ T i x :=
    ge_of_tendsto (point (hc i hi).2.1 x)
      (.of_forall fun n => tot_nonneg (ha0 _) (ha2 _) b z i x)
  have sol : PlaneSol α ⊤ b z l (fun i => T i) (fun i => H i) := by
    have s := RSol.planeSol hL (fun t _ => hs t)
    have e : (fun i => (T i : ℝ → ℝ)) =
        (fun i x => (if i = 1 then sP α x else 0) + (row α i).σ * KB α ⊤ V i x) := by
      funext i x
      unfold T Tlim
      rw [add_apply, inA_apply hL.pos, one_mul]; rfl
    rw [e]
    exact s
  have hr (i : ℕ) : Reached α i :=
    (reached_iff h0 h.le i).mpr (by rw [← hL.eq_len]; exact le_top)
  refine ⟨l,fun i => T i,fun i => H i,C,?_, fun j hj => ⟨hr _,hW j hj,?_⟩,a ∘ φ,
    fun n => ⟨ha0 _,(hq _).1.2,(hq _).2⟩, ha.comp hφ.tendsto_atTop, fun j hj => ?_⟩
  · refine ⟨fun j hj _ x => ?_, fun j _ _ => measurable_const.add (W j).continuous.measurable,
      ⟨C, fun j hj _ => hW j hj⟩, fun j hj _ => intT j hj, fun j hj _ => hpos j hj⟩
    exact (Eq422_iff hL hj le_top b z _ _ _ x).mpr
      ⟨sol.nl j hj le_top x, sol.lin j hj le_top x, sol.hole j hj le_top x⟩
  · simp only [l, l0P_eq hL hj le_top, add_sub_cancel_left]
    exact fatou (F := fun n => dev (a (φ n)) b z j) (hc j hj).1
      (fun n => (hn n j).1.trans (hC _)) one_le_two
  · exact ⟨ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hc j hj).2.1,
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hc j hj).2.2⟩

#print axioms irrational_exists_by_compactness
end XXZ.AnnalsGibbs.TBA.Main
end

import AFOIrrUnique

/-! Identification of every subsequential limit and convergence of the full sequence.
No convergence theorem for the previous truncated equations is used. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem norm_bounds (h0 : 0 < α) (h2 : α ≤ 1/2) (b z : ℝ) (j : ℕ) :
    ‖dev α b z j‖ ≤ bdD α b ∧ ‖tot α b z j‖ ≤ bdD α b ∧ ‖hole α b z j‖ ≤ bdD α b := by
  have h : bdC α ≤ bdD α b :=
    le_mul_of_one_le_left (bdC_pos _).le (by linarith [abs_nonneg (ampl α b)])
  refine ⟨(dev_norm h0 h2 b z j).trans ?_, (tot_norm h0 h2 b z j).trans h,
    (hole_norm h0 h2 b z j).trans h⟩
  rw [← abs_ampl h0 h2]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ampl α b)]) (bdC_pos α).le

theorem identified_subsequence (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, 1 ≤ j →
      ConvOnCompacts (fun n => (dev (a (φ n)) b z j).fn) (dev α b z j).fn ∧
      ConvOnCompacts (fun n => (tot (a (φ n)) b z j).fn) (tot α b z j).fn ∧
      ConvOnCompacts (fun n => (hole (a (φ n)) b z j).fn) (hole α b z j).fn := by
  obtain ⟨φ,W,U,V,hφ,hs,hc⟩ := finite_subsequence hL ha0 ha2 ha b z
  let T := Tlim α V
  let H := fun i => (row α i).σ • V i
  obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
  have hn := fun n i => norm_bounds (ha0 (φ n)) (ha2 (φ n)) b z i
  have hW (i : ℕ) (hi : 1 ≤ i) : eLpNorm (W i) 2 volume ≤ ENNReal.ofReal C :=
    fatou (F := fun n => dev (a (φ n)) b z i) (hc i hi).1
      (fun n => (hn n i).1.trans (hC _)) one_le_two
  have intT (i : ℕ) (hi : 1 ≤ i) : Integrable (T i) :=
    memLp_one_iff_integrable.mp ((fatou (F := fun n => tot (a (φ n)) b z i)
      (hc i hi).2.1 (fun n => (hn n i).2.1.trans (hC _)) le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have intH (i : ℕ) (hi : 1 ≤ i) : Integrable (H i) :=
    memLp_one_iff_integrable.mp ((fatou (F := fun n => hole (a (φ n)) b z i)
      (hc i hi).2.2 (fun n => (hn n i).2.2.trans (hC _)) le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hpos (i : ℕ) (hi : 1 ≤ i) (x : ℝ) : 0 ≤ T i x :=
    ge_of_tendsto (point (hc i hi).2.1 x)
      (.of_forall fun n => tot_nonneg (ha0 _) (ha2 _) b z i x)
  have sol : PlaneSol α ⊤ b z (fun i x => lP0 α z i + W i x)
      (fun i => T i) (fun i => H i) := by
    have s := RSol.planeSol hL (fun t _ => hs t)
    have e : (fun i => (T i : ℝ → ℝ)) =
        (fun i x => (if i = 1 then sP α x else 0) + (row α i).σ * KB α ⊤ V i x) := by
      funext i x
      unfold T Tlim
      rw [add_apply, inA_apply hL.pos, one_mul]; rfl
    rw [e]
    exact s
  have eW := identify_w hL hW sol
  have eqH (i : ℕ) (hi : 1 ≤ i) (x : ℝ) : H i x = qE α b z i x * T i x := by
    have h := sol.hole i hi le_top x
    rw [eW i hi] at h
    rw [qE_apply α b z hi]
    exact h
  refine ⟨φ,hφ, fun j hj => ?_⟩
  obtain ⟨eT,eH⟩ := identify_linear hL intT intH hpos
    (fun i hi => sol.lin i hi le_top) eqH hj
  rw [← eW j hj, ← eT, ← eH]
  exact hc j hj

theorem full_local (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ConvOnCompacts (fun n => (dev (a n) b z j).fn) (dev α b z j).fn ∧
    ConvOnCompacts (fun n => (tot (a n) b z j).fn) (tot α b z j).fn ∧
    ConvOnCompacts (fun n => (hole (a n) b z j).fn) (hole α b z j).fn := by
  have h (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) := identified_subsequence hL
    (a := a ∘ p) (fun n => ha0 _) (fun n => ha2 _) (ha.comp hp) b z
  unfold ConvOnCompacts
  refine ⟨tendsto_of_subseq_tendsto (fun p hp => ?_),
    tendsto_of_subseq_tendsto (fun p hp => ?_), tendsto_of_subseq_tendsto (fun p hp => ?_)⟩
  · obtain ⟨φ,-,hh⟩ := h p hp
    exact ⟨φ, (hh j hj).1⟩
  · obtain ⟨φ,-,hh⟩ := h p hp
    exact ⟨φ, (hh j hj).2.1⟩
  · obtain ⟨φ,-,hh⟩ := h p hp
    exact ⟨φ, (hh j hj).2.2⟩

#print axioms norm_bounds
#print axioms identified_subsequence
#print axioms full_local
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end

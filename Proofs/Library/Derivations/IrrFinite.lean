import AFOIrrExtract

/-! Application of compactness to the finite solutions themselves, with varying angles.
The column at a fixed row eventually has both neighbours available. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α b z : ℝ} {a : ℕ → ℝ}

theorem bd_seq (h0 : 0 < α) (ha : Tendsto a atTop (𝓝 α)) (b : ℝ) :
    ∃ C, ∀ n, bdD (a n) b ≤ C := by
  have ht : Tendsto (fun n => bdD (a n) b) atTop (𝓝 (bdD α b)) := by
    have hc : ContinuousAt (fun c : ℝ => bdD c b) α := by
      unfold bdD bdC ampl
      fun_prop (disch := positivity)
    exact hc.tendsto.comp ha
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  exact ⟨C, fun n => hC (mem_range_self n)⟩

theorem all_bdd (h0 : 0 < α) (h2 : α ≤ 1/2) (b z : ℝ) {C : ℝ}
    (hC : bdD α b ≤ C) (i : ℕ) : ‖(solC α b z).1 i‖ ≤ C ∧ ‖(solC α b z).2.1 i‖ ≤ C ∧
      ‖(solC α b z).2.2 i‖ ≤ C := by
  have hs := solC_spec h0 h2 b z
  refine ⟨?_, (hs.Y_le i).trans hC, (hs.R_le i).trans hC⟩
  rw [← dev_fn h0 h2]
  refine le_trans ?_ hC
  refine (BoundedContinuousFunction.norm_le (bdD_nonneg α b)).mpr fun x => ?_
  refine (dev_le h0 h2 b z i x).trans ?_
  refine (mul_le_mul_of_nonneg_left (mj_apply_le h0 h2 i x) (abs_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ampl α b)]) (bdC_pos α).le

theorem transfer {F : ℕ → ℝ →ᵇ ℝ} {G : ℕ → C(ℝ,ℝ)} {g : ℝ →ᵇ ℝ}
    (h : Tendsto G atTop (𝓝 g.toContinuousMap))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, |F n x - G n x| ≤ δ) :
    ConvOnCompacts F g := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε),
    ha _ (half_pos hε)] with n hn hn' x hx
  have h1 : dist (G n x) (F n x) ≤ ε/2 := by rw [dist_comm, Real.dist_eq]; exact hn' x
  exact (dist_triangle (g.toContinuousMap x) (G n x) (F n x)).trans_lt (by linarith [hn x hx])

def Tlim (α : ℝ) (V : ℕ → ℝ →ᵇ ℝ) (i : ℕ) : ℝ →ᵇ ℝ :=
  inA α 1 i + (row α i).σ • KB α ⊤ V i

theorem total_compact (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) {V : ℕ → ℝ →ᵇ ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hk : ConvOnCompacts (fun n => KB α ⊤ (solC (a n) b z).2.2 i) (KB α ⊤ V i)) :
    ConvOnCompacts (fun n => (tot (a n) b z i).fn) (Tlim α V i) := by
  obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
  let G := fun n => Tlim α (solC (a n) b z).2.2 i
  have ht : ConvOnCompacts G (Tlim α V i) := by
    unfold ConvOnCompacts at hk ⊢
    exact (hk.const_smul (row α i).σ).const_add (inA α 1 i).toContinuousMap
  refine transfer ht fun δ hδ => ?_
  have ha' := inA_tendsto ha0 hL.pos ha (tendsto_const_nhds (x := (1:ℝ))) i
  have h1 := (ha'.sub_const (inA α 1 i)).norm
  have h2 := (hL.inf.kerDist_tendsto hL.pos hL.le_half ha ha2 i).mul_const C
  have h3 := h1.add h2
  rw [sub_self, norm_zero, zero_mul, add_zero] at h3
  have hall := (Filter.eventually_all_finite (Set.finite_Iic i)).mpr
    (fun j _ => hL.inf.agree hL.le_half ha ha2 j)
  filter_upwards [hall, h3.eventually (Iic_mem_nhds hδ)] with n hn hn' x
  have hj : (i:ℕ∞) < len (a n) := lt_len (isLen_len (ha0 n) (ha2 n))
    fun j _ hji => (hn j hji).d_pos
  have hr := fun j => ((solC_spec (ha0 n) (ha2 n) b z).R_le j).trans (hC n)
  have hkb := KB_sub_le (hn i (Set.mem_Iic.mpr le_rfl)) (fun _ => hn (i-1) (Set.mem_Iic.mpr (Nat.sub_le _ _))) hj
    (hr _) (hr _) (hr _)
  refine le_trans ?_ hn'
  rw [tot_fn (ha0 n) (ha2 n)]
  refine ((totB (a n) b z i - G n).norm_coe_le_norm x).trans ?_
  unfold totB G Tlim
  rw [ite_eq_left ⟨hi,hj.le⟩, (hn i (Set.mem_Iic.mpr le_rfl)).σ, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rcases sg_cases α i with h|h
  · simpa only [h, one_smul] using hkb
  · have hh (f : ℝ →ᵇ ℝ) : (-1 : ℝ) • f = -f := by
      ext y
      change (-1 : ℝ) * f y = - f y
      ring
    simp only [h, hh, neg_sub_neg]
    exact (norm_sub_rev _ _).le.trans hkb

theorem finite_subsequence (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) :
    ∃ (φ : ℕ → ℕ) (W U V : ℕ → ℝ →ᵇ ℝ), StrictMono φ ∧
      (∀ t, RSol α ⊤ b z t W U V) ∧
      ∀ i, 1 ≤ i →
        ConvOnCompacts (fun n => (dev (a (φ n)) b z i).fn) (W i) ∧
        ConvOnCompacts (fun n => (tot (a (φ n)) b z i).fn) (Tlim α V i) ∧
        ConvOnCompacts (fun n => (hole (a (φ n)) b z i).fn) ((row α i).σ • V i) := by
  obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
  have hb := fun n => all_bdd (ha0 n) (ha2 n) b z (hC n)
  have hA := fun t δ (hδ : (0:ℝ) < δ) => hL.approx ha (fun n => isLen_len (ha0 n) (ha2 n))
    (b := fun _ => b) (z := fun _ => z) tendsto_const_nhds tendsto_const_nhds
    (w := fun n => (solC (a n) b z).1) (Y := fun n => (solC (a n) b z).2.1)
    (R := fun n => (solC (a n) b z).2.2)
    (fun n => (solC_spec (ha0 n) (ha2 n) b z).sol) (.of_forall hb) t hδ
  obtain ⟨φ,W,U,V,hφ,hs,hw,hv,hk⟩ := subsequence hL hb hA
  refine ⟨φ,W,U,V,hφ,hs, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · simp_rw [dev_fn (ha0 _) (ha2 _)]; exact hw i hi
  · exact total_compact hL (fun n => ha0 (φ n)) (fun n => ha2 (φ n))
      (ha.comp hφ.tendsto_atTop) b z hi (hk i hi)
  · have ht := hv i
    unfold ConvOnCompacts at ht ⊢
    refine (ht.const_smul (row α i).σ).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hL.inf.agree hL.le_half ha ha2 i)] with n hn
    rw [hole_fn (ha0 _) (ha2 _), hn.σ]
    rfl

#print axioms bd_seq
#print axioms all_bdd
#print axioms total_compact
#print axioms finite_subsequence
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end

import StringsIX.ClusterIXSpectral

/-! Compact parameters and positive lengths. No assumption on a
uniform lower bound for the partition factors is made. Their inverses
are bounded using continuity of inversion on the unit group of the
algebra of continuous scalar functions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
variable {V : ι → Transfer E}

omit [CompactSpace ι] in
theorem inverse_apply {f : C(ι,ℂ)} (h : ∀ t, f t ≠ 0) (t : ι) :
    Ring.inverse f t = (f t)⁻¹ := by
  have hu := f.isUnit_iff_forall_ne_zero.mpr h
  apply mul_left_cancel₀ (h t)
  rw [mul_inv_cancel₀ (h t)]
  obtain ⟨u,rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact congrArg (fun g : C(ι,ℂ) => g t) u.val_inv

theorem inverse_limit {f : ℕ → C(ι,ℂ)} {g : C(ι,ℂ)} (h : Tendsto f atTop (𝓝 g))
    (hg : ∀ t, g t ≠ 0) :
    Tendsto (fun n => Ring.inverse (f n)) atTop (𝓝 (Ring.inverse g)) := by
  obtain ⟨u,rfl⟩ := g.isUnit_iff_forall_ne_zero.mpr hg
  exact (NormedRing.inverse_continuousAt u).tendsto.comp h

theorem uniform_inverse {f : ℕ → C(ι,ℂ)} {g : C(ι,ℂ)} (h : Tendsto f atTop (𝓝 g))
    (hg : ∀ t, g t ≠ 0) (hf : ∀ n : ℕ, 0 < n → ∀ t, f n t ≠ 0) :
    ∃ B : ℝ, ∀ t, ‖(g t)⁻¹‖ ≤ B ∧ ∀ n : ℕ, 0 < n → ‖(f n t)⁻¹‖ ≤ B := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ (inverse_limit h hg))
  refine ⟨max ‖Ring.inverse g‖ M,fun t => ⟨?_,fun n hn => ?_⟩⟩
  · rw [←inverse_apply hg t]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (le_max_left _ _)
  rw [←inverse_apply (hf n hn)]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans
    ((hM _ (Set.mem_range_self n)).trans (le_max_right _ _))

namespace Family

def scalar (h : Family V) (n : ℕ) : C(ι,ℂ) :=
  ⟨fun t => factor (V t) n,h.left.clm_apply ((h.transfer.pow n).clm_apply h.right)⟩

def bulk (h : Family V) : C(ι,ℂ) :=
  ⟨fun t => amplitude (V t),h.left.clm_apply (h.projection.clm_apply h.right)⟩

theorem uniform_limit (h : Family V) (hc : 0 < C) (hg : 0 < γ)
    (hb : ∀ t, Approximation (V t) C γ) :
    Tendsto h.scalar atTop (𝓝 h.bulk) := by
  let a : C(ι,E →L[ℂ] ℂ) := ⟨_,h.left⟩
  let b : C(ι,E) := ⟨_,h.right⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (exp_limit hg (‖a‖ * C * ‖b‖))
  intro n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖factor (V t) n - amplitude (V t)‖ ≤ _
  rw [factor,amplitude,←map_sub,←sub_apply]
  have he := (hb t).gap n
  refine ((V t).left.le_opNorm _).trans ?_
  have ha : ‖(V t).left‖ ≤ ‖a‖ := a.norm_coe_le_norm t
  have hr : ‖(V t).right‖ ≤ ‖b‖ := b.norm_coe_le_norm t
  have hp := (((V t).T^n - (V t).P).le_opNorm (V t).right).trans
    (mul_le_mul he hr (norm_nonneg _) (by positivity))
  exact (mul_le_mul ha hp (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq (by ring)

/-- Bounds required by the rank-one calculation, except that the
partition reciprocal is only asserted at positive lengths. -/
structure Bounds (F : Transfer E) (C γ : ℝ) : Prop extends Approximation F C γ where
  one : 1 ≤ C
  left : ‖F.left‖ ≤ C
  right : ‖F.right‖ ≤ C
  projection : ‖F.P‖ ≤ C
  powers : ∀ n : ℕ, ‖F.T^n‖ ≤ C
  normal : ∀ n : ℕ, 0 < n → ‖(factor F n)⁻¹‖ ≤ C
  limit : ‖(amplitude F)⁻¹‖ ≤ C

theorem bounds (h : Family V) (hc : 0 < C) (hg : 0 < γ)
    (hb : ∀ t, Approximation (V t) C γ)
    (hf : ∀ n : ℕ, 0 < n → ∀ t, factor (V t) n ≠ 0) :
    ∃ M : ℝ, ∀ t, Bounds (V t) M γ := by
  obtain ⟨D,hD⟩ := uniform_inverse (h.uniform_limit hc hg hb)
    (fun t => (h.gap t).nonzero) hf
  let a : C(ι,E →L[ℂ] ℂ) := ⟨_,h.left⟩
  let b : C(ι,E) := ⟨_,h.right⟩
  let P : C(ι,E →L[ℂ] E) := ⟨_,h.projection⟩
  let M := max (max 1 D) (max (max ‖a‖ ‖b‖) (C+‖P‖))
  have hs : 1 ≤ M ∧ D ≤ M ∧ ‖a‖ ≤ M ∧ ‖b‖ ≤ M ∧ C+‖P‖ ≤ M := by
    simp [M,le_max_iff]
  obtain ⟨hm,hd,ha,hr,hp⟩ := hs
  have hC := (le_add_of_nonneg_right (norm_nonneg P)).trans hp
  refine ⟨M,fun t => ⟨⟨hg,(hb t).rank,fun n => ((hb t).gap n).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),(hb t).leading⟩,hm,
    (a.norm_coe_le_norm t).trans ha,(b.norm_coe_le_norm t).trans hr,
    (P.norm_coe_le_norm t).trans ((le_add_of_nonneg_left hc.le).trans hp),
    ?_,fun n hn => ((hD t).2 n hn).trans hd,(hD t).1.trans hd⟩⟩
  intro n
  have hu : Real.exp (-γ*n) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (Nat.cast_nonneg _))
  exact (norm_le_norm_sub_add _ (V t).P).trans
    ((add_le_add (((hb t).gap n).trans (mul_le_of_le_one_right hc.le hu))
      (P.norm_coe_le_norm t)).trans hp)

end Family

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.inverse_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.inverse_limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.uniform_inverse
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.uniform_limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.bounds
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end

import StringsIX.CompactIXMarginal
import StringsIX.OppIXVarSharp

/-! Keep a single effective inverse temperature B while b and z vary.
The strict inequality at (b,z) leaves an open neighbourhood of this point.
The two external estimates in CompactIXCited are needed only at B. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 560000
variable {b z Δ B C γ J δ : ℝ}

/-- Both finite-interval estimates, with their constants visible. -/
def bulkBounds (H : Product.State) (C γ : ℝ) : Prop :=
  (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
    OnePoint H (translates false X) (bulkMean H (translates false X)) C γ) ∧
  (∀ n, TwoPoint (H n) C γ)

/-- The reduction from the two estimates of Bergamaschi and Chen
depends only on the common normalization of the links. -/
theorem link_bulk_common (hc : BergamaschiChen B) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ b z Δ : ℝ,
      LinkChain B (freeExponent b z Δ) → bulkBounds (freeExponent b z Δ) C γ := by
  obtain ⟨C,γ,κ,μ,τ,hC,hg,hk,hu,ht,hcorr,hloc⟩ := hc
  let δ := min (μ * Real.log 2) (γ * τ)
  let D := max 2 (κ * (1+C))
  have hd : 0 < δ := lt_min (mul_pos hu (Real.log_pos (by norm_num))) (mul_pos hg ht)
  have hD : 2 ≤ D := le_max_left ..
  let K := max 1 (Cluster.cost D δ)
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨max K (max 1 C),min (δ/2) γ,hK.trans (le_max_left ..),lt_min (half_pos hd) hg,?_⟩
  intro b z Δ hw
  constructor
  · intro X _
    have he := prefix_deletion (hloc _ hw) hD (marginal_decay hC hg hk hu ht)
    obtain ⟨x,hx⟩ := he.one (by linarith : 0 ≤ D) hd false X
    rw [bulk_unique (half_pos hd) (translates_inserted false X) hx]
    exact hx.enlarge (zero_le_one.trans hK) (le_max_left ..) (min_le_left ..)
  intro n
  exact (links_two hcorr hC hg hw n (free_self b z Δ n)).enlarge
    (zero_le_one.trans (le_max_left ..)) (le_max_right ..) (min_le_right ..)

/-- Compact families can be put at a single positive effective temperature
without imposing compact-uniform dependence on the cited constants. -/
theorem compact_link_bulk {T : Type} [TopologicalSpace T] [CompactSpace T]
    {a w D : T → ℝ} (ha : Continuous a) (hw : Continuous w) (hD : Continuous D)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ t,
      bulkBounds (freeExponent (a t) (w t) (D t)) C γ := by
  have hs : Continuous (fun t => pairBound (a t) (D t) + 2*|w t|) := by
    unfold pairBound
    fun_prop
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  have hp : 0 < max 1 B := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C,γ,hC,hg,h⟩ := link_bulk_common (hc _ hp)
  refine ⟨C,γ,hC,hg,fun t => h _ _ _ (free_links hp ?_)⟩
  exact (Real.le_norm_self _).trans ((hB t (Set.mem_univ t)).trans (le_max_right ..))

theorem temp_bulk_at (hc : BergamaschiChen (linkTemperature b z Δ)) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z),
      bulkBounds (freeExponent p.1 p.2 Δ) C γ := by
  obtain ⟨C,γ,hC,hg,h⟩ := link_bulk_common hc
  have ht : Continuous (fun p : ℝ × ℝ => pairBound p.1 Δ + 2*|p.2|) := by
    unfold pairBound
    fun_prop
  have hs : pairBound b Δ + 2*|z| < linkTemperature b z Δ := by
    unfold linkTemperature
    linarith
  refine ⟨C,γ,hC,hg,?_⟩
  filter_upwards [(ht.continuousAt (x:=(b,z))).eventually_lt_const hs] with p hp
  exact h _ _ _ (free_links (linkTemperature_pos b z Δ) hp.le)

theorem temp_uniformBulk (hc : BergamaschiChen (linkTemperature b z Δ)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), uniformBulk p.1 p.2 Δ := by
  obtain ⟨C,γ,hC,hg,h⟩ := temp_bulk_at hc
  filter_upwards [h.eventually_nhds] with p hp
  have ht : Tendsto (fun w : ℝ => (p.1,w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨C,γ,hC,hg,ht.eventually hp⟩

/-- A common square-root estimate when both real Gibbs parameters vary. -/
theorem blockDifference_temp {X : (k : ℕ) → Physical (k+1)}
    (hc : BergamaschiChen (linkTemperature b z Δ))
    (hX : ∀ k, Preserves (X k)) (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), ∀ k, freeNorm (rootAt p.1 p.2 Δ) (X k) +
      freeNorm (rootAt p.1 p.2 Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), ∀ n : ℕ, 0 < n →
      let A := blockDifference false X p.1 p.2 Δ n
      freeNorm (rootAt p.1 p.2 Δ) A + freeNorm (rootAt p.1 p.2 Δ) Aᴴ ≤ D * Real.sqrt n := by
  have hB := (norm_nonneg _).trans (hb 0)
  let J := 16 * Bond.size b z Δ + 1
  have ht : Continuous (fun p : ℝ × ℝ => 16 * Bond.size p.1 p.2 Δ) := by
    unfold Bond.size pairBound
    fun_prop
  have hJ : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), 16 * Bond.size p.1 p.2 Δ < J :=
    (ht.continuousAt (x:=(b,z))).eventually_lt_const (lt_add_one _)
  obtain ⟨C,γ,hC,hg,hw⟩ := temp_bulk_at hc
  let B' := (1+cutConstant J)*B
  have hb' : 0 ≤ B' := by have hp := cutConstant_pos J; unfold B'; positivity
  have hp := blockCost_nonneg hb' hd C γ
  refine ⟨2 * blockCost B' C γ δ + 1,by positivity,?_⟩
  filter_upwards [hw,he,hJ] with p ha he' hj n hn
  have hr := (block_local_returns hX hb he').xxz hB hj.le (translates_inserted false X)
  refine (length_sum_both hn (free_self p.1 p.2 Δ) hb' hC hg hd hr (ha.1 X hX) (ha.2 n)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

#print axioms XXZ.StringsIX.Resonance.Model.link_bulk_common
#print axioms XXZ.StringsIX.Resonance.Model.compact_link_bulk
#print axioms XXZ.StringsIX.Resonance.Model.temp_bulk_at
#print axioms XXZ.StringsIX.Resonance.Model.temp_uniformBulk
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_temp
end XXZ.StringsIX.Resonance.Model
end

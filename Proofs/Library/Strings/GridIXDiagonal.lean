import StringsIX.GridIXWindows
import StringsIX.Large

/-! Choose one width, depending only on chain length, for a countable
family of high-probability assertions. The threshold for a given finite
set of tests may depend on their number and on the error allowed. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {w : Prob.Weights ι}
  {J : Type} [Countable J]

theorem threshold {G : ℕ → Set (Sigma ι)}
    (hg : ∀ m, G m ∈ Prob.large w) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ᶠ y in Prob.large w, y ∈ G (q y.1) := by
  classical
  have ht (m : ℕ) : ∀ᶠ i in atTop, Prob.fail w (G m) i < 1 / ((m:ℝ)+1) :=
    (show Tendsto (Prob.fail w (G m)) atTop (𝓝 0) from hg m).eventually
      (gt_mem_nhds (by positivity))
  let P := fun m i => Prob.fail w (G m) i < 1 / ((m:ℝ)+1)
  let q := fun i => Nat.findGreatest (fun m => P m i) i
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m,ht m] with i hi hg'
    exact Nat.le_findGreatest (P:=fun m => P m i) hi hg'
  refine ⟨q,hq,?_⟩
  rw [Prob.eventually_iff]
  apply tendsto_order.mpr
  constructor
  · intro v hv
    exact Eventually.of_forall fun i => hv.trans_le (Prob.pos w _ i)
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hq.eventually_ge_atTop m,ht 0] with i hi hi'
  have hs : P (q i) i :=
    Nat.findGreatest_spec (P:=fun m => P m i) (Nat.zero_le i) hi'
  exact hs.trans_le ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hi) _)).trans hm.le)

theorem diagonal_events {P : J → ℕ → Sigma ι → Prop}
    (h : ∀ j, ∀ᶠ k in atTop, ∀ᶠ y in Prob.large w, P j k y) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ j, ∀ᶠ y in Prob.large w, P j (k y.1) y := by
  classical
  obtain ⟨code,hcode⟩ := exists_injective_nat J
  let Q := fun m k => {y | ∀ j, code j ≤ m → P j k y}
  have hs (m : ℕ) : ∃ k ≥ m, Q m k ∈ Prob.large w := by
    have hh : ∀ᶠ p in twoLimits (Prob.large w), p.2 ∈ Q m p.1 := by
      have hf : (code ⁻¹' Iic m).Finite := (finite_Iic m).preimage hcode.injOn
      apply (eventually_all_finite hf).mpr
      intro j _
      exact eventually_curry_iff.mpr (h j)
    exact ((eventually_ge_atTop m).and (eventually_curry_iff.mp hh)).exists
  choose s hs' using hs
  obtain ⟨q,hq,he⟩ := threshold (w:=w) (G:=fun m => Q m (s m)) fun m => (hs' m).2
  refine ⟨s ∘ q,(tendsto_atTop_mono (fun m => (hs' m).1) tendsto_id).comp hq,?_⟩
  intro j
  filter_upwards [he,(hq.comp (Prob.length w)).eventually_ge_atTop (code j)] with y hy ht
  exact hy j ht

/-- The same width suffices for any specified family of eventual events
and countably many convergences in probability. -/
theorem diagonal_probability {K Y : Type} [Countable K] [PseudoMetricSpace Y]
    {C : J → ℕ → Sigma ι → Y} {v : J → Y} {P : K → ℕ → Sigma ι → Prop}
    (h : ∀ j, Tendsto (Function.uncurry (C j)) (twoLimits (Prob.large w)) (𝓝 (v j)))
    (he : ∀ t, ∀ᶠ k in atTop, ∀ᶠ y in Prob.large w, P t k y) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      (∀ t, ∀ᶠ y in Prob.large w, P t (k y.1) y) ∧
      ∀ j, Tendsto (fun y => C j (k y.1) y) (Prob.large w) (𝓝 (v j)) := by
  let R : J × ℕ → ℕ → Sigma ι → Prop :=
    fun u k y => dist (C u.1 k y) (v u.1) < 1 / ((u.2:ℝ)+1)
  have hs : ∀ t, ∀ᶠ k in atTop, ∀ᶠ y in Prob.large w, Sum.elim P R t k y := by
    rintro (t | ⟨j,m⟩)
    · exact he t
    exact eventually_curry_iff.mp (Metric.tendsto_nhds.mp (h j) _ (by positivity))
  obtain ⟨k,hk,hl⟩ := diagonal_events hs
  refine ⟨k,hk,fun t => hl (Sum.inl t),?_⟩
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hl (Sum.inr (j,m))] with y hy
  exact lt_trans hy hm

#print axioms XXZ.StringsIX.GridIX.threshold
#print axioms XXZ.StringsIX.GridIX.diagonal_events
#print axioms XXZ.StringsIX.GridIX.diagonal_probability
end XXZ.StringsIX.GridIX
end

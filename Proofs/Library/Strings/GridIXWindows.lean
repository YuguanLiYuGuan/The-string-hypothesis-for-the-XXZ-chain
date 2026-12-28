import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Nat.Find

/-! The order of limits for moving counts. For each fixed window width
the endpoints may move with the sample. The comparison sets are fixed
at that width, so weak convergence controls them. Only after this step
is the width sent to zero. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [HasOuterApproxClosed X]
  [OpensMeasurableSpace X] {ι : Type} {l : Filter ι} {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}
  {W : Set X} {x : ℝ≥0∞}

theorem eventual_upper (hw : Tendsto μ l (𝓝 ν)) (hc : IsClosed W)
    (hx : (ν:Measure X) W < x) : ∀ᶠ i in l, (μ i:Measure X) W < x :=
  eventually_lt_of_limsup_lt ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hc).trans_lt hx)

theorem eventual_lower (hw : Tendsto μ l (𝓝 ν)) (ho : IsOpen W)
    (hx : x < (ν:Measure X) W) : ∀ᶠ i in l, x < (μ i:Measure X) W := by
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  let c := (ν:Measure X) Wᶜ + (y - x)
  have hc : (ν:Measure X) Wᶜ < c :=
    ENNReal.lt_add_right (measure_ne_top _ _) (tsub_pos_of_lt hy).ne'
  have hh : c + x < (ν:Measure X) univ := by
    unfold c
    rw [add_assoc,tsub_add_cancel_of_le hy.le,← measure_add_measure_compl ho.measurableSet,
      add_comm ((ν:Measure X) W)]
    exact ENNReal.add_lt_add_left (measure_ne_top _ _) hy'
  have ht : Tendsto (fun i => (μ i:Measure X) univ) l (𝓝 ((ν:Measure X) univ)) := by
    simpa only [FiniteMeasure.ennreal_mass,Function.comp_def] using
      (ENNReal.continuous_coe.tendsto _).comp hw.mass
  filter_upwards [eventual_upper hw ho.isClosed_compl hc,
    ht.eventually (lt_mem_nhds hh)] with i hi hm
  by_contra! hz
  apply hm.not_ge
  rw [← measure_add_measure_compl ho.measurableSet,add_comm]
  exact add_le_add hi.le hz

abbrev twoLimits (l : Filter ι) : Filter (ℕ × ι) := (atTop : Filter ℕ).curry l

theorem nested_windows (hw : Tendsto μ l (𝓝 ν)) (G H A : ℕ → Set X)
    (hg : ∀ k, IsOpen (G k)) (hh : ∀ k, IsClosed (H k))
    (ha : Monotone A) (hs : ∀ k, A k ⊆ G k) (hb : Antitone H)
    (hl : (ν:Measure X) (⋃ k, A k) = x) (hu : (ν:Measure X) (⋂ k, H k) = x)
    {C : ℕ → ι → ℝ≥0∞}
    (hc : ∀ᶠ k in atTop, ∀ᶠ i in l, (μ i:Measure X) (G k) ≤ C k i ∧
      C k i ≤ (μ i:Measure X) (H k)) :
    Tendsto (Function.uncurry C) (twoLimits l) (𝓝 x) := by
  have ht : Tendsto ((ν:Measure X) ∘ A) atTop (𝓝 x) := by
    rw [← hl]
    exact tendsto_measure_iUnion_atTop ha
  have ht' : Tendsto ((ν:Measure X) ∘ H) atTop (𝓝 x) := by
    rw [← hu]
    exact tendsto_measure_iInter_atTop
      (fun k => (hh k).measurableSet.nullMeasurableSet) hb ⟨0,measure_ne_top _ _⟩
  apply tendsto_order.mpr
  constructor
  · intro y hy
    apply eventually_curry_iff.mpr
    filter_upwards [hc,ht.eventually (lt_mem_nhds hy)] with k hk hn
    have he := eventual_lower hw (hg k) (hn.trans_le (measure_mono (hs k)))
    filter_upwards [hk,he] with i hi hi'
    exact hi'.trans_le hi.1
  intro y hy
  apply eventually_curry_iff.mpr
  filter_upwards [hc,ht'.eventually (gt_mem_nhds hy)] with k hk hn
  filter_upwards [hk,eventual_upper hw (hh k) hn] with i hi hi'
  exact hi.2.trans_lt hi'

/-- The width can be chosen as a function of length for countably many
counts at once. Choosing an arbitrary vanishing width would not follow
from weak convergence. -/
theorem diagonal {J Y : Type} [Countable J] [PseudoMetricSpace Y]
    {C : J → ℕ → ℕ → Y} {v : J → Y}
    (h : ∀ j, Tendsto (Function.uncurry (C j)) (twoLimits atTop) (𝓝 (v j))) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ j, Tendsto (fun i => C j (k i) i) atTop (𝓝 (v j)) := by
  classical
  obtain ⟨code,hcode⟩ := exists_injective_nat J
  let Q := fun (m k i : ℕ) => ∀ j, code j ≤ m →
    dist (C j k i) (v j) < 1 / ((m:ℝ)+1)
  have hs (m : ℕ) : ∃ k ≥ m, ∀ᶠ i in atTop, Q m k i := by
    have hh : ∀ᶠ p in twoLimits (atTop : Filter ℕ), Q m p.1 p.2 := by
      have hf : (code ⁻¹' Iic m).Finite := (finite_Iic m).preimage hcode.injOn
      apply (eventually_all_finite hf).mpr
      intro j _
      exact (Metric.tendsto_nhds.mp (h j)) _ (by positivity)
    exact ((eventually_ge_atTop m).and (eventually_curry_iff.mp hh)).exists
  choose s hs' using hs
  let q := fun i => Nat.findGreatest (fun m => Q m (s m) i) i
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m,(hs' m).2] with i hi hg
    exact Nat.le_findGreatest (P:=fun m => Q m (s m) i) hi hg
  refine ⟨s ∘ q,(tendsto_atTop_mono (fun m => (hs' m).1) tendsto_id).comp hq,?_⟩
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hq.eventually_ge_atTop m,hq.eventually_ge_atTop (code j),
    (hs' 0).2] with i hi hj h₀
  have ht : Q (q i) (s (q i)) i :=
    Nat.findGreatest_spec (P:=fun m => Q m (s m) i) (Nat.zero_le i) h₀
  exact (ht j hj).trans_le ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hi) _)).trans hm.le)

#print axioms XXZ.StringsIX.GridIX.eventual_upper
#print axioms XXZ.StringsIX.GridIX.eventual_lower
#print axioms XXZ.StringsIX.GridIX.nested_windows
#print axioms XXZ.StringsIX.GridIX.diagonal
end XXZ.StringsIX.GridIX
end

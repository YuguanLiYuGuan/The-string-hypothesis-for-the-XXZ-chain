import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Filter.Finite

/-! Deterministic extraction from a frequent event. At step n impose
the first n tests with a geometric bound on each exceptional set.
The first Borel–Cantelli lemma concerns only the observation variable. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000

variable {Y X J T : Type} [MeasurableSpace X]
    {l : Filter Y} {d : Y → ℕ} {B : Y → Prop}
    {μ : Measure X} {F : J → Y → Set X} {u : ℕ → Y}

def Small (l : Filter Y) (μ : Measure X) (F : J → Y → Set X) : Prop :=
  ∀ j, Tendsto (fun y => μ (F j y)) l (𝓝 0)

def Passes (μ : Measure X) (F : J → Y → Set X) (u : ℕ → Y) : Prop :=
  ∀ᵐ x ∂μ, ∀ j, ∀ᶠ n in atTop, x ∉ F j (u n)

theorem Passes.comp (h : Passes μ F u) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Passes μ F (u ∘ s) := by
  filter_upwards [h] with x hx j
  exact hs.eventually (hx j)

theorem strict_selection (hd : Tendsto d l atTop) (hb : ∃ᶠ y in l, B y)
    {G : ℕ → Y → Prop} (hg : ∀ n, ∀ᶠ y in l, G n y) :
    ∃ u : ℕ → Y, StrictMono (d ∘ u) ∧ (∀ n, B (u n)) ∧ (∀ n, G n (u n)) := by
  have h (n k : ℕ) : ∃ y, B y ∧ k < d y ∧ G n y :=
    (hb.and_eventually ((hd.eventually_gt_atTop k).and (hg n))).exists
  choose g h' using h
  let v : ℕ → Y := Nat.rec (g 0 0) (fun n y => g (n+1) (d y))
  have hv (n : ℕ) : B (v n) ∧ G n (v n) := by
    cases n with
    | zero => exact ⟨(h' 0 0).1,(h' 0 0).2.2⟩
    | succ n => exact ⟨(h' (n+1) (d (v n))).1,(h' (n+1) (d (v n))).2.2⟩
  exact ⟨v,strictMono_nat_of_lt_succ (fun n => (h' (n+1) (d (v n))).2.1),
    fun n => (hv n).1,fun n => (hv n).2⟩

theorem geometric_exception {E : ℕ → Set X} (k : ℕ)
    (he : ∀ n, k ≤ n → μ (E n) ≤ (2:ℝ≥0∞)⁻¹ ^ n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  let A := fun n => if k ≤ n then E n else ∅
  have ha (n) : μ (A n) ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
    unfold A
    split_ifs with h
    · exact he n h
    simp
  have ht : (∑' n, μ (A n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum ha)
    simpa only [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv] using ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem ht] with x hx
  filter_upwards [eventually_ge_atTop k,hx] with n hn h
  simpa only [A,ite_eq_left hn] using h

theorem diagonal [Countable J] (hd : Tendsto d l atTop) (hb : ∃ᶠ y in l, B y)
    (hf : Small l μ F) :
    ∃ u : ℕ → Y, StrictMono (d ∘ u) ∧ (∀ n, B (u n)) ∧ Passes μ F u := by
  obtain ⟨code,hcode⟩ := exists_injective_nat J
  have hg (n : ℕ) : ∀ᶠ y in l, ∀ j, code j ≤ n → μ (F j y) ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
    have hs : (code ⁻¹' Iic n).Finite := (finite_Iic n).preimage hcode.injOn
    apply (eventually_all_finite hs).mpr
    intro j _
    have h : 0 < (2:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
    exact (hf j).eventually (ge_mem_nhds (bot_lt_iff_ne_bot.mpr (pow_ne_zero n h.ne')))
  obtain ⟨v,hv,hb',he⟩ := strict_selection hd hb hg
  exact ⟨v,hv,hb',ae_all_iff.mpr fun j =>
    geometric_exception (code j) (fun n h => he n j h)⟩

variable [TopologicalSpace T] {Z : Y → T} {z : T}

/-- Sequential relative compactness at increasing lengths suffices. -/
def CompactAlong (d : Y → ℕ) (Z : Y → T) : Prop :=
  ∀ v : ℕ → Y, StrictMono (d ∘ v) →
    ∃ (t : T) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (Z ∘ v ∘ s) atTop (𝓝 t)

def Identifies (d : Y → ℕ) (μ : Measure X) (F : J → Y → Set X) (Z : Y → T) (z : T) : Prop :=
  ∀ v : ℕ → Y, StrictMono (d ∘ v) → Passes μ F v →
    ∀ t, Tendsto (Z ∘ v) atTop (𝓝 t) → t = z

theorem concentration [Countable J] (hd : Tendsto d l atTop)
    (hf : Small l μ F) (hc : CompactAlong d Z) (hu : Identifies d μ F Z z) :
    Tendsto Z l (𝓝 z) := by
  apply tendsto_def.mpr
  intro U hU
  change ∀ᶠ y in l, Z y ∈ U
  by_contra h
  obtain ⟨v,hv,hb,hp⟩ := diagonal hd (not_eventually.mp h) hf
  obtain ⟨t,s,hs,ht⟩ := hc v hv
  have he := hu (v ∘ s) (hv.comp hs) (hp.comp hs.tendsto_atTop) t ht
  have hU' : U ∈ 𝓝 t := he.symm ▸ hU
  obtain ⟨n,hn⟩ := (ht.eventually_mem hU').exists
  exact hb (s n) hn

#print axioms XXZ.StringsIX.ProbIX.Passes.comp
#print axioms XXZ.StringsIX.ProbIX.strict_selection
#print axioms XXZ.StringsIX.ProbIX.geometric_exception
#print axioms XXZ.StringsIX.ProbIX.diagonal
#print axioms XXZ.StringsIX.ProbIX.concentration
end XXZ.StringsIX.ProbIX
end

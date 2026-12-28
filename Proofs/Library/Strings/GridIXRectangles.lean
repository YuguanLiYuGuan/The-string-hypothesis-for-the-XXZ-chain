import StringsIX.GridIXWindows
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Linarith

/-! Moving rectangles for one horizontal line, transported through an open
continuous map. This allows the exponential coordinate without a global
choice of logarithm. No local finiteness of the family of other lines is needed. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


def innerRect (a d b r : ℝ) : Set ℂ :=
  (Ioo (a+r) (d-r)) ×ℂ (Ioo (b-r) (b+r))

def outerRect (a d b r : ℝ) : Set ℂ :=
  (Icc (a-r) (d+r)) ×ℂ (Icc (b-2*r) (b+2*r))

def core (a d b r : ℝ) : Set ℂ := (Ioo (a+r) (d-r)) ×ℂ {b}

/-- Allow either convention on each boundary. -/
theorem fits {a d b r l u v w : ℝ} {B : Set ℂ}
    (hl : |l-a| ≤ r) (hu : |u-d| ≤ r)
    (hv : b-v ∈ Icc r (2*r)) (hw : w-b ∈ Icc r (2*r))
    (ho : Ioo l u ×ℂ Ioo v w ⊆ B) (hc : B ⊆ Icc l u ×ℂ Icc v w) :
    innerRect a d b r ⊆ B ∧ B ⊆ outerRect a d b r := by
  rw [abs_le] at hl hu
  rw [mem_Icc] at hv hw
  constructor
  · refine Subset.trans ?_ ho
    intro z hz
    simp only [innerRect,mem_reProdIm,mem_Ioo] at hz ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  refine Subset.trans hc ?_
  intro z hz
  simp only [outerRect,mem_reProdIm,mem_Icc] at hz ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

structure Width (r : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < r k
  mono : Antitone r
  tendsto : Tendsto r atTop (𝓝 0)

variable {r : ℕ → ℝ} (h : Width r) (a d b : ℝ)
include h in
theorem Width.core_mono : Monotone (core a d b ∘ r) := by
  intro i j hij z hz
  simp only [Function.comp_apply,core,mem_reProdIm,mem_Ioo] at hz ⊢
  have hm := h.mono hij
  exact ⟨⟨by linarith,by linarith⟩,hz.2⟩

include h in
theorem Width.outer_anti : Antitone (outerRect a d b ∘ r) := by
  intro i j hij z hz
  simp only [Function.comp_apply,outerRect,mem_reProdIm,mem_Icc] at hz ⊢
  have hm := h.mono hij
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

include h in
theorem Width.core_union : (⋃ k, core a d b (r k)) = Ioo a d ×ℂ {b} := by
  ext z
  simp only [mem_iUnion,core,mem_reProdIm,mem_Ioo]
  constructor
  · rintro ⟨k,hk,hb⟩
    have hp := h.pos k
    exact ⟨⟨by linarith,by linarith⟩,hb⟩
  rintro ⟨⟨hl,hr⟩,hb⟩
  obtain ⟨k,hk,hk'⟩ := ((h.tendsto.eventually (gt_mem_nhds (sub_pos.mpr hl))).and
    (h.tendsto.eventually (gt_mem_nhds (sub_pos.mpr hr)))).exists
  exact ⟨k,⟨by linarith,by linarith⟩,hb⟩

include h in
theorem Width.outer_inter : (⋂ k, outerRect a d b (r k)) = Icc a d ×ℂ {b} := by
  ext z
  simp only [mem_iInter,outerRect,mem_reProdIm,mem_Icc,mem_singleton_iff]
  constructor
  · intro hz
    have hp := h.tendsto.const_mul 2
    have h₁ := le_of_tendsto' (h.tendsto.const_sub a) (fun i => (hz i).1.1)
    have h₂ := ge_of_tendsto' (h.tendsto.const_add d) (fun i => (hz i).1.2)
    have h₃ := le_of_tendsto' (hp.const_sub b) (fun i => (hz i).2.1)
    have h₄ := ge_of_tendsto' (hp.const_add b) (fun i => (hz i).2.2)
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  intro hz i
  have hp := h.pos i
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : ℂ → X}

theorem outer_compact (t : ℝ) : IsCompact (outerRect a d b t) :=
  isCompact_Icc.reProdIm isCompact_Icc

include h in
theorem Width.image_outer_inter (hf : Continuous f) :
    (⋂ k, f '' outerRect a d b (r k)) = f '' (Icc a d ×ℂ {b}) := by
  rw [← h.outer_inter]
  refine Subset.antisymm ?_ (image_iInter_subset _ _)
  intro y hy
  let s := fun k => outerRect a d b (r k) ∩ f ⁻¹' {y}
  have hs (k : ℕ) : IsCompact (s k) :=
    (outer_compact a d b _).inter_right (isClosed_singleton.preimage hf)
  have hm (k : ℕ) : s (k+1) ⊆ s k :=
    fun _ hz => ⟨h.outer_anti a d b (Nat.le_succ k) hz.1,hz.2⟩
  have hn (k : ℕ) : (s k).Nonempty := by
    obtain ⟨z,hz,he⟩ := mem_iInter.mp hy k
    exact ⟨z,hz,he⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hm hn (hs 0) (fun k => (hs k).isClosed)
  exact ⟨z,mem_iInter.mpr fun k => (mem_iInter.mp hz k).1,(mem_iInter.mp hz 0).2⟩

variable [MeasurableSpace X] {ν : FiniteMeasure X}

omit [TopologicalSpace X] [T2Space X] in
theorem endpoint_null (ha : (ν:Measure X) {f ⟨a,b⟩} = 0)
    (hd : (ν:Measure X) {f ⟨d,b⟩} = 0) {s : Set ℂ}
    (hl : Ioo a d ×ℂ {b} ⊆ s) (hu : s ⊆ Icc a d ×ℂ {b}) :
    (ν:Measure X) (f '' s) = (ν:Measure X) (f '' (Icc a d ×ℂ {b})) := by
  refine le_antisymm (measure_mono (image_mono hu)) ?_
  have hh : f '' (Icc a d ×ℂ {b}) ⊆ (f '' s) ∪ ({f ⟨a,b⟩} ∪ {f ⟨d,b⟩}) := by
    rintro _ ⟨⟨u,v⟩,⟨⟨hu,hv⟩,he⟩,rfl⟩
    change v = b at he
    subst v
    rcases hu.eq_or_lt with eq|lt
    · exact Or.inr (Or.inl (by rw [show a = u from eq]; rfl))
    rcases hv.eq_or_lt with eq|rt
    · exact Or.inr (Or.inr (by rw [show u = d from eq]; rfl))
    exact Or.inl ⟨⟨u,b⟩,hl ⟨⟨lt,rt⟩,rfl⟩,rfl⟩
  apply (measure_mono hh).trans
  exact (measure_union_le _ _).trans (by rw [measure_union_null ha hd,add_zero])

include h in
/-- Weak convergence of finite measures, with no atoms at the endpoints,
gives the moving counts on an arbitrary half-open segment. -/
theorem Width.line [HasOuterApproxClosed X] [OpensMeasurableSpace X]
    {ι : Type} {l : Filter ι} {μ : ι → FiniteMeasure X} (hw : Tendsto μ l (𝓝 ν))
    (hf : Continuous f) (ho : IsOpenMap f)
    (ha : (ν:Measure X) {f ⟨a,b⟩} = 0) (hd : (ν:Measure X) {f ⟨d,b⟩} = 0)
    {B : ℕ → ι → Set ℂ}
    (hc : ∀ᶠ k in atTop, ∀ᶠ i in l, innerRect a d b (r k) ⊆ B k i ∧
      B k i ⊆ outerRect a d b (r k)) :
    Tendsto (fun p => (μ p.2:Measure X) (f '' B p.1 p.2)) (twoLimits l)
      (𝓝 ((ν:Measure X) (f '' (Ioc a d ×ℂ {b})))) := by
  rw [endpoint_null a d b ha hd (s := Ioc a d ×ℂ {b}) (fun _ hz => ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩)
    (fun _ hz => ⟨Ioc_subset_Icc_self hz.1,hz.2⟩)]
  refine nested_windows hw (fun k => f '' innerRect a d b (r k))
    (fun k => f '' outerRect a d b (r k)) (fun k => f '' core a d b (r k))
    (fun _ => ho _ (isOpen_Ioo.reProdIm isOpen_Ioo))
    (fun _ => ((outer_compact a d b _).image hf).isClosed)
    (fun _ _ hle => image_mono (h.core_mono a d b hle)) ?_
    (fun _ _ hle => image_mono (h.outer_anti a d b hle)) ?_ ?_
    (C := fun k i => (μ i:Measure X) (f '' B k i)) ?_
  · intro k
    apply image_mono
    intro z hz
    have ht : z.im = b := hz.2
    have hp := h.pos k
    exact ⟨hz.1,by linarith,by linarith⟩
  · rw [← image_iUnion,h.core_union]
    exact endpoint_null a d b ha hd Subset.rfl fun _ hz =>
      ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  · rw [h.image_outer_inter a d b hf]
  filter_upwards [hc] with k hk
  filter_upwards [hk] with i hi
  exact ⟨measure_mono (image_mono hi.1),measure_mono (image_mono hi.2)⟩

#print axioms XXZ.StringsIX.GridIX.fits
#print axioms XXZ.StringsIX.GridIX.Width.core_mono
#print axioms XXZ.StringsIX.GridIX.Width.outer_anti
#print axioms XXZ.StringsIX.GridIX.Width.core_union
#print axioms XXZ.StringsIX.GridIX.Width.outer_inter
#print axioms XXZ.StringsIX.GridIX.outer_compact
#print axioms XXZ.StringsIX.GridIX.Width.image_outer_inter
#print axioms XXZ.StringsIX.GridIX.endpoint_null
#print axioms XXZ.StringsIX.GridIX.Width.line
end XXZ.StringsIX.GridIX
end

import XXZ.PhaseFourGAngleWeakCells
import XXZ.PhaseFourGAngleWeakDivision
import XXZ.PhaseFourFluxRowsLimit

/-! Step 70, step70_assignment.md §5. For fixed positive endpoints
choose the centres at every chain length and for every character
before taking subsequences. The same choice gives the weak limit
along every retained sequence, including lengths with repetitions. -/
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a b l M c : ℝ} {β : ℕ → ℝ} {j k : ℕ} {E : ∀ n, Finset (Word n)}

abbrev CentreSets := ℕ → ∀ n, Word n → Finset ℝ

def rowFinite (hα : α ∈ Ioo (0:ℝ) 1) (j : ℕ) (l M : ℝ) : FiniteMeasure ℝ :=
  letI := positive_finite hα j
  ⟨(ordinaryRow α j).positive.restrict (Ioc l M),inferInstance⟩

def phaseAt (t : Contour.Extension α) {a : ℝ} {n : ℕ}
    (s : Step65.Physical.Data n a) (v : Word n) (l : ℝ) :=
  realPhase t.σ n (l/2) (actualFactors t s v).psi

def accepted (t : Contour.Extension α) {a : ℝ} {n : ℕ}
    (s : Step65.Physical.Data n a) (v : Word n) (l M x : ℝ) : Prop :=
  SingleCentre t s v (l/2) (M+l/2) x ∧ Boundary t n (Q n (s.w v)) a x

structure WindowRows (d : ∀ n, Step65.Physical.Data n (β n))
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (l M : ℝ)
    (E : ∀ n, Finset (Word n)) (S : CentreSets) : Prop where
  lower : 0 < l
  ordered : l < M
  regular : RegularCharacters d α E
  negligible : Tendsto (fun n => fraction (E n)) atTop (𝓝 0)
  inside : ∀ j, ∀ᶠ n in atTop, ∀ v, v ∉ E n → ∀ x ∈ S j n v,
    x ∈ Ioc l M ∧ accepted (atRow hα hi j) (d n) v l M x
  weak : ∀ j, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ∀ i, Word (n i),
    (∀ᶠ i in atTop, w i ∉ E (n i)) →
      Tendsto (fun i => centreMeasure (n i) (S j (n i) (w i))) atTop (𝓝 (rowFinite hα j l M))
  derivative : ∀ j, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ∀ i, Word (n i),
    (∀ᶠ i in atTop, w i ∉ E (n i)) →
      TendstoUniformlyOn
        (fun i => deriv (phaseAt (atRow hα hi j) (d (n i)) (w i) l))
        (atRow hα hi j).phaseDensity atTop (Icc (l/2) (M+l/2))
  counts : ∀ j, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ∀ i, Word (n i),
    (∀ᶠ i in atTop, w i ∉ E (n i)) →
      Tendsto (fun i => ((centres d hα hi l M (n i) (w i) j).card:ℝ)/n i)
        atTop (𝓝 (targetRow α l M j))

theorem window_rows_for (d : ∀ n, Step65.Physical.Data n (β n))
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (hl : 0 < l) (hM : l < M) (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0))
    (h : RegularCharacters d α E) :
    ∃ S, WindowRows d hα hi l M E S := by
  have hs (j : ℕ) : ∃ S : ∀ n, Word n → Finset ℝ,
      (∀ᶠ n in atTop, ∀ v, v ∉ E n → ∀ x ∈ S n v,
        x ∈ Ioc l M ∧ accepted (atRow hα hi j) (d n) v l M x) ∧
      ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ∀ i, Word (n i),
        (∀ᶠ i in atTop, w i ∉ E (n i)) →
        Tendsto (fun i => centreMeasure (n i) (S (n i) (w i))) atTop (𝓝 (rowFinite hα j l M)) := by
    let _ := positive_finite hα j
    refine choose_weak (μ:=(ordinaryRow α j).positive)
      (P:=fun n v => accepted (atRow hα hi j) (d n) v l M)
      (G:=fun n v => v ∉ E n) (Ω:=Word) hM ?_
    intro a b ha hab hb ε he
    exact all_characters hE fun w hw =>
      one_cell d w hα hi j hβ hm hi' hc ht h hw hl ha hab hb he
  choose S hS hw using hs
  refine ⟨S,hl,hM,h,hE,hS,hw,?_,?_⟩
  · intro j n hn w hw'
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    have hv : ∀ᶠ n in atTop, ∀ v, v ∉ E n → ∀ x ∈ Icc (l/2) (M+l/2),
        dist ((atRow hα hi j).phaseDensity x)
          (deriv (phaseAt (atRow hα hi j) (d n) v l) x) < ε := by
      refine all_characters hE ?_
      intro w hw
      exact Metric.tendstoUniformlyOn_iff.mp (phase_limit d w hα hi hβ hm hi' h hw hl hM.le j) ε he
    filter_upwards [hn.eventually hv,hw'] with i hi hi' using hi _ hi'
  intro j n hn w hw'
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hv : ∀ᶠ n in atTop, ∀ v, v ∉ E n →
      dist (((centres d hα hi l M n v j).card:ℝ)/n) (targetRow α l M j) < ε := by
    refine all_characters hE ?_
    intro w hw
    obtain ⟨hf,ho⟩ := h w hw
    exact Metric.tendsto_nhds.mp (rowCentres_tendsto d w hα hi j hβ hm hi' hc ht ho
      (show 0 < l-2*(l/4) by linarith) hM.le (by positivity) hf) ε he
  filter_upwards [hn.eventually hv,hw'] with i hi hi' using hi _ hi'

theorem window_rows (d : ∀ n, Step65.Physical.Data n (β n))
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (hl : 0 < l) (hM : l < M) :
    ∃ E S, WindowRows d hα hi l M E S := by
  obtain ⟨E,hE,h⟩ := actual_characters d hα hi hβ hm hi'
  exact ⟨E,window_rows_for d hα hi hβ hm hi' hc ht hl hM hE h⟩

namespace WindowRows
variable {d : ∀ n, Step65.Physical.Data n (β n)}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α} {S : CentreSets}
  {n : ℕ → ℕ} {w : ∀ i, Word (n i)}
  (h : WindowRows d hα hi l M E S)
  (hn : Tendsto n atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (n i))

include h hn hw

theorem mem (j : ℕ) : ∀ᶠ i in atTop, ∀ x ∈ S j (n i) (w i), x ∈ Icc l M := by
  filter_upwards [hn.eventually (h.inside j),hw] with i h₁ h₂ x hx
  exact Ioc_subset_Icc_self (h₁ _ h₂ x hx).1

theorem labelled (j : ℕ) : ∀ᶠ i in atTop, ∀ x ∈ S j (n i) (w i),
    x ∈ Icc (l/2) (M+l/2) ∧
    Booking.Numbered (phaseAt (atRow hα hi j) (d (n i)) (w i) l) (n i) x := by
  filter_upwards [hn.eventually (h.inside j),hw] with i h₁ h₂ x hx
  exact ⟨(h₁ _ h₂ x hx).2.1.1,(h₁ _ h₂ x hx).2.1.2.1⟩

theorem spacing (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    Spaced (S j (n i) (w i)) (fun _ => ()) id (n i*C) := by
  obtain ⟨_,C,hc,hC,h'⟩ := phaseDerivative_bounds hα hi j
    (show l/2 ≤ M+l/2 by linarith [h.lower,h.ordered]) (h.derivative j n hn w hw)
  refine ⟨C,hC,?_⟩
  filter_upwards [h',h.labelled hn hw j,hn.eventually (eventually_gt_atTop 0)]
    with i h₁ h₂ h₃
  exact phase_spaced h₃ (fun x hx => ⟨hc.trans (h₁ x hx).1,(h₁ x hx).2⟩)
    (fun x hx => (h₂ x hx).1) (injOn_id _) (fun x hx => (h₂ x hx).2)

theorem hits (hne : j ≠ k) :
    Tendsto (fun i => ((Booking.hits (S j (n i) (w i)) (S k (n i) (w i))
      id id (n i)).card:ℝ)/n i) atTop (𝓝 0) :=
  Booking.hits_card_limit (x:=fun _ => id) (y:=fun _ => id)
    (I:=fun i => S j (n i) (w i)) (J:=fun i => S k (n i) (w i))
    hα hi hne (half_pos h.lower) (show l/2 ≤ M+l/2 by linarith [h.lower,h.ordered])
    hn (h.derivative j n hn w hw) (h.derivative k n hn w hw)
    (Eventually.of_forall fun _ => injOn_id _) (h.labelled hn hw j) (h.labelled hn hw k)

theorem count (j : ℕ) :
    Tendsto (fun i => ((S j (n i) (w i)).card:ℝ)/n i) atTop (𝓝 (targetRow α l M j)) := by
  have h₀ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.weak j n hn w hw) (1 : ℝ →ᵇ ℝ)
  have hone (x : ℝ) : (1 : ℝ →ᵇ ℝ) x = 1 := rfl
  have he : (∫ x, (1 : ℝ →ᵇ ℝ) x ∂(rowFinite hα j l M:Measure ℝ)) = targetRow α l M j := by
    simp only [rowFinite,FiniteMeasure.toMeasure_mk,hone,
      setIntegral_const,smul_eq_mul,mul_one,positive_mass hα j h.lower]
  rw [he] at h₀
  simpa only [centreMeasure_integral,hone,Finset.sum_const,
    nsmul_eq_mul,mul_one] using h₀

theorem selected_subset {T : ℕ → Finset ℝ} (j : ℕ)
    (ht : ∀ᶠ i in atTop, T i ⊆ S j (n i) (w i)) :
    ∃ τ : Measure ℝ, τ ≤ (ordinaryRow α j).positive ∧ (∀ᵐ x ∂τ, x ∈ Icc l M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ →ᵇ ℝ,
        Tendsto (fun i => (∑ x ∈ T (φ i), g x)/n (φ i)) atTop (𝓝 (∫ x, g x ∂τ)) := by
  obtain ⟨τ,hτ,hτ',φ,hφ,hφ'⟩ := weak_subset (h.weak j n hn w hw) (h.mem hn hw j) ht
  exact ⟨τ,hτ.trans Measure.restrict_le_self,hτ',φ,hφ,hφ'⟩

end WindowRows
end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5. Enlarge a chosen target
window on both sides without replacing any of its centres. The
three disjoint half-open intervals carry the original measures.
Changing the base point of the phase only changes an integer label. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Contour Contour.Extension Phase

variable {α l M a b L U c : ℝ} {n : ℕ} {I J : Finset ℝ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

theorem centreMeasure_union (n : ℕ) (h : Disjoint I J) :
    centreMeasure n (I ∪ J) = centreMeasure n I + centreMeasure n J := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add]
  simp only [centreMeasure,FiniteMeasure.toMeasure_mk]
  rw [Finset.sum_union h,smul_add]

theorem rowFinite_join (h : l < a) (h' : a < M) (j : ℕ) :
    rowFinite hα j l a + rowFinite hα j a M = rowFinite hα j l M := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add]
  simp only [rowFinite,FiniteMeasure.toMeasure_mk]
  rw [←Measure.restrict_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc h.le h'.le]

def joinRows (S T : CentreSets) : CentreSets := fun j n v => S j n v ∪ T j n v

namespace WindowRows

variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)} {S T V : CentreSets}
  (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
  (hi' : ∀ n, Irrational (β n))

include hβ hm hi'

theorem segment_all (h : WindowRows d hα hi l M E S) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ w, w ∉ E n → OnSegment (actualFactors (atRow hα hi j) (d n) w).psi
      (l/2) (M+l/2) := by
  refine all_characters h.negligible ?_
  intro w hw
  exact on_segment d w (atRow hα hi j) hi hβ hm hi' (h.regular w hw).1
    (half_pos h.lower) (by linarith [h.lower,h.ordered])

theorem move (h : WindowRows d hα hi a b E S) (h' : WindowRows d hα hi l M E T)
    (ha : l ≤ a) (hb : b ≤ M) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ v, v ∉ E n → ∀ x ∈ S j n v,
      x ∈ Ioc l M ∧ accepted (atRow hα hi j) (d n) v l M x := by
  filter_upwards [h.inside j,h.segment_all hβ hm hi' j,h'.segment_all hβ hm hi' j,
    eventually_gt_atTop 0] with n hn h0 h1 hp v hv x hx
  obtain ⟨hx',⟨hs,hnum,hroot⟩,hbnd⟩ := hn v hv x hx
  have h₀ : x ∈ Ioc l M := ⟨ha.trans_lt hx'.1,hx'.2.trans hb⟩
  have h₁ : x ∈ Icc (l/2) (M+l/2) :=
    ⟨by linarith [h'.lower,h₀.1],by linarith [h'.lower,h₀.2]⟩
  exact ⟨h₀,⟨h₁,numbered_change (h1 _ hv) h₁ (h0 _ hv) hs (atRow hα hi j).sign hp hnum,
    hroot⟩,hbnd⟩

theorem join (h : WindowRows d hα hi l a E S) (h' : WindowRows d hα hi a M E T)
    (h₀ : WindowRows d hα hi l M E V) : WindowRows d hα hi l M E (joinRows S T) := by
  refine ⟨h₀.lower,h₀.ordered,h₀.regular,h₀.negligible,?_,?_,h₀.derivative,h₀.counts⟩
  · intro j
    filter_upwards [h.move hβ hm hi' h₀ le_rfl h'.ordered.le j,
      h'.move hβ hm hi' h₀ h.ordered.le le_rfl j] with n h1 h2 v hv x hx
    exact (Finset.mem_union.mp hx).elim (h1 v hv x) (h2 v hv x)
  intro j n hn w hw
  have ht := (h.weak j n hn w hw).add (h'.weak j n hn w hw)
  rw [rowFinite_join h.ordered h'.ordered j] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (h.inside j),hn.eventually (h'.inside j),hw] with i h1 h2 hi
  refine (centreMeasure_union _ (Finset.disjoint_left.mpr ?_)).symm
  intro x hx hy
  exact (h2 _ hi _ hy).1.1.not_ge (h1 _ hi _ hx).1.2

theorem enlarge (h : WindowRows d hα hi l M E S) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) (hL : 0 < L) (hl : L < l)
    (hM : M < U) :
    ∃ T, WindowRows d hα hi L U E T ∧ ∀ j n v, S j n v ⊆ T j n v := by
  obtain ⟨S₁,h₁⟩ := window_rows_for d hα hi hβ hm hi' hc ht hL hl h.negligible h.regular
  obtain ⟨S₂,h₂⟩ := window_rows_for d hα hi hβ hm hi' hc ht
    (h.lower.trans h.ordered) hM h.negligible h.regular
  obtain ⟨_,h₃⟩ := window_rows_for d hα hi hβ hm hi' hc ht hL
    (hl.trans h.ordered) h.negligible h.regular
  obtain ⟨_,h₄⟩ := window_rows_for d hα hi hβ hm hi' hc ht hL
    ((hl.trans h.ordered).trans hM) h.negligible h.regular
  exact ⟨_,join hβ hm hi' (join hβ hm hi' h₁ h h₃) h₂ h₄,
    fun j n v => Finset.subset_union_right.trans Finset.subset_union_left⟩

end WindowRows
end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_det.md (15). For finitely many rows,
extract all the retained limits on a common subsequence. Each
limit is dominated by the positive measure of its own row. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction Classical
namespace XXZ.Step70.Angles.Potential.WindowRows
open Step33 Step37.FcWronskian Volume.Slice

variable {α l M C : ℝ} {β : ℕ → ℝ} {k : ℕ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α} {S : CentreSets}
  {n : ℕ → ℕ} {w : ∀ i, Word (n i)}
  {T : ℕ → ℕ → Finset ℝ}

theorem row_subsequence {m ψ : ℕ → ℕ} {V : ℕ → Finset ℝ} {μ : Measure ℝ}
    (h : Row l M m V μ) (hψ : StrictMono ψ) :
    Row l M (m ∘ ψ) (V ∘ ψ) μ :=
  ⟨h.lower,h.ordered,h.bounded,h.finite,hψ.tendsto_atTop.eventually h.inside,
    fun g => (h.weak g).comp hψ.tendsto_atTop⟩

theorem selected_rows (h : WindowRows d hα hi l M E S)
    (hn : Tendsto n atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (n i))
    (hc : ∀ j < k, (ordinaryRow α j).Bounded C)
    (ht : ∀ j < k, ∀ᶠ i in atTop, T j i ⊆ S j (n i) (w i)) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → Measure ℝ), StrictMono φ ∧
      Rows l M C k (n ∘ φ) (ordinaryRow α) (fun j => T j ∘ φ) τ := by
  induction k with
  | zero =>
    exact ⟨id,fun _ => 0,strictMono_id,hc,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨φ,τ,hφ,hτ⟩ := ih (fun j hj => hc j (by omega)) (fun j hj => ht j (by omega))
    have hT := hφ.tendsto_atTop.eventually (ht k (Nat.lt_succ_self _))
    have hw' : ∀ᶠ i in atTop, w (φ i) ∉ E (n (φ i)) := hφ.tendsto_atTop.eventually hw
    obtain ⟨ρ,hρ,hρ',ψ,hψ,hwk⟩ :=
      h.selected_subset (T:=T k ∘ φ) (w:=fun i => w (φ i))
        (hn.comp hφ.tendsto_atTop) hw' k hT
    have hv : Row l M (n ∘ (φ ∘ ψ)) (T k ∘ (φ ∘ ψ)) ρ := by
      have hinside : ∀ᶠ i in atTop, ∀ x ∈ T k i, x ∈ Icc l M := by
        filter_upwards [h.mem hn hw k,ht k (Nat.lt_succ_self _)] with i hi hi' x hx using
          hi x (hi' hx)
      have := positive_finite hα k
      exact ⟨h.lower,h.ordered.le,hρ',isFiniteMeasure_of_le _ hρ,
        (hφ.comp hψ).tendsto_atTop.eventually hinside,hwk⟩
    refine ⟨φ ∘ ψ,fun j => if j = k then ρ else τ j,hφ.comp hψ,hc,?_,?_,?_⟩
    · intro j hj
      by_cases he : j = k
      · subst j
        simpa using hv
      rw [ite_eq_right he]
      exact row_subsequence (m:=n ∘ φ) (V:=T j ∘ φ) (ψ:=ψ) (hτ.row j (by omega)) hψ
    · intro j hj
      rw [ite_eq_right (by omega : j ≠ k)]
      exact hτ.empty j (by omega)
    intro j hj
    by_cases he : j = k
    · subst j
      simpa using hρ
    rw [ite_eq_right he]
    exact hτ.dominated j (by omega)

theorem selected_weak {ι : ℕ → Type*} {I : ∀ i, Finset (ι i)} {x : ∀ i, ι i → ℝ}
    (h : WindowRows d hα hi l M E S)
    (hn : Tendsto n atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (n i)) (j : ℕ)
    (hx : ∀ᶠ i in atTop, ∀ t ∈ I i, x i t ∈ S j (n i) (w i))
    (hi : ∀ᶠ i in atTop, InjOn (x i) (↑(I i) : Set (ι i))) :
    ∃ τ : Measure ℝ, τ ≤ (ordinaryRow α j).positive ∧ (∀ᵐ y ∂τ, y ∈ Icc l M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ →ᵇ ℝ,
        Tendsto (fun i => (∑ t ∈ I (φ i), g (x (φ i) t))/n (φ i)) atTop
          (𝓝 (∫ y, g y ∂τ)) := by
  obtain ⟨τ,hτ,hτ',φ,hφ,hg⟩ :=
    weak_indexed (h.weak j n hn w hw) (h.mem hn hw j) hx hi
  exact ⟨τ,hτ.trans Measure.restrict_le_self,hτ',φ,hφ,hg⟩

end XXZ.Step70.Angles.Potential.WindowRows
end

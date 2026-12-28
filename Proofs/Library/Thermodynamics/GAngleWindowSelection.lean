import XXZ.PhaseFourGAngleWindowPrefix

/-! Step 70, step70_det.md §§2–3. For a fixed target window, the weak
convergence of the measures of each class, tested at the constant one,
gives its count. The union of the exceptional sets over the fixed prefix
still has vanishing branch fraction. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

def Typical (P : ∀ n, Ω n → Prop) : Prop :=
  ∃ E : ∀ n, Finset (Ω n), Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ ω, ω ∉ E n → P n ω

variable {P Q : ∀ n, Ω n → Prop}

theorem Typical.of_forall (h : ∀ n ω, P n ω) : Typical P := by
  refine ⟨fun _ => ∅,?_,Eventually.of_forall fun n ω _ => h n ω⟩
  simp only [fraction,Finset.card_empty,Nat.cast_zero,zero_div]
  exact tendsto_const_nhds

theorem Typical.mono (h : Typical P) (hPQ : ∀ n ω, P n ω → Q n ω) : Typical Q := by
  obtain ⟨E,hE,hP⟩ := h
  refine ⟨E,hE,?_⟩
  filter_upwards [hP] with n hn ω hω
  exact hPQ n ω (hn ω hω)

theorem fraction_union_tendsto [∀ n, DecidableEq (Ω n)] {E F : ∀ n, Finset (Ω n)}
    (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0))
    (hF : Tendsto (fun n => fraction (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => fraction (E n ∪ F n)) atTop (𝓝 0) := by
  have h := hE.add hF
  rw [add_zero] at h
  refine squeeze_zero (fun _ => by unfold fraction; positivity) ?_ h
  intro n
  simp only [fraction,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_union_le _ _)) (Nat.cast_nonneg _)

theorem Typical.and (h : Typical P) (k : Typical Q) : Typical (fun n ω => P n ω ∧ Q n ω) := by
  classical
  obtain ⟨E,hE,hP⟩ := h
  obtain ⟨F,hF,hQ⟩ := k
  refine ⟨fun n => E n ∪ F n,fraction_union_tendsto hE hF,?_⟩
  filter_upwards [hP,hQ] with n hp hq ω hω
  simp only [Finset.mem_union,not_or] at hω
  exact ⟨hp ω hω.1,hq ω hω.2⟩

theorem Typical.finset {ι : Type*} (I : Finset ι) (R : ι → ∀ n, Ω n → Prop)
    (h : ∀ i ∈ I, Typical (R i)) : Typical (fun n ω => ∀ i ∈ I, R i n ω) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact Typical.of_forall (by simp)
  | @insert i I _ ih =>
    have hi := h i (Finset.mem_insert_self i I)
    have hI := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine (hi.and hI).mono fun n ω he j hj => ?_
    rcases Finset.mem_insert.mp hj with hji | hjI
    · subst j
      exact he.1
    · exact he.2 j hjI

/-- Counts at a single fixed prefix and interval. The last argument
is the class index and the count is of centers, not of members. -/
def observedCount (α : ℝ) (k : ℕ) (count : ℕ → ℕ) :=
  ∑ j ∈ Finset.range k, (ordinaryRow α j).len * count j

def OccupationAt (α : ℝ) (k : ℕ) (l M : ℝ) (count : ∀ n, Ω n → ℕ → ℕ) : Prop :=
  ∀ j < k, ∀ ε : ℝ, 0 < ε → Typical (fun n ω =>
    |(count n ω j:ℝ)/n - targetRow α l M j| < ε)

theorem OccupationAt.lower {α l M : ℝ} {k : ℕ} {count : ∀ n, Ω n → ℕ → ℕ}
    (h : OccupationAt α k l M count) {ε : ℝ} (hε : 0 < ε) :
    Typical (fun n ω => targetMass α k l M - ε < (observedCount α k (count n ω):ℝ)/n) := by
  let w := fun j => ((ordinaryRow α j).len:ℝ)
  let W := ∑ j ∈ Finset.range k, w j
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  let δ := ε / (W+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : W*δ < ε := by
    have he : (W+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  have ht := Typical.finset (Finset.range k)
    (fun j n (ω : Ω n) => |(count n ω j:ℝ)/n - targetRow α l M j| < δ)
    (fun j hj => h j (Finset.mem_range.mp hj) δ hd)
  refine ht.mono ?_
  intro n ω hn
  have hj (j : ℕ) (hi : j ∈ Finset.range k) :
      w j * targetRow α l M j ≤ w j * ((count n ω j:ℝ)/n) + w j * δ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith [(abs_lt.mp (hn j hi)).1]
  have hs := Finset.sum_le_sum hj
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hs
  have he : (observedCount α k (count n ω):ℝ)/n =
      ∑ j ∈ Finset.range k, w j * ((count n ω j:ℝ)/n) := by
    simp only [observedCount,Nat.cast_sum,Nat.cast_mul,Finset.sum_div,mul_div_assoc,w]
  rw [he]
  change (∑ j ∈ Finset.range k, w j * targetRow α l M j) - ε < _
  change _ ≤ _ + W*δ at hs
  linarith

end XXZ.Step70.Angles

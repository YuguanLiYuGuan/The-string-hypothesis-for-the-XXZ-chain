import AnnalsGibbs.Compact

/-! High-probability assertions on changing finite sets. No independence
or choice of a coupling between different chain lengths is needed. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter XXZ.AnnalsGibbs.Inversion
open scoped Topology Classical
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]

structure Weights (ι : ℕ → Type) [∀ L, Fintype (ι L)] where
  p : ∀ L, ι L → ℝ
  pos : ∀ L i, 0 ≤ p L i
  total : ∀ᶠ L in atTop, ∑ i, p L i = 1

variable (w : Weights ι)
def fail (s : Set (Sigma ι)) (L : ℕ) :=
  ∑ i : ι L, if (⟨L,i⟩ : Sigma ι) ∈ s then 0 else w.p L i

theorem pos (s : Set (Sigma ι)) (L : ℕ) : 0 ≤ fail w s L := by
  apply Finset.sum_nonneg
  intro i _
  split <;> first | exact le_rfl | apply w.pos

def large : Filter (Sigma ι) where
  sets := {s | Tendsto (fail w s) atTop (𝓝 0)}
  univ_sets := by
    change Tendsto (fail w Set.univ) atTop (𝓝 0)
    exact tendsto_const_nhds.congr (fun L => by simp [fail])
  sets_of_superset := by
    intro s t hs hst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (pos w t)
    intro L
    apply Finset.sum_le_sum
    intro i _
    by_cases h : (⟨L,i⟩ : Sigma ι) ∈ s
    · simp [h,hst h]
    simp only [ite_eq_right h]
    split <;> first | exact le_rfl | apply w.pos
  inter_sets := by
    intro s t hs ht
    have h : Tendsto (fun L => fail w s L + fail w t L) atTop (𝓝 0) :=
      zero_add (0:ℝ) ▸ (show Tendsto (fail w s) atTop (𝓝 0) from hs).add ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (pos w _)
    intro L
    dsimp only [fail]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hh := w.pos L i
    by_cases a : (⟨L,i⟩ : Sigma ι) ∈ s <;>
      by_cases b : (⟨L,i⟩ : Sigma ι) ∈ t <;> simp [a,b,hh]

theorem eventually_iff (P : Sigma ι → Prop) :
    (∀ᶠ x in large w, P x) ↔ Tendsto (fail w {x | P x}) atTop (𝓝 0) := Iff.rfl

instance : (large w).NeBot := by
  refine ⟨fun he => ?_⟩
  have h := empty_mem_iff_bot.mpr he
  have h' : Tendsto (fail w ∅) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [w.total] with L hl
    simp [fail,hl]
  exact zero_ne_one (tendsto_nhds_unique (show Tendsto (fail w ∅) atTop (𝓝 0) from h) h')

theorem length : Tendsto (@Sigma.fst ℕ ι) (large w) atTop := by
  apply tendsto_atTop.2
  intro b
  rw [eventually_iff]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop b] with L h
  simp [fail,h]

theorem compact {K : Set ℂ} (F : ∀ L, ι L → ℂ → ℂ) (g : ℕ → ℝ)
    (h : Tendsto (fun L => bad (w.p L) (F L) K (g L)) atTop (𝓝 0)) :
    ∀ᶠ x in large w, ∀ z ∈ K, ‖F x.1 x.2 z‖ ≤ g x.1 := by
  rw [eventually_iff]
  apply h.congr
  intro L
  unfold bad fail
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.mem_ofPred_eq]
  by_cases a : ∀ z ∈ K, ‖F L i z‖ ≤ g L
  · have b : ¬ ∃ z ∈ K, g L < ‖F L i z‖ := by simpa using a
    simp [b]
  have b : ∃ z ∈ K, g L < ‖F L i z‖ := by simpa using a
  simp [a,b]

#print axioms length
#print axioms compact
end XXZ.StringsIX.Prob
end

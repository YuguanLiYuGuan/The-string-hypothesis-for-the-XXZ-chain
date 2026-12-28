import XXZ.PhaseFourGAnglePotentialSelection

/-! Step 70, step70_assignment.md §5 and step70_det.md §2.
The selected centres for a character depend only on that character.
One common exceptional set of characters therefore suffices for
all the rows and windows in the occupation statement. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M c a : ℝ} {n j : ℕ} {β : ℕ → ℝ}
  {E : ∀ n, Finset (Word n)}

theorem budget_fraction (he : ∀ᶠ n in atTop, ((E n).card:ℝ) ≤ Fusion.Band.budget n) :
    Tendsto (fun n => fraction (E n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => exp (-√(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold fraction;positivity) ?_ ht
  filter_upwards [he] with n hn
  have hp : (0:ℝ) < Fintype.card (Word n) := Nat.cast_pos.mpr (by
    rw [sector_card];exact Nat.choose_pos (by omega))
  rw [fraction,div_le_iff₀ hp,mul_comm]
  exact hn

theorem nonexceptional (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ w, w ∉ E n := by
  filter_upwards [hE.eventually_lt_const zero_lt_one] with n hn
  by_contra! h
  have he : E n = Finset.univ := Finset.eq_univ_of_forall h
  have hp : (0:ℝ) < Fintype.card (Word n) := Nat.cast_pos.mpr (by
    rw [sector_card];exact Nat.choose_pos (by omega))
  rw [he,fraction,Finset.card_univ,div_self hp.ne'] at hn
  exact lt_irrefl _ hn

/-- If a property holds eventually on every sequence outside E,
it eventually holds simultaneously on all characters outside E. -/
theorem all_characters {P : ∀ n, Word n → Prop}
    (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0))
    (h : ∀ w : ∀ n, Word n, (∀ᶠ n in atTop, w n ∉ E n) → ∀ᶠ n in atTop, P n (w n)) :
    ∀ᶠ n in atTop, ∀ w, w ∉ E n → P n w := by
  have hs (n) : ∃ v : Word n, ((∃ x, x ∉ E n) → v ∉ E n) ∧
      (P n v → ∀ x, x ∉ E n → P n x) := by
    by_cases hu : ∀ x, x ∉ E n → P n x
    · by_cases hv : ∃ x, x ∉ E n
      · exact ⟨hv.choose,fun _ => hv.choose_spec,fun _ => hu⟩
      have ht : Nonempty (Word n) := Fintype.card_pos_iff.mp
        (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
      exact ⟨Classical.choice ht,fun h => (hv h).elim,fun _ => hu⟩
    push Not at hu
    obtain ⟨x,hx,hx'⟩ := hu
    exact ⟨x,fun _ => hx,fun h => (hx' h).elim⟩
  choose w hw using hs
  have h₀ : ∀ᶠ n in atTop, w n ∉ E n :=
    (nonexceptional hE).mono fun n hn => (hw n).1 hn
  exact (h w h₀).mono fun n hn => (hw n).2 hn

variable (d : ∀ n, Step65.Physical.Data n (β n))

def centres (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (l M : ℝ)
    (n : ℕ) (v : Word n) (j : ℕ) : Finset ℝ :=
  rowCentres (atRow hα hi j) (d n) v l M (l/4) (targetRow α l M j)

def observed (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) : WindowCounts Word :=
  fun _ l M n v j => (centres d hα hi l M n v j).card

theorem centres_spec (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (l M : ℝ) (n : ℕ) (v : Word n) (j : ℕ) :
    ∀ x ∈ centres d hα hi l M n v j,
      SingleCentre (atRow hα hi j) (d n) v (l/2) (M+l/2) x := by
  have h := rowCentres_spec (atRow hα hi j) (d n) v l M (l/4) (targetRow α l M j)
  intro x hx
  have hx' := h x hx
  rw [show l-2*(l/4) = l/2 by ring,show M+2*(l/4) = M+l/2 by ring] at hx'
  exact hx'

def RegularCharacters (α : ℝ) (E : ∀ n, Finset (Word n)) : Prop :=
  ∀ w : ∀ n, Word n, (∀ᶠ n in atTop, w n ∉ E n) →
    Fusion.Band.Small d w α ∧ (∀ᵐ x : ℝ, AdjacentOrders d w x α)

theorem occupation (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0))
    (hf : RegularCharacters d α E) :
    Occupation α (observed d hα hi) := by
  intro k l M _ hl hM j _ ε hε
  refine ⟨E,hE,all_characters hE ?_⟩
  intro w hw
  obtain ⟨hsmall,ho⟩ := hf w hw
  have h := rowCentres_tendsto d w hα hi j hβ hm hi' hc ht ho
    (show 0 < l-2*(l/4) by linarith) hM.le (by positivity) hsmall
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [Real.dist_eq] at hn
  exact hn

theorem occupation_of_budget (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (hE : ∀ᶠ n in atTop, ((E n).card:ℝ) ≤ Fusion.Band.budget n)
    (hf : RegularCharacters d α E) :
    Occupation α (observed d hα hi) :=
  occupation d hα hi hβ hm hi' hc ht (budget_fraction hE) hf

end XXZ.Step70.Angles.Potential
end

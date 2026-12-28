import StringsIX.SelectFixed

/-! If a diagonal matrix has as many distinct eigenvalues as every
linear combination A+cB, then B is constant on the eigenspaces of A.
A single c avoids all accidental collisions in the finite spectrum. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
open scoped Classical
variable {J : Type} [Fintype J]

def distinct (f : J → ℂ) := (univ.image f).card

theorem distinct_le (f : J → ℂ) : distinct f ≤ Fintype.card J := by
  unfold distinct
  exact card_image_le.trans_eq card_univ

theorem distinct_partition {f g : J → ℂ} (h : ∀ i j, f i = f j → g i = g j) :
    distinct g ≤ distinct f ∧ (distinct f ≤ distinct g → ∀ i j, g i = g j → f i = f j) := by
  let p : ℂ → ℂ := fun z => if hz : ∃ i, f i = z then g hz.choose else 0
  have he (i) : p (f i) = g i := by
    have hi : ∃ j, f j = f i := ⟨i,rfl⟩
    unfold p
    rw [dite_eq_left hi]
    exact h _ _ hi.choose_spec
  have hi : (univ.image f).image p = univ.image g := by
    rw [image_image,show p ∘ f = g from funext he]
  unfold distinct
  rw [← hi]
  refine ⟨card_image_le,fun hle i j hh => ?_⟩
  apply card_image_iff.mp (le_antisymm card_image_le hle)
    (mem_image_of_mem f (mem_univ i)) (mem_image_of_mem f (mem_univ j))
  rw [he,he,hh]

theorem separated {f g : J → ℂ}
    (h : ∀ z : ℂ, distinct (fun i => f i + z*g i) ≤ distinct f) :
    ∀ i j, f i = f j → g i = g j := by
  let bad := univ.image fun p : J × J => (f p.2 - f p.1) / (g p.1 - g p.2)
  obtain ⟨z,hz⟩ := bad.exists_notMem
  let u := fun i => f i + z*g i
  have hg (i j) (he : u i = u j) : g i = g j := by
    by_contra hn
    apply hz
    refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    dsimp only [u] at he
    linear_combination -he
  have hf (i j) (he : u i = u j) : f i = f j := by
    dsimp only [u] at he
    rw [hg i j he] at he
    exact add_right_cancel he
  exact fun i j h' => hg _ _ ((distinct_partition hf).2 (h z) i j h')

theorem distinct_near {x : ℝ} {g : ℝ → J → ℂ} (hc : ∀ j, ContinuousAt (fun t => g t j) x) :
    ∀ᶠ y in 𝓝 x, distinct (g x) ≤ distinct (g y) := by
  have hh (i j) : ∀ᶠ y in 𝓝 x, g y i = g y j → g x i = g x j := by
    by_cases he : g x i = g x j
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr he)] with y hy
    exact fun h => (hy (sub_eq_zero.mpr h)).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with y hy
  exact (distinct_partition hy).1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.distinct_partition
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.separated
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.distinct_near
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end

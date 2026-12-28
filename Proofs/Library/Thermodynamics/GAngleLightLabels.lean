import XXZ.PhaseFourGAngleLightBuffer
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Bind

/-! Step 70, step70_assignment.md §§4–5. To sum the divisor of a
shifted polynomial over a component, count the labelled lifts with
center in that component. The two possible lifts are distinguished
by their real coordinates for terms with nonzero real part. -/
noncomputable section
open Metric Set
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

theorem count_pair {X Y : Type*} [AddGroup X] [DecidableEq X] [DecidableEq Y]
    (s : Multiset Y) (φ : Y → X) (p : X) (v : Y) (hp : p ≠ -p)
    (h : ∀ y, v = y ↔ p = φ y ∨ p = -φ y) :
    (s.bind fun y => {φ y,-φ y}).count p = s.count v := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.cons_bind,Multiset.count_add,ih,Multiset.count_cons v y,add_comm]
    congr 1
    change (Multiset.cons (φ y) {-φ y}).count p = _
    rw [Multiset.count_cons,Multiset.count_singleton]
    by_cases h₁ : p = φ y
    · have h₂ : p ≠ -φ y := by rw [←h₁];exact hp
      rw [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left ((h y).mpr (.inl h₁)),zero_add]
    rw [ite_eq_right h₁,add_zero]
    by_cases h₂ : p = -φ y
    · rw [ite_eq_left h₂,ite_eq_left ((h y).mpr (.inr h₂))]
    rw [ite_eq_right h₂,ite_eq_right (fun he => h₂ (((h y).mp he).resolve_left h₁))]

theorem count_labels {X ι : Type*} [DecidableEq X] (s : Multiset X) (I : Finset ι)
    (q : ι → X) (hs : ∀ g : X → ℕ, (s.map g).sum = ∑ i ∈ I, g (q i)) (x : X) :
    s.count x = (I.filter (fun i => q i = x)).card := by
  let g (y : X) : ℕ := if y = x then 1 else 0
  have he : s.count x = (s.map g).sum := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons y s ih =>
      rw [Multiset.count_cons,Multiset.map_cons,Multiset.sum_cons,ih,add_comm]
      simp only [g,eq_comm]
  rw [he,hs]
  exact Finset.sum_boole _ _

theorem count_fibres {X ι : Type*} [DecidableEq X] (I : Finset ι)
    (f : ι → X) {d : X → ℤ} (h : ∀ x, d x = ((I.filter (fun i => f i = x)).card : ℤ)) :
    (∑ᶠ x, d x) = (I.card : ℤ) := by
  have hsub : Function.support d ⊆ I.image f := by
    intro x hx
    by_contra hn
    have he : I.filter (fun i => f i = x) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      exact hn (Finset.mem_image.mpr ⟨i,hi,he⟩)
    exact hx (by rw [h,he];simp)
  rw [finsum_eq_sum_of_support_subset d hsub]
  calc
    _ = ∑ x ∈ I.image f, ∑ i ∈ I, if f i = x then (1:ℤ) else 0 :=
      Finset.sum_congr rfl fun x _ => (h x).trans (Finset.sum_boole _ _).symm
    _ = ∑ _i ∈ I, (1:ℤ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.mem_image_of_mem f hi]
    _ = _ := by simp

namespace Family
variable {p : ℝ} {ι : Type*} {F : Family p ι} {K : Set ℂ} {a : AddCircle p}
  {r l M : ℝ}

theorem labels_over_point (hp : 0 < p) {z : ℂ} (hz : z ∈ K) (hi : |z.im| ≤ p/8) :
    (F.indicesAt a K).filter (fun i => center a (F.atom i) = z) =
      F.small.filter (fun i => F.atom i = project a z) := by
  ext i
  rw [Finset.mem_filter,mem_indicesAt,Finset.mem_filter]
  constructor
  · rintro ⟨⟨h,_⟩,he⟩
    exact ⟨h,by rw [←he,project_center]⟩
  rintro ⟨h,he⟩
  rw [he,center_project hp a hi]
  exact ⟨⟨h,hz⟩,rfl⟩

theorem sum_labels (hp : 0 < p) (hi : ∀ z ∈ K, |z.im| ≤ p/8)
    {d : ℂ → ℤ} (hd : Function.support d ⊆ K)
    (hv : ∀ z ∈ K, d z = ((F.small.filter fun i => F.atom i = project a z).card : ℤ)) :
    (∑ᶠ z, d z) = ((F.indicesAt a K).card : ℤ) := by
  apply count_fibres _ (fun i => center a (F.atom i))
  intro z
  by_cases hz : z ∈ K
  · rw [labels_over_point hp hz (hi z hz),hv z hz]
  have h0 : d z = 0 := Classical.byContradiction fun hn => hz (hd hn)
  have he : (F.indicesAt a K).filter (fun i => center a (F.atom i) = z) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hh => ?_
    obtain ⟨hh,he⟩ := Finset.mem_filter.mp hh
    exact hz (he ▸ (mem_indicesAt.mp hh).2)
  rw [h0,he];simp

theorem Valid.sum_chosen (hv : F.Valid) (hs : F.short r) (hr : r ≤ p/8)
    {d : Set ℂ → ℂ → ℤ} (hd : ∀ K ∈ F.chosen l M r, Function.support (d K) ⊆ K)
    (he : ∀ K ∈ F.chosen l M r, ∀ z ∈ K,
      d K z = ((F.small.filter fun i => F.atom i = project a z).card : ℤ)) :
    (∑ K ∈ F.chosen l M r, (∑ᶠ z, d K z).toNat) =
      ∑ K ∈ F.chosen l M r, (F.indicesAt a K).card := by
  refine Finset.sum_congr rfl fun K hK => ?_
  have hi (z : ℂ) (hz : z ∈ K) : |z.im| ≤ p/8 := by
    linarith [(hs.location hK hz).2,hv.period]
  rw [sum_labels hv.period hi (hd K hK) (he K hK),Int.toNat_natCast]

end Family
end XXZ.Step70.Angles.Assignment.Discs
end

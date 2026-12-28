import StringsIX.OpSegAngles
import Mathlib.MeasureTheory.Measure.Restrict

/-! Horizontal line measures, §6, "Determination of the line measures".
Sets L θ can exclude x=0. An irrational orbit may have one missing
edge; every vertex then retains one intact infinite tail. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 650000

variable {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {L : G → Set X} {a q : G}


def delta (L : G → Set X) (μ ν : Measure X) (s : Set X) (z : G) :=
  μ.real (s ∩ L z) - ν.real (s ∩ L z)

omit [AddCommGroup G] in
theorem tail_zero (hL : ∀ z, MeasurableSet (L z)) (hd : Pairwise (fun x y =>
    Disjoint (L x) (L y))) {s : Set X} (hs : MeasurableSet s) {u : ℕ → G}
    (hu : Function.Injective u) (he : ∀ j, delta L μ ν s (u j) = delta L μ ν s (u 0)) :
    delta L μ ν s (u 0) = 0 := by
  have hm (ρ : Measure X) [IsFiniteMeasure ρ] :
      Summable fun j => ρ.real (s ∩ L (u j)) := by
    apply summable_measure_toReal (fun _ => hs.inter (hL _))
    exact fun _ _ hij => (hd (hu.ne hij)).mono inter_subset_right inter_subset_right
  have ht : Tendsto (fun j => delta L μ ν s (u j)) atTop (𝓝 0) :=
    ((hm μ).sub (hm ν)).tendsto_atTop_zero
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun j => (he j).symm)) ht

omit [AddCommGroup G] in
theorem restore {z : G} (h : ∀ s, MeasurableSet s → delta L μ ν s z = 0) :
    μ.restrict (L z) = ν.restrict (L z) := by
  ext s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (h s hs))

omit [AddCommGroup G] in
theorem fill {J : Set G} (hc : J.Countable)
    (he : ∀ z ∈ J, μ.restrict (L z) = ν.restrict (L z))
    (hf : ν.restrict (⋃ z ∈ J, L z) = ν)
    (hm : ν univ = μ univ) : μ = ν := by
  have hw := (Measure.restrict_biUnion_congr (t:=L) hc).mpr he
  rw [hf] at hw
  exact (Measure.eq_of_le_of_measure_univ_eq (by rw [← hw]; exact Measure.restrict_le_self :
    ν ≤ μ) hm).symm


/-- Tests across an edge must use the same horizontal Borel set on
both lines. The vertical coordinate can be forgotten on each slice. -/
structure Chart {H : Type*} [MeasurableSpace H] (L : G → Set X) (π : X → H) : Prop where
  project : Measurable π
  inverse : ∀ z, ∃ embed : H → X, Measurable embed ∧ ∀ x ∈ L z, embed (π x) = x

omit [AddCommGroup G] in
theorem Chart.restore {H : Type*} [MeasurableSpace H] {π : X → H} (hc : Chart L π)
    {z : G} (h : ∀ s, MeasurableSet s → delta L μ ν (π ⁻¹' s) z = 0) :
    μ.restrict (L z) = ν.restrict (L z) := by
  apply LineMeasures.restore
  intro s hs
  obtain ⟨e,he,hi⟩ := hc.inverse z
  have h' := h _ (he hs)
  have hS : (π ⁻¹' (e ⁻¹' s)) ∩ L z = s ∩ L z := by
    ext x
    change e (π x) ∈ s ∧ x ∈ L z ↔ x ∈ s ∧ x ∈ L z
    constructor
    · rintro ⟨ht,hx⟩
      rw [hi _ hx] at ht
      exact ⟨ht,hx⟩
    · rintro ⟨ht,hx⟩
      exact ⟨by rw [hi _ hx]; exact ht,hx⟩
  unfold delta at *
  rwa [hS] at h'

theorem infinite_tail {H : Type*} [MeasurableSpace H] {π : X → H} (hc : Chart L π) {z : G} (ha : Function.Injective fun j : ℤ => j • a)
    (hL : ∀ z, MeasurableSet (L z)) (hd : Pairwise (fun x y => Disjoint (L x) (L y)))
    (he : ∀ k : ℤ, z + k • a ≠ q →
      ∀ s, MeasurableSet s →
        delta L μ ν (π ⁻¹' s) (z + k • a) = delta L μ ν (π ⁻¹' s) (z + k • a + a)) :
    μ.restrict (L z) = ν.restrict (L z) := by
  apply hc.restore
  intro s hs
  have ht : (∀ j : ℕ, z + (j:ℤ) • a ≠ q) ∨
      (∀ j : ℕ, z + (-((j:ℤ)+1)) • a ≠ q) := by
    by_cases h : ∀ j : ℕ, z + (j:ℤ) • a ≠ q
    · exact .inl h
    push Not at h
    obtain ⟨k,hk⟩ := h
    exact .inr fun j hj => by have := ha (add_left_cancel (hk.trans hj.symm)); omega
  have lin (i : ℤ) : z+i • a + a = z+(i+1) • a := by simp [add_smul,add_assoc]
  rcases ht with ht|ht
  · let u := fun j : ℕ => z + (j:ℤ) • a
    have hu : Function.Injective u := fun j k h => by
      exact_mod_cast ha (add_left_cancel h)
    rw [show z = u 0 by simp [u]]
    apply tail_zero hL hd (hc.project hs) hu
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hh := he _ (ht j) s hs
      rw [lin] at hh
      simpa only [u,Nat.cast_succ] using hh.symm.trans ih
  · let u := fun j : ℕ => z + (-(j:ℤ)) • a
    have hu : Function.Injective u := fun j k h => by
      have h' := ha (add_left_cancel h)
      omega
    rw [show z = u 0 by simp [u]]
    apply tail_zero hL hd (hc.project hs) hu
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hh := he _ (ht j) s hs
      rw [lin, show -((j:ℤ)+1)+1 = -j by ring] at hh
      simpa only [u,Nat.cast_succ] using hh.trans ih

#print axioms infinite_tail
#print axioms fill
end XXZ.StringsIX.LineMeasures
end

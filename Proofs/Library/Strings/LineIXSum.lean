import StringsIX.LineIXRow
import Mathlib.MeasureTheory.Measure.Restrict

/-! Countably many string types. Only the total mass is used for
summability of all horizontal tests, including irrational angles. -/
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

namespace Rows
open scoped Classical
variable {J H : Type*} [Countable J] [MeasurableSpace H]
  {π : X → H} {Φ : G → H → X} {u : J → G} {l : J → ℕ}
  {m : J → Measure H} [∀ j, IsFiniteMeasure (m j)]

def model (Φ : G → H → X) (u : J → G) (a : G) (l : J → ℕ) (m : J → Measure H) :=
  Measure.sum fun j => row Φ (u j) a (l j) (m j)

theorem total (hΦ : ∀ z, Measurable (Φ z)) :
    model Φ u a l m univ = ∑' j, l j * m j univ := by
  simp only [model,Measure.sum_apply_of_countable,mass hΦ]

theorem horizontal {ν : J → Measure X} [IsFiniteMeasure (Measure.sum ν)] (S : Set X) :
    HasSum (fun j => (ν j).real S) ((Measure.sum ν).real S) := by
  have ht : ∑' j, ν j S ≠ ⊤ := by
    rw [← Measure.sum_apply_of_countable]
    exact measure_ne_top _ _
  have he (j : J) : ν j S ≠ ⊤ := ne_top_of_le_ne_top ht (le_tsum (fun i => ν i S) j)
  rw [measureReal_def,Measure.sum_apply_of_countable,ENNReal.tsum_toReal_eq he]
  exact (ENNReal.summable_toReal ht).hasSum

theorem endpoints (hΦ : ∀ z, Measurable (Φ z))
    (hp : ∀ z r, π (Φ z r) = r)
    (hL : ∀ z, MeasurableSet (L z)) (hl : ∀ x z r, Φ z r ∈ L x ↔ x = z)
    (hπ : Measurable π) (hm : (∑' j, l j * m j univ) ≠ ⊤)
    (z : G) (a : G) {S : Set H} (hS : MeasurableSet S) :
    let ρ := model Φ u a l m
    HasSum (fun j => (if z = u j + l j • a then (m j).real S else 0) -
      (if z = u j then (m j).real S else 0))
      (ρ.real ((π ⁻¹' S) ∩ L z) - ρ.real ((π ⁻¹' S) ∩ L (z+a))) := by
  let ν := fun j => row Φ (u j) a (l j) (m j)
  have hi : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    change model Φ u a l m univ < ⊤
    rw [total hΦ]
    exact lt_top_iff_ne_top.mpr hm
  let W := fun b => (π ⁻¹' S) ∩ L b
  have he := (horizontal (ν:=ν) (W z)).sub (horizontal (ν:=ν) (W (z+a)))
  simp only [Pi.sub_apply,ν,W,jump hΦ hp hL hl hπ _ _ _ _ hS] at he
  exact he

theorem full (hΦ : ∀ z, Measurable (Φ z)) {U : Set X} (hU : MeasurableSet U)
    (hs : ∀ j, ∀ i : Fin (l j), ∀ᵐ y ∂m j, Φ (u j+(i.val+1) • a) y ∈ U) :
    (model Φ u a l m).restrict U = model Φ u a l m := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change model Φ u a l m Uᶜ = 0
  rw [model, Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro j
  rw [row,Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro i
  rw [Measure.map_apply (hΦ _) hU.compl]
  exact ae_iff.mp (hs j i)

#print axioms full
#print axioms total
#print axioms endpoints
end Rows
end XXZ.StringsIX.LineMeasures
end

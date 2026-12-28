import StringsIX.RatDifferentEarlier
import StringsIX.RatDifferentTrace
import StringsIX.RatDifferentBase
import StringsIX.RatDifferentY

/-! Lemma 6.4 for an infinite table. The index starts at zero, so
row 0 here is row 1 of the paper. The source, the two identities
for it, the exponential row formula and positive total densities
are inputs. The contradiction is derived on every nonempty open set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {P : Source W t} {T : ℕ → ℝ → ℝ}

structure Table (P : Source W t) (T : ℕ → ℝ → ℝ) where
  row : ℕ → Shape
  initial : ∃ c : ℂ, ∃ hn : c ≠ 0, row 0 = firstShape hn
  increasing : StrictMono (fun j => (row j).d)
  formula : ∀ j, (row j).Equation P (T j)
  positive : ∀ j x, 0 < T j x

namespace Table

def Phases (B : Table P T) := ∀ i j, Separated W ((B.row i).phase - (B.row j).phase)

variable (B : Table P T)

theorem zero_phases (hw : Separated W 0) (hs : ∀ i, (B.row i).phase = 0) : B.Phases := by
  intro i j
  simpa [hs] using hw

theorem plane_phases {a : ℝ} {P' : Source (Q.hyperbolic a) t} (A : Table P' T)
    (ha : Irrational (a / Real.pi)) (hs : ∀ i, ∃ m : ℤ, (A.row i).phase = m*Real.pi) :
    A.Phases := by
  intro i j
  obtain ⟨m,hm⟩ := hs i
  obtain ⟨n,hn⟩ := hs j
  rw [hm,hn,← sub_mul,← Int.cast_sub]
  exact separated_sinh ha _

theorem later (h : P.Identities) (hp : B.Phases)
    (hχ : t = 0 → ∃ z : ℝ, ∀ d y, P.Z t d y = (chi (|z|/2) d:ℂ))
    {i j : ℕ} (hij : i < j) {l r : ℝ} (hlr : l < r) (k : ℝ) :
    ¬ ∀ x ∈ Set.Ioo l r, T j x = k * T i x := by
  have hw : Separated W 0 := by simpa using hp 0 0
  refine Shape.not_proportional hw.nonzero (P.endpoints hw) ((B.formula j).realizes hw)
    ((B.formula i).realizes hw) (Shape.earlier (hp j i) (B.increasing hij))
    (h.family hw) hχ ?_ (fun _ => h.determinant hw _) hlr k
  intro _
  obtain ⟨c,hn,h₁⟩ := B.initial
  have hf := (B.formula 0).realizes hw
  rw [h₁] at hf
  exact h.first hw hn (B.positive 0) hf

theorem different (h : P.Identities) (hp : B.Phases)
    (hχ : t = 0 → ∃ z : ℝ, ∀ d y, P.Z t d y = (chi (|z|/2) d:ℂ))
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  intro he
  obtain ⟨x,hx⟩ := hu
  obtain ⟨l,r,hx',hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have hlr := hx'.1.trans hx'.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hk : k ≠ 0 := by
      intro hz
      exact (B.positive i x).ne' (by rw [he x hx,hz,zero_mul])
    apply B.later h hp hχ hlt hlr k⁻¹
    intro y hy
    rw [he y (hr hy),inv_mul_cancel_left₀ hk]
  exact B.later h hp hχ hgt hlr k (fun y hy => he y (hr hy))

theorem different_trace (h : P.Identities) (hp : B.Phases)
    (hχ : t = 0 → ∃ z : ℝ, ∀ d y, P.Z t d y = (trace z d:ℂ))
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  apply B.different h hp _ hij ho hu k
  intro ht
  obtain ⟨z,hz⟩ := hχ ht
  exact ⟨z,fun d y => by rw [hz,trace_eq]⟩

end Table

#print axioms XXZ.AnnalsGibbs.Distinct.Table.zero_phases
#print axioms XXZ.AnnalsGibbs.Distinct.Table.plane_phases
#print axioms XXZ.AnnalsGibbs.Distinct.Table.later
#print axioms XXZ.AnnalsGibbs.Distinct.Table.different
#print axioms XXZ.AnnalsGibbs.Distinct.Table.different_trace
end XXZ.AnnalsGibbs.Distinct
end

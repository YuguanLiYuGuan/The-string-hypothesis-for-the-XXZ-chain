import StringsIX.SelectResult
import StringsIX.SelectCylinder
import StringsIX.SelectOpen
import StringsIX.SelectSource

/-! Root measures on the actual angle-specialized lines. At each
target boundary condition select the entire basis and all coefficients
before choosing an eigenstate at any length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory

def passes (per : Bool) : ℕ := if per then 1 else 2

def Empirical (per : Bool) (L M : ℕ) (μ : Measure Point) : Prop :=
  if per then
    ∃ r j k : ℕ, ∃ u : Fin r → ℂ, j+r+k = M ∧
      μ = rootMeasure 1 L (positions u (project id) origin infinity j k)
  else
    ∃ r j : ℕ, ∃ u : Fin r → ℂ, r+j = M ∧
      μ = rootMeasure 2 L (positions (both u) (project id) origin infinity j j)

theorem Fixed.empirical {per : Bool} {L M : ℕ} {t b d : ℝ}
    {B : Frame L M} {τ : Values L M} {q : Coeff L M}
    (h : Fixed per L M t b d B τ q) (hL : 0 < L) (i : Sector L M) :
    ∃ μ, Empirical per L M μ ∧ PotentialIdentity L M (passes per)
      (polynomial per L M t b d τ q i) (projectedKernel id) μ := by
  cases per
  · obtain ⟨u,hk,_,_,_,hμ⟩ := h.open_measure hL i
    exact ⟨_,⟨_,_,u,Nat.add_sub_of_le hk,rfl⟩,hμ⟩
  obtain ⟨_,_,r,u,_,_,_,hn,_,_,_,hμ⟩ := h.periodic_measure hL i
  exact ⟨_,⟨r,_,_,u,hn,rfl⟩,hμ⟩

structure Selected (per : Bool) (L M k s : ℕ) (t b d : ℝ) where
  B : Frame L M
  τ : Values L M
  q : Coeff L M
  μ : Sector L M → Measure Point
  chosen : Prescribed per L M k s t b d B τ q
  joint : Fixed per L M t b d B τ q
  roots : ∀ i, Empirical per L M (μ i)
  potential : ∀ i, PotentialIdentity L M (passes per)
    (polynomial per L M t b d τ q i) (projectedKernel id) (μ i)

theorem selected {L M s : ℕ} {t : ℝ} (hr : Rellich (Sector L M)) (hn : sinh (I*t) ≠ 0)
    (hL : 0 < L) (hs : 0 < s) (per : Bool) (k : ℕ) (b d : ℝ) :
    Nonempty (Selected per L M k s t b d) := by
  obtain ⟨B,τ,q,h⟩ := prescribe hr hn hs per k b d
  have hf := h.fixed hn
  choose μ hm hp using hf.empirical hL
  exact ⟨⟨B,τ,q,μ,h,hf,hm,hp⟩⟩

variable {L M : ℕ → ℕ} {k s : ℕ} {t : ℝ} {b d : ℕ → ℝ} {per : Bool}

theorem select_paths (hr : ∀ n, Rellich (Sector (L n) (M n))) (hn : sinh (I*t) ≠ 0)
    (hL : ∀ n, 0 < L n) (hs : 0 < s) (per : Bool) (k : ℕ) (b d : ℕ → ℝ) :
    Nonempty (∀ n, Selected per (L n) (M n) k s t (b n) (d n)) :=
  ⟨fun n => Classical.choice (selected (hr n) hn (hL n) hs per k (b n) (d n))⟩

theorem Selected.subsequence (S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n))
    (i : ∀ n, Sector (L n) (M n))
    {c : ℝ} (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c)) :
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere ((S (σ n)).μ (i (σ n)))
        ((S (σ n)).potential (i (σ n))).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c :=
  potential_subsequence (fun n => (S n).potential (i n)) hc

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.empirical
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.selected
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.select_paths
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Selected.subsequence
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end

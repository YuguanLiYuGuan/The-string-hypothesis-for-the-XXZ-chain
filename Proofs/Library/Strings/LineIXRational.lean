import StringsIX.LineIXTail
import StringsIX.AbsIXBezout

/-! Rational angles. The two anchors correspond to π−a and tᵤ−a;
Bezout covers every residue in either orbit. -/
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


open Resonance.Opp.Absolute

theorem two_orbits {p s : ℕ} (hs : 0 < s) (h : p.Coprime s)
    {z : G} (hp : ((2:ℤ)*s) • z = 0)
    {F : G → ℝ} (hD : ∀ j : ℤ, F (a+j • z) =
      F (a+j • z + ((2:ℤ)*p) • z))
    (h₀ : F a = 0)
    (h₁ : F (a+z) = 0) (j : ℤ) :
    F (a+j • z) = 0 := by
  have hstep (b : ℤ) (k : ℕ) : F (a+(b+2*p*k) • z) =
      F (a+b • z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show b+2*(p:ℤ)*↑(k+1:ℕ) = b+2*p*k+2*p by push_cast; ring,add_smul,
          ← add_assoc,← hD,ih]
  obtain ⟨k,_,n,he⟩ := bezout_index hs h (j / 2)
  have h' : a+j • z = a+((j%2)+2*p*k) • z := by
    have hj : j = j%2 + 2*(p:ℤ)*k + n*(2*s) := by
      linear_combination -1 * Int.emod_add_mul_ediv j 2 - 2 * he
    exact (congrArg (fun i : ℤ => a+i • z) hj).trans (by
      simp only [add_smul,mul_smul n,hp,smul_zero,add_zero])
  rw [h',hstep]
  rcases (by omega : j%2=0 ∨ j%2=1) with h|h
  · rw [h,zero_smul,add_zero,h₀]
  · rw [h,one_smul,h₁]

theorem rational {H : Type*} [MeasurableSpace H] {π : X → H} (hc : Chart L π)
    {p s : ℕ} (hs : 0 < s) (h : p.Coprime s)
    {z : G} (hp : ((2:ℤ)*s) • z = 0)
    (hf : ν.restrict (⋃ j : ℤ, L (a+j • z)) = ν) (hm : ν univ = μ univ)
    (h₀ : μ.restrict (L a) = ν.restrict (L a))
    (h₁ : μ.restrict (L (a+z)) = ν.restrict (L (a+z)) ∨
      μ.restrict (L (a-z)) = ν.restrict (L (a-z)))
    (he : ∀ j : ℤ, let u := a + j • z
      ∀ S, MeasurableSet S →
      μ.real ((π ⁻¹' S) ∩ L u) - μ.real ((π ⁻¹' S) ∩ L (u+((2:ℤ)*p) • z)) =
      ν.real ((π ⁻¹' S) ∩ L u) - ν.real ((π ⁻¹' S) ∩ L (u+((2:ℤ)*p) • z))) : μ = ν := by
  suffices hd : μ.restrict (⋃ j : ℤ, L (a+j • z)) = ν.restrict (⋃ j : ℤ, L (a+j • z)) by
    rw [hf] at hd
    exact (Measure.eq_of_le_of_measure_univ_eq (by rw [← hd]; exact Measure.restrict_le_self :
      ν ≤ μ) hm).symm
  apply Measure.restrict_iUnion_congr.mpr
  intro j
  apply hc.restore
  intro S hS
  let F := delta L μ ν (π ⁻¹' S)
  have hf₀ {x : G} (h : μ.restrict (L x) = ν.restrict (L x)) : F x = 0 := by
    have ht := congrArg (fun ρ : Measure X => ρ (π ⁻¹' S)) h
    simp only [Measure.restrict_apply (hc.project hS)] at ht
    simp only [F,delta,measureReal_def,ht,sub_self]
  have hd (i : ℤ) : F (a+i • z) = F (a+i • z + ((2:ℤ)*p) • z) := by
    have h₁ := he i S hS
    unfold F delta
    linarith
  rcases h₁ with h₁|h₁
  · exact two_orbits hs h hp hd (hf₀ h₀) (hf₀ h₁) j
  have hw (i : ℤ) : (a-z)+i • z = a+(i-1) • z := by rw [sub_smul,one_smul]; abel
  rw [show a+j • z = (a-z)+(j+1) • z by rw [hw,add_sub_cancel_right]]
  exact two_orbits hs h hp (F:=F) (a:=a-z) (fun i => by rw [hw]; exact hd _)
    (hf₀ h₁) (by rw [sub_add_cancel]; exact hf₀ h₀) _

#print axioms two_orbits
#print axioms rational
end XXZ.StringsIX.LineMeasures
end

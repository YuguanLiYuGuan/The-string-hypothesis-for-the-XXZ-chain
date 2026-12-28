import StringsIX.RatDifferentThreeTerm
import StringsIX.RatDifferentSeries

/-! Finite columns with n thermal pairs. Only the coefficient of the
product of all the variables in a product is read out. The adjacent
entries need be units only away from their two endpoint factors.
Continuity removes this restriction from the four-index relation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Taylor
variable {W : Q.Weights} {n : ℕ} {i j k l : ℤ}

structure Column (W : Q.Weights) (n : ℕ) where
  R : Type
  [ring : CommRing R]
  read : R →+ Coeff n
  extract : ∀ x y, read (x*y) univ = product (read x) (read y)
  invertible : ∀ x, read x ∅ ≠ 0 → IsUnit x
  F : ℂ → ℤ → ℤ → R
  recursion : ∀ z, ThreeTerm (F z)
  regular : ∀ i j, i ≤ j → ∀ S, Continuous (fun z => read (F z i j) S)
  adjacent : ∀ i z, read (F z i (i+1)) ∅ = pairFactor W i (i+1) z n

namespace Column
attribute [local instance] ring
variable (C : Column W n)

def Q (i j : ℤ) (z : ℂ) := C.read (C.F z i j)

theorem continuous (hij : i ≤ j) (hkl : k ≤ l) :
    Continuous (fun z => product (C.Q i j z) (C.Q k l z)) := by
  unfold product
  exact continuous_finsetSum _ fun _ _ => (C.regular i j hij _).mul (C.regular k l hkl _)

theorem unit (hw : W.s W.η ≠ 0) (p : ℤ) :
    ∀ᶠ z in codiscrete ℂ, IsUnit (C.F z p (p+1)) := by
  have h (i : ℤ) : ∀ᶠ z in codiscrete ℂ, endFactor W i z ≠ 0 :=
    (endpoint_away hw (-(2*i*W.η))).mono fun z hz => by rwa [endFactor,sub_eq_add_neg]
  filter_upwards [h p,h (p+1)] with z hp hq
  apply C.invertible
  rw [C.adjacent]
  exact pow_ne_zero n (mul_ne_zero hp hq)

theorem finite (hw : W.s W.η ≠ 0) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (z : ℂ) :
    product (C.Q i k z) (C.Q j l z) =
      product (C.Q i l z) (C.Q j k z) + product (C.Q k l z) (C.Q i j z) := by
  have h₁ := C.continuous (hij.trans hjk) (hjk.trans hkl)
  have h₂ := (C.continuous ((hij.trans hjk).trans hkl) hjk).add (C.continuous hkl hij)
  have hh : ∀ᶠ w in 𝓝[≠] z, ∀ p ∈ Finset.Ico j l, IsUnit (C.F w p (p+1)) :=
    (eventually_all_finset _).mpr fun p _ =>
      (C.unit hw p).filter_mono (nhdsNE_le_codiscrete z)
  refine tendsto_nhds_unique ((h₁.tendsto z).mono_left nhdsWithin_le_nhds)
    (((h₂.tendsto z).mono_left (nhdsWithin_le_nhds (s:={z}ᶜ))).congr' ?_)
  filter_upwards [hh] with w hu
  change product (C.Q i l w) (C.Q j k w) + product (C.Q k l w) (C.Q i j w) =
    product (C.Q i k w) (C.Q j l w)
  have he := congrArg C.read
    ((C.recursion w).plucker hij hjk hkl (fun p hp hq => hu p (mem_Ico.mpr ⟨hp,hq⟩)))
  rw [map_add] at he
  simpa only [Pi.add_apply,C.extract,Q] using congrFun he.symm univ

end Column

#print axioms XXZ.AnnalsGibbs.Distinct.Column.continuous
#print axioms XXZ.AnnalsGibbs.Distinct.Column.unit
#print axioms XXZ.AnnalsGibbs.Distinct.Column.finite
end XXZ.AnnalsGibbs.Distinct
end

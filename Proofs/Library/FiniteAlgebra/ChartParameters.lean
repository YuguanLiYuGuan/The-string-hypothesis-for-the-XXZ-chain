import XXZ.PhaseThreeChartSecond

/-! The R coordinate and the product parameter space for (14). -/
noncomputable section
open Polynomial Complex Finset Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d n k r p b : ℕ}

def monic (x : Fin p → ℂ) :=
  pack p (fun i => if h : i < p then x ⟨i,h⟩ else if i = p then 1 else 0)

theorem monic_coeff (x : Fin p → ℂ) (i : ℕ) :
    (monic x).coeff i = if h : i < p then x ⟨i,h⟩ else if i=p then 1 else 0 :=
  coeff_pack p _ (fun i h => by simp [not_lt.mpr h.le,h.ne']) _

theorem monic_degree (x : Fin p → ℂ) :
    (monic x).Monic ∧ (monic x).natDegree=p := by
  have h : (monic x).coeff p = 1 := by simp [monic_coeff]
  have he : (monic x).natDegree = p := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (h.trans_ne one_ne_zero)
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
    simp [monic_coeff,hi.ne',not_lt.mpr hi.le]
  exact ⟨by rw [Monic,leadingCoeff,he,h],he⟩

def take (p : ℕ) (R : ℂ[X]) := fun i : Fin p => R.coeff i.val

theorem take_monic (x : Fin p → ℂ) : take p (monic x) = x := by
  funext i
  simp [take,monic_coeff,i.isLt]

theorem monic_take {R : ℂ[X]} (h : R.Monic) (hd : R.natDegree = p) :
    monic (take p R) = R := by
  have hh := h.coeff_natDegree
  rw [hd] at hh
  ext i
  rcases lt_trichotomy i p with hi|hi|hi
  · simp [monic_coeff,hi,take]
  · simp [hi,monic_coeff,hh]
  · simp [monic_coeff,hi.ne',not_lt.mpr hi.le,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

abbrev Param (n m k r : ℕ) := (Fin (n-k*m) → ℂ) × Values k r × Coordinates n m k
abbrev Normal (n m k r : ℕ) := Coordinates n m k →ₗ[ℂ] Input (n-r*m) (n+r*m)

theorem param_dim (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) :
    finrank ℂ (Param n m k r) = 2*n := by
  have := Limit.slots_card hm hk
  simp only [Param,Values,Coordinates,finrank_prod,finrank_pi,Var,Idx,Fintype.card_sum,Fintype.card_fin,
    Index,Fintype.card_coe]
  omega

theorem param_eq (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) :
    finrank ℂ (Param n m k r) = finrank ℂ (Values n (r*m)) := by
  rw [param_dim hm hk hr]
  have : r*m ≤ n := (Nat.mul_le_mul_right _ hr).trans hk
  simp only [Values,Var,Idx,finrank_pi,Fintype.card_sum,Fintype.card_fin]
  omega

namespace Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {x : E → Fin p → ℂ}

theorem monic_at (hx : AnalyticAt ℂ x z) : Family (fun w => monic (x w)) z := by
  refine ⟨⟨p,fun w => (monic_degree (x w)).2.le⟩,fun i => ?_⟩
  by_cases hi : i < p
  · simp only [monic_coeff,hi,↓reduceDIte];exact get hx _
  · simp only [monic_coeff,hi,↓reduceDIte];exact analyticAt_const

theorem linear_poly {I : Type} [Fintype I] {y : E → I → ℂ}
    (hy : AnalyticAt ℂ y z) (l : (I → ℂ) →ₗ[ℂ] ℂ[X]) (h : ∀ x, (l x).degree < p) :
    Family (fun w => l (y w)) z := by
  refine ⟨⟨p,fun w => natDegree_le_of_degree_le (h _).le⟩,?_⟩
  intro i
  let v := ((lcoeff ℂ i).comp l).toContinuousLinearMap
  exact (v.analyticAt _).comp hy

end Family
end XXZ.Step61.Chart


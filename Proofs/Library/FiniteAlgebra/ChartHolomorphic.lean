import XXZ.PhaseThreeChartSecant
import Mathlib.LinearAlgebra.Lagrange

/-! Bounded-degree families are handled coefficientwise, without putting
a topology on the infinite-dimensional polynomial ring. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {P Q : E → ℂ[X]} {a b : E → ℂ}

structure Family (P : E → ℂ[X]) (x : E) : Prop where
  bounded : ∃ N : ℕ, ∀ z, (P z).natDegree ≤ N
  coeff : ∀ i, AnalyticAt ℂ (fun z => (P z).coeff i) x

namespace Family

theorem value (h : Family P x) (ha : AnalyticAt ℂ a x) :
    AnalyticAt ℂ (fun z => (P z).eval (a z)) x := by
  obtain ⟨N,hN⟩ := h.bounded
  simp only [fun z => eval_eq_sum_range' (Nat.lt_succ_of_le (hN z)) (x:=a z)]
  exact (range N.succ).analyticAt_fun_sum fun i _ => (h.coeff i).mul (ha.pow i)

theorem by_eval (hd : ∃ N : ℕ, ∀ z, (P z).natDegree ≤ N)
    (he : ∀ a : ℂ, AnalyticAt ℂ (fun z => (P z).eval a) x) : Family P x := by
  refine ⟨hd,?_⟩
  intro i
  obtain ⟨m,hm⟩ := hd
  let a (j : Fin (m+1)) := (j.val : ℂ)
  have ha : Function.Injective a := fun i j h => Fin.ext (by exact_mod_cast (show (i.val : ℂ) = j.val from h))
  have hp (z : E) : P z = Lagrange.interpolate univ a (fun j => (P z).eval (a j)) := by
    apply Lagrange.eq_interpolate ha.injOn
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (hm z)
  have hs (z) : (P z).coeff i = ∑ j, (P z).eval (a j) *
      (Lagrange.basis univ a j).coeff i := by
    conv_lhs => rw [hp z]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [hs]
  exact univ.analyticAt_fun_sum fun j _ => (he (a j)).mul analyticAt_const

theorem const (p : ℂ[X]) : Family (fun _ : E => p) x :=
  ⟨⟨p.natDegree,fun _ => le_rfl⟩, fun _ => analyticAt_const⟩

theorem constMul (ha : AnalyticAt ℂ a x) (h : Family P x) :
    Family (fun z => C (a z) * P z) x := by
  obtain ⟨N,hN⟩ := h.bounded
  refine ⟨⟨N,fun z => (natDegree_C_mul_le _ _).trans (hN z)⟩,?_⟩
  intro i
  simp only [coeff_C_mul]
  exact ha.mul (h.coeff i)

theorem add (h : Family P x) (g : Family Q x) : Family (fun z => P z + Q z) x := by
  obtain ⟨m,hm⟩ := h.bounded
  obtain ⟨n,hn⟩ := g.bounded
  refine ⟨⟨max m n,fun z => (natDegree_add_le _ _).trans (max_le_max (hm z) (hn z))⟩,?_⟩
  intro i
  simp only [coeff_add]
  exact (h.coeff i).add (g.coeff i)

theorem sub (h : Family P x) (g : Family Q x) : Family (fun z => P z - Q z) x := by
  obtain ⟨m,hm⟩ := h.bounded
  obtain ⟨n,hn⟩ := g.bounded
  refine ⟨⟨max m n,fun z => (natDegree_sub_le _ _).trans (max_le_max (hm z) (hn z))⟩,?_⟩
  intro i
  simp only [coeff_sub]
  exact (h.coeff i).sub (g.coeff i)

theorem mul (h : Family P x) (g : Family Q x) : Family (fun z => P z * Q z) x := by
  obtain ⟨m,hm⟩ := h.bounded
  obtain ⟨n,hn⟩ := g.bounded
  refine by_eval ⟨m+n,fun z => natDegree_mul_le.trans (Nat.add_le_add (hm z) (hn z))⟩ ?_
  intro a
  simp only [eval_mul]
  exact (h.value analyticAt_const).mul (g.value analyticAt_const)

theorem comp (h : Family P x) (g : Family Q x) : Family (fun z => (P z).comp (Q z)) x := by
  obtain ⟨m,hm⟩ := h.bounded
  obtain ⟨n,hn⟩ := g.bounded
  refine by_eval ⟨m*n,fun z => by rw [natDegree_comp];exact Nat.mul_le_mul (hm z) (hn z)⟩ ?_
  intro a
  simp only [eval_comp]
  exact h.value (g.value analyticAt_const)

theorem quotient (h : Family P x) (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (N : ℕ) :
    AnalyticAt ℂ (fun z => dq N (P z) (a z) (b z)) x :=
  (range N).analyticAt_fun_sum fun i _ => (h.coeff i).mul
    ((range i).analyticAt_fun_sum fun j _ => (ha.pow j).mul (hb.pow (i-1-j)))

theorem secant (h : Family P x) (g : Family Q x) (ha : AnalyticAt ℂ a x)
    (hb : AnalyticAt ℂ b x) (N : ℕ) :
    AnalyticAt ℂ (fun z => sec N (P z) (Q z) (a z) (b z)) x :=
  ((g.quotient ha hb N).mul (h.value hb)).sub ((h.quotient ha hb N).mul (g.value hb))

end Family
end XXZ.Step61.Chart


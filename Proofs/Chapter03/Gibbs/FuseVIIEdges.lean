import AnnalsGibbs.FuseVIIScalar
import AnnalsGibbs.OpEqGibbs

/-! The open chain with real end fields and η = i α. All scalar
denominators used for fusion are nonzero off the imaginary axis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Finset Complex Q.Generic.ABA.Open
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

structure Ends where
  α : ℝ
  plus : ℝ
  minus : ℝ

namespace Ends
variable (e : Ends)

def η := I * (e.α : ℂ)
def u (v : ℂ) (j : ℕ) := v + j * e.η
def b (g : ℝ) := Q.boundary sinh cosh e.η g
def B := Q.ends sinh cosh e.η e.plus e.minus
def r (v : ℂ) (j : ℕ) := ∏ k ∈ range j, e.B (e.u v k) / e.B (-e.u v k)
def coeff (v : ℂ) (j : ℕ) := e.r v j * sinh (2*e.u v j) / e.B (-e.u v j)
def edge (L : ℕ) (v : ℂ) (j : ℕ) := e.coeff v j * sinh (e.u v j) ^ (2*L)
def upper (L : ℕ) (v : ℂ) (j : ℕ) :=
  sinh (2*e.u v (j+1)) * e.B (e.u v j) * sinh (e.u v (j+1)) ^ (2*L) /
    sinh (2*e.u v j + e.η)
def lower (L : ℕ) (v : ℂ) (j : ℕ) :=
  sinh (2*e.u v j) * e.B (-e.u v (j+1)) * sinh (e.u v j) ^ (2*L) /
    sinh (2*e.u v j + e.η)
def sample (f : ℂ → ℂ) (v : ℂ) (j : ℕ) := f (2*e.u v j - e.η)

theorem u_zero (v : ℂ) : e.u v 0 = v := by simp [u]
theorem u_succ (v : ℂ) (j : ℕ) : e.u v (j+1) = e.u v j + e.η := by
  simp [u,add_mul,add_assoc]

variable {v : ℂ}

theorem b_ne (g : ℝ) (hv : v.re ≠ 0) : e.b g v ≠ 0 := by
  rw [b,η,← boundary_ratio]
  intro hz
  have hc : cosh v = -(ratio e.α g * sinh v) := eq_neg_of_add_eq_zero_left hz
  have he := congrArg (conj : ℂ → ℂ) hc
  rw [← cosh_conj,map_neg,map_mul,ratio_conj,← sinh_conj] at he
  apply Step61.Site.Fusion.sinh_off (u:=v+conj v) (by simp; exact hv)
  rw [sinh_add,he,hc]
  ring

theorem B_ne (hv : v.re ≠ 0) : e.B v ≠ 0 := mul_ne_zero (e.b_ne _ hv) (e.b_ne _ hv)

theorem u_re (v : ℂ) (j : ℕ) : (e.u v j).re = v.re := by simp [u,η]

theorem c_ne (hv : v.re ≠ 0) (j : ℕ) : sinh (2*e.u v j) ≠ 0 :=
  Step61.Site.Fusion.sinh_off (by simp [e.u_re,hv])

theorem pivot_ne (hv : v.re ≠ 0) (j : ℕ) : sinh (2*e.u v j + e.η) ≠ 0 :=
  Step61.Site.Fusion.sinh_off (by simp [e.u_re,hv,η])

theorem reflected_ne (hv : v.re ≠ 0) (j : ℕ) : e.B (-e.u v j) ≠ 0 :=
  e.B_ne (by simp [e.u_re,hv])

theorem coeff_ne (hv : v.re ≠ 0) (j : ℕ) : e.coeff v j ≠ 0 := by
  apply div_ne_zero _ (e.reflected_ne hv j)
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (e.c_ne hv j)
  exact fun k _ => div_ne_zero (e.B_ne (by rwa [e.u_re])) (e.reflected_ne hv k)

theorem bulk_ne (hv : v.re ≠ 0) (j : ℕ) : sinh (e.u v j) ≠ 0 :=
  Step61.Site.Fusion.sinh_off (by rwa [e.u_re])

theorem edge_ne (hv : v.re ≠ 0) (L j : ℕ) : e.edge L v j ≠ 0 :=
  mul_ne_zero (e.coeff_ne hv j) (pow_ne_zero _ (e.bulk_ne hv j))

theorem lower_ne (hv : v.re ≠ 0) (L j : ℕ) : e.lower L v j ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (e.c_ne hv j) (e.reflected_ne hv (j+1)))
    (pow_ne_zero _ (e.bulk_ne hv j))) (e.pivot_ne hv j)

theorem balance (hv : v.re ≠ 0) (L j : ℕ) :
    e.lower L v j * e.edge L v (j+1) = e.upper L v j * e.edge L v j := by
  have hn := e.reflected_ne hv (j+1)
  have hr : e.r v (j+1) = e.r v j * (e.B (e.u v j) / e.B (-e.u v j)) :=
    prod_range_succ _ _
  rw [lower,upper,edge,edge,coeff,coeff,hr]
  field_simp

variable {L N K : ℕ} {τ f : ℂ → ℂ}

theorem tq_at (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f) (j : ℕ) :
    τ (e.u v j) * e.sample f v (j+1) =
      e.upper L v j * e.sample f v j + e.lower L v j * e.sample f v (j+2) := by
  have ht := hf (e.u v j)
  simp only [Q.openEnds] at ht
  rw [upper,lower,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    eq_div_iff (e.pivot_ne hv j),mul_comm _ (sinh _),← mul_assoc]
  simp only [sample,e.u_succ,B,show ∀ z : ℂ, 2*z+2*e.η + -e.η = 2*z+e.η by intros; ring,
    show ∀ z : ℂ, 2*z+2*e.η+2*e.η + -e.η = 2*z+3*e.η by intros; ring,
    show ∀ z : ℂ, 2*(z+e.η) = 2*z+2*e.η by intros; ring, neg_add,sub_eq_add_neg] at ht ⊢
  exact ht

theorem recurrence (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ K+1, e.sample f v j ≠ 0) :
    Recurrence (e.sample f v) (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v) K :=
  ⟨hq,fun j _ => e.lower_ne hv L j,fun j _ => e.tq_at hv hf j,fun j _ => e.balance hv L j⟩

#print axioms b_ne
#print axioms coeff_ne
#print axioms edge_ne
#print axioms lower_ne
#print axioms balance
#print axioms tq_at
#print axioms recurrence
end Ends
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end

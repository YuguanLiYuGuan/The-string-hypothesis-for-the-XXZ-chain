import AnnalsGibbs.LimitVIISpin
import StringsIX.FlipIXTwist

/-! Negative anisotropy, §2. Both non-rational weights have the same sign
relations under reflection in Ω/2. Here z denotes the scale of the local
weights used in LimitVIIWeights, unrelated to the real Gibbs field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

structure Period (z Ω : ℂ) : Prop where
  ne : z ≠ 0
  eq : z*Ω = Real.pi * I

theorem hyperbolic : Period 1 (Real.pi*I) := ⟨one_ne_zero,one_mul _⟩

theorem trigonometric : Period I Real.pi := ⟨I_ne_zero,mul_comm _ _⟩

theorem Period.reflect_s (h : Period z Ω) (u : ℂ) :
    s z (Ω-u) = s z u := by
  rw [s_ne h.ne,s_ne h.ne,mul_sub,h.eq,←neg_sub,sinh_neg,sinh_sub_pi_mul_I,neg_neg]

theorem Period.reflect_c (h : Period z Ω) (u : ℂ) :
    c z (Ω-u) = -c z u := by
  rw [c,c,mul_sub,h.eq,←neg_sub,cosh_neg,cosh_sub_pi_mul_I]

theorem Period.odd_s (h : Period z Ω) (u : ℂ) :
    s z (-u) = -s z u := by
  simp [s_ne h.ne]

theorem even_c (z u : ℂ) : c z (-u) = c z u := by simp [c]

theorem Period.shift_s (h : Period z Ω) (u : ℂ) :
    s z (u+Ω) = -s z u := by
  rw [add_comm,←sub_neg_eq_add,h.reflect_s,h.odd_s]

theorem Period.crossing (h : Period z Ω) (u η : ℂ) :
    s z (-u+(Ω-η)) = s z (u+η) := by
  rw [show -u+(Ω-η) = Ω-(u+η) by ring,h.reflect_s]

theorem Period.inner (h : Period z Ω) (p u : ℂ) :
    b z (-p) (-u) = b z p u := by
  rw [b,b,h.odd_s,even_c,neg_mul_neg]

theorem Period.outer (h : Period z Ω) (p u : ℂ) :
    b z (-p) (Ω-u) = -b z p u := by
  rw [b,b,h.reflect_c,h.reflect_s]
  ring

theorem Period.outer_pair (h : Period z Ω) (p u η : ℂ) :
    b z (-p) (-u+(Ω-η)) = -b z p (u+η) ∧
    b z (-p) (- -u-(Ω-η)) = -b z p (-u-η) := by
  constructor
  · rw [show -u+(Ω-η) = Ω-(u+η) by ring,h.outer]
  rw [show - -u-(Ω-η) = -(Ω-(u+η)) by ring,h.inner,b,b,
    h.reflect_c,h.reflect_s,show -u-η = -(u+η) by ring,h.odd_s,even_c]
  ring

def coefficient (z η : ℂ) (g : ℝ) := -(2*(g:ℂ)) / s z η

theorem Period.coefficient (h : Period z Ω) (η : ℂ) (g : ℝ) :
    coefficient z (Ω-η) (-g) = -coefficient z η g := by
  simp [Negative.coefficient,h.reflect_s,neg_div]

theorem twist_phase (φ : ℝ) : Q.twist φ = star (Gibbs.Bond.phase φ) := by
  rw [← phase_neg]
  simp only [Q.twist,Gibbs.Bond.phase,Complex.ofReal_neg,mul_neg,mul_comm]

theorem twist_length (φ : ℝ) (L : ℕ) :
    Q.twist (φ+Real.pi*L) = Q.twist φ * (-1:ℂ)^L := by
  simp [twist_phase,phase_length]

def cut (j : ℕ) (r : Finset (Fin L)) : ℂ :=
  ∏ i ∈ r, if i.val < j then colour i.val true else colour (i.val+1) true

theorem cut_sq (j : ℕ) (r : Finset (Fin L)) : cut j r * cut j r = 1 := by
  unfold cut
  rw [←prod_mul_distrib]
  exact prod_eq_one fun i _ => by split <;> exact colour_sq _ _

theorem cut_last (r : Finset (Fin L)) :
    cut L r = Gibbs.Bond.FlipIX.sign (bits L r) := by
  have he : Gibbs.Bond.FlipIX.sign (bits L r) = ∏ i ∈ r, colour i.val true := by
    simp only [Gibbs.Bond.FlipIX.sign,bits,Equiv.coe_fn_mk,colour,decide_eq_true_eq,ite_true]
    exact Finset.prod_ite_mem_eq r (fun i => (-1:ℂ)^i.val)
  rw [he,cut]
  refine prod_congr rfl fun i _ => ?_
  rw [ite_eq_left i.isLt]

theorem cut_first (r : Finset (Fin L)) :
    cut 0 r = (-1:ℂ)^r.card * Gibbs.Bond.FlipIX.sign (bits L r) := by
  rw [←cut_last,←prod_const,cut,cut,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [ite_eq_right (Nat.not_lt_zero _),ite_eq_left i.isLt]
  simp [colour,pow_succ,mul_comm]

theorem cut_skip {i : Fin L} {r : Finset (Fin L)} (h : i ∉ r) :
    cut (i.val+1) r = cut i.val r := by
  refine prod_congr rfl fun j hj => ?_
  have he : j.val ≠ i.val := fun he => h (Fin.ext he ▸ hj)
  have e : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp only [e]

theorem cut_add {i : Fin L} {r : Finset (Fin L)} (h : i ∉ r) :
    cut (i.val+1) (insert i r) = colour i.val true * cut i.val r ∧
    cut i.val (insert i r) = colour (i.val+1) true * cut i.val r := by
  constructor
  · simp only [cut,prod_insert h,ite_eq_left (Nat.lt_succ_self _)]
    exact congrArg (colour i.val true * ·) (cut_skip h)
  simp only [cut,prod_insert h,ite_eq_right (lt_irrefl _)]

theorem colour_step (i : ℕ) :
    colour (i+1) true * colour i true = -1 := by
  have e := colour_sq i true
  simp only [colour,ite_true,pow_succ] at *
  rw [mul_right_comm,e,one_mul]

theorem cut_step (i : Fin L) (r : Finset (Fin L)) :
    cut (i.val+1) r * cut i.val r = if i ∈ r then -1 else 1 := by
  by_cases h : i ∈ r
  · let r' := r.erase i
    have he : i ∉ r' := notMem_erase _ _
    have hr : insert i r' = r := insert_erase h
    rw [ite_eq_left h,←hr,(cut_add he).1,(cut_add he).2,mul_mul_mul_comm,
      cut_sq,mul_one,mul_comm,colour_step]
  rw [ite_eq_right h,cut_skip h,cut_sq]

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.hyperbolic
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.trigonometric
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.reflect_s
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.reflect_c
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.odd_s
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.even_c
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.shift_s
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.crossing
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.inner
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.outer
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.outer_pair
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.coefficient
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.twist_phase
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.twist_length
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_sq
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_last
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_first
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_skip
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_add
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.colour_step
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cut_step
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end

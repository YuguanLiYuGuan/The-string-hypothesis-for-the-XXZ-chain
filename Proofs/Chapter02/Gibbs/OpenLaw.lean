import AnnalsGibbs.OpenScalar

/-! The two exchange laws in a common normalization. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

def M (η u : ℂ) (P : Row L) (i : Bool) :=
  if i then (-(r η u)⁻¹) • E η u P else A P

structure Regular (η u v : ℂ) : Prop where
  x : X u v ≠ 0
  y : Y η u v ≠ 0
  sum : sinh (u+v) ≠ 0
  plus : sinh (u-v+η) ≠ 0
  tv : t η v ≠ 0
  ru : r η u ≠ 0
  rv : r η v ≠ 0

variable {η u v : ℂ} {P Q : Row L}

theorem regroup (p q : ℂ) :
    q • (B P * M η v Q true) + p • (B P * M η v Q false) =
      (p + q * (r η v)⁻¹ * sinh η) • (B P * A Q) -
      (q * (r η v)⁻¹ * t η v) • (B P * D Q) := by
  simp only [M,E,ite_true,Bool.false_eq_true,ite_false,mul_smul_comm,mul_sub]
  module

set_option maxHeartbeats 1200000 in
theorem law (h : RE η u v P Q) (k : RE η v u Q P) (hv : Regular η u v) (i : Bool) :
    M η u P i * B Q =
      f η (z η u i) v • (B Q * M η u P i) +
      ∑ j, g η (z η u i) (z η v j) • (B P * M η v Q j) := by
  obtain ⟨hx,hy,hs,_,ht,hu,hr⟩ := hv
  rw [Fintype.sum_bool,regroup]
  apply smul_right_injective _ (mul_ne_zero hx hy)
  dsimp only
  rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul]
  have H1 : sinh (v+v) * Y η u v + sinh η * X u v = sinh (u+v) * t η v := by
    have a := det (v+v) (u+v) η
    rw [show u+v-(v+v) = u-v by ring] at a
    unfold X Y t
    linear_combination -a
  have H2 : sinh (v+v) * X u v + sinh η * Y η u v = sinh (u-v+η) * t η v := by
    have a := plus (u-v) (v+v) η
    rw [show u-v+(v+v)+η = u+v+η by ring] at a
    unfold X Y t
    linear_combination -a
  cases i
  · have e1 : X u v * Y η u v * f η u v = sinh (u-v-η) * sinh (u+v) := by
      simp only [f,F,add_sub_cancel_right]
      change X u v * Y η u v * (sinh (u-v-η) / X u v * (sinh (u+v) / Y η u v)) = _
      field_simp
    have e2 : X u v * Y η u v * (g η u v + g η u (-v-η) * (r η v)⁻¹ * sinh η) =
        sinh η * sinh (u+v) := by
      rw [g,g,flip_w,w,show u-(-v-η) = u+v+η by ring]
      change X u v * Y η u v * (sinh η * _ / X u v + sinh η * _ / Y η u v * _ * _) = _
      field_simp
      rw [show v*(1+1) = v+v by ring]
      linear_combination sinh η * H1
    have e3 : X u v * Y η u v * (g η u (-v-η) * (r η v)⁻¹ * t η v) =
        sinh η * X u v := by
      rw [g,flip_w,show u-(-v-η) = u+v+η by ring]
      change X u v * Y η u v * (sinh η * _ / Y η u v * _ * _) = _
      field_simp
    simp only [z,ite_true,Bool.false_eq_true,ite_false,e1,e2,e3]
    rw [← add_sub_assoc]
    exact raw_AB k
  · have e1 : X u v * Y η u v * f η (-u-η) v = sinh (u-v+η) * sinh (u+v+η+η) := by
      simp only [f,F,show -u-η-v = -(u+v+η) by ring,show -u-η+v+η = -(u-v) by ring,
        show -(u+v+η)-η = -(u+v+η+η) by ring,show -(u-v)-η = -(u-v+η) by ring,sinh_neg]
      change X u v * Y η u v * (-sinh (u+v+η+η) / -Y η u v *
        (-sinh (u-v+η) / -X u v)) = _
      field_simp
    have e2 : X u v * Y η u v * (g η (-u-η) v + g η (-u-η) (-v-η) * (r η v)⁻¹ * sinh η) =
        -(sinh η * sinh (u-v+η)) := by
      rw [g,g,flip_w,w,show -u-η-v = -(u+v+η) by ring,
        show -u-η-(-v-η) = -(u-v) by ring,sinh_neg,sinh_neg]
      change X u v * Y η u v * (sinh η * _ / -Y η u v + sinh η * _ / -X u v * _ * _) = _
      field_simp
      rw [show v*(1+1) = v+v by ring]
      linear_combination -sinh η * H2
    have e3 : X u v * Y η u v * (g η (-u-η) (-v-η) * (r η v)⁻¹ * t η v) =
        -(sinh η * Y η u v) := by
      rw [g,flip_w,show -u-η-(-v-η) = -(u-v) by ring,sinh_neg]
      change X u v * Y η u v * (sinh η * _ / -X u v * _ * _) = _
      field_simp
    simp only [z,M,ite_true,Bool.false_eq_true,ite_false,e1,e2,e3,smul_mul_assoc,mul_smul_comm]
    apply smul_right_injective _ hu
    dsimp only
    simp only [smul_comm (r η u) (X u v * Y η u v),
      smul_comm (r η u) (sinh (u-v+η) * sinh (u+v+η+η)),smul_add,smul_sub,
      neg_smul,smul_neg,smul_inv_smul₀ hu]
    linear_combination (norm := module) -(raw_EB h k hx hs)

#print axioms law

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open

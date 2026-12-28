import AnnalsGibbs.OpenProduct

/-! The coefficients from the two diagonal entries combine into the
same product of the two boundary weights at a reflected pair. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

variable {η u v : ℂ}

theorem boundary_add (η p u v : ℂ) :
    b p u * Y η u v + b p (-u-η) * X u v = t η u * b p v := by
  unfold b X Y t
  rw [show -u-η = -(u+η) by ring,show u+v+η = (u+η)+v by ring,
    show u+u+η = u+(u+η) by ring,cosh_neg,sinh_neg,sinh_add (u+η) v,
    sinh_add u (u+η),sinh_sub u v]
  ring

theorem weighted (p : ℂ) (hx : X u v ≠ 0) (hy : Y η u v ≠ 0) :
    b p u * g η u v - b p (-u-η) * g η (-u-η) v =
      (sinh η * t η u / (X u v * Y η u v)) * b p v * w η v := by
  rw [g,g,show -u-η-v = -(u+v+η) by ring,sinh_neg]
  change b p u * (sinh η * _ / X u v) - b p (-u-η) * (sinh η * _ / -Y η u v) = _
  field_simp
  linear_combination sinh η * w η v * boundary_add η p u v

theorem weighted_pair (p : ℂ) (h : Regular η u v) (k : Bool) :
    b p u * g η u (z η v k) - b p (-u-η) * g η (-u-η) (z η v k) =
      (sinh η * t η u / (X u v * Y η u v)) * b p (z η v k) * w η (z η v k) := by
  cases k
  · exact weighted p h.x h.y
  · have hx : X u (-v-η) = Y η u v := by unfold X Y; congr 1; ring
    have hy : Y η u (-v-η) = X u v := by unfold X Y; congr 1; ring
    simpa only [hx,hy,mul_comm (Y η u v)] using!
      weighted p (show X u (-v-η) ≠ 0 from hx.symm ▸ h.y)
        (show Y η u (-v-η) ≠ 0 from hy.symm ▸ h.x)

variable {I : Type} [DecidableEq I] (v : I → ℂ)

def poly (η : ℂ) (v : I → ℂ) (s : Finset I) (u : ℂ) :=
  ∏ j ∈ s, (sinh (u-v j) * sinh (u+v j+η))

theorem coeff_eq (η u : ℂ) (s : Finset I) :
    coeff η v s u = poly η v s (u-η) / poly η v s u := by
  simp only [coeff,f,F,poly,div_mul_div_comm,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show u-v i-η = u-η-v i by ring,show u-η+v i+η = u+v i+η-η by ring]

theorem coeff_ref (η u : ℂ) (s : Finset I) :
    coeff η v s (-u-η) = poly η v s (u+η) / poly η v s u := by
  unfold coeff poly
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [f,F,show -u-η-v i = -(u+v i+η) by ring,show -u-η+v i+η = -(u-v i) by ring,
    show -(u+v i+η)-η = -(u+η+v i+η) by ring,show -(u-v i)-η = -(u+η-v i) by ring,
    sinh_neg,neg_div_neg_eq,div_mul_div_comm,mul_comm]

theorem pair_eq (η u : ℂ) (s : Finset I) :
    poly η v s u = ∏ j ∈ s, (sinh (u+η/2)^2 - sinh (v j+η/2)^2) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Chain.pair,show u+η/2-(v i+η/2) = u-v i by ring,
    show u+η/2+(v i+η/2) = u+v i+η by ring]

def ends (p q u : ℂ) := b p u * b q u

def value (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) (k : Bool) :=
  if k then -(r η u)⁻¹ * (sinh (u+u) * b q (-u-η) * bulk θ u)
  else b q u * bulk θ (u+η)

theorem on_vac {l : List (Fin L)} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) (k : Bool) :
    M η u (monodromy l η θ q u) k *ᵥ vac L = value η θ q u k • vac L := by
  cases k
  · exact (vacuum hl hall η θ q u).1
  · simp only [M,E,D,A,ite_true,smul_mulVec,(vacuum hl hall η θ q u).2,value,smul_smul]

set_option maxHeartbeats 800000 in
theorem cancel (θ : Fin L → ℂ) (p q : ℂ) (s : Finset I) (x : ℂ) (hr : r η x ≠ 0)
    (hb : ends p q x * bulk θ (x+η) * poly η v s (x-η) =
      ends p q (-x-η) * bulk θ x * poly η v s (x+η)) :
    ∑ k, b p (z η x k) * w η (z η x k) * coeff η v s (z η x k) *
        value η θ q x k = 0 := by
  simp only [Fintype.sum_bool,z,ite_true,Bool.false_eq_true,ite_false,flip_w,
    coeff_ref,value]
  rw [coeff_eq,w]
  unfold ends at hb
  simp only [div_eq_mul_inv]
  have h0 := mul_inv_cancel₀ hr
  linear_combination sinh (x+x) * (t η x)⁻¹ * (poly η v s x)⁻¹ * hb -
    b p (-x-η) * b q (-x-η) * bulk θ x * poly η v s (x+η) *
      sinh (x+x) * (t η x)⁻¹ * (poly η v s x)⁻¹ * h0

#print axioms weighted_pair
#print axioms pair_eq
#print axioms cancel

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open

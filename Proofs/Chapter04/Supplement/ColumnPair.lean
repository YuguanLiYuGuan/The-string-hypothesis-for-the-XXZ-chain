import AFWField
import Bridge.Uncond

/-! Annals 2ceadfc, 08_easyplane.tex 504–508. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {J j : ℕ}

/-- The explicit field derivative in the last row includes the factor s/2.
Its product with the total density is integrable. -/
theorem terminal_field_integral (h : Complete α J) (b z : ℝ) :
    Integrable (fun x => (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z) ∧
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (∫ x, (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z) z := by
  let a : ℝ := ((row α J).u + (row α J).v : ℕ) / (2:ℝ)
  have e (x : ℝ) : (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z =
      a * ((tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) := by
    rw [(hasDerivAt_hP_z h.d_last z _).deriv]
    unfold a
    ring
  refine ⟨((WE_int h.isLen b z).const_mul (-a)).congr (Eventually.of_forall fun x => ?_), ?_⟩
  · dsimp only
    rw [e, WE_eq]
    ring
  · simp_rw [e]
    rw [integral_const_mul]
    unfold a
    rw [Nat.cast_add]
    exact (prop_4_6_P h b z).2.congr_of_eventuallyEq
      (Eventually.of_forall (Bridge.pressure_easyPlane h.pos h.le_half b))

/-- Each ordinary row cancels separately. For the last row only the derivative
with l fixed remains. Both individual terms in the pairing are integrable. -/
theorem row_field_pairing (h : Complete α J) (b z : ℝ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    Integrable (fun x => (tot α b z j).fn x * deriv (fun y => hE α b y j x) z) ∧
    Integrable (fun x => (hole α b z j).fn x * deriv (fun y => lE α b y j x) z) ∧
    (∫ x, (tot α b z j).fn x * deriv (fun y => hE α b y j x) z) -
      (∫ x, (hole α b z j).fn x * deriv (fun y => lE α b y j x) z) =
      if j = J then ∫ x, (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z
      else 0 := by
  obtain ⟨D, hD⟩ := finite_l_field h b z hj hj'
  have intD := mul_bdd_int (hole α b z j).integrable ((half_sP h.pos).bm D)
  have hp := planeSol h.pos h.le_half b z
  rw [← h.isLen.eq_len] at hp
  have e (x : ℝ) :
      (tot α b z j).fn x * deriv (fun y => hE α b y j x) z =
      (hole α b z j).fn x * D x +
      (tot α b z j).fn x * deriv (fun y => hP α y j (lE α b z j x)) z := by
    have he : (fun y => hE α b y j x) = fun y => hP α y j (lE α b y j x) :=
      funext fun y => hE_apply α b y hj x
    have hq : (hole α b z j).fn x =
        qP α z j (lE α b z j x) * (tot α b z j).fn x :=
      hp.hole j hj (by exact_mod_cast hj') x
    rw [he, (hP_field_chain α z hj (hD x)).deriv, hq]
    ring
  simp_rw [e, fun x => (hD x).deriv]
  rcases hj'.eq_or_lt with rfl | hlt
  · have hz := (terminal_field_integral h b z).1
    refine ⟨intD.add hz, intD, ?_⟩
    rw [integral_add intD hz, ite_eq_left rfl, add_sub_cancel_left]
  · have hz (x : ℝ) : deriv (fun y => hP α y j (lE α b z j x)) z = 0 := by
      simp only [hP, ite_eq_right (h.d_pos j hj hlt).ne']
      exact (hasDerivAt_const z _).deriv
    simp only [hz, mul_zero, add_zero, sub_self, ite_eq_right hlt.ne]
    exact ⟨intD, intD, trivial⟩

/-- Both equalities in the pressure pairing, for every real b and z. -/
theorem finite_pressure_field_pairing (h : Complete α J) (b z : ℝ) :
    let P := (∑ i ∈ Finset.range J, ∫ x, (tot α b z (i+1)).fn x *
        deriv (fun y => hE α b y (i+1) x) z) -
      ∑ i ∈ Finset.range J, ∫ x, (hole α b z (i+1)).fn x *
        deriv (fun y => lE α b y (i+1) x) z
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y) P z ∧
    P = ∫ x, (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z := by
  intro P
  have he : P = ∫ x, (tot α b z J).fn x * deriv (fun y => hP α y J (lE α b z J x)) z := by
    unfold P
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem (J-1)
      (Finset.mem_range.mpr (by have := h.one_le; omega))]
    · rw [Nat.sub_add_cancel h.one_le, (row_field_pairing h b z h.one_le le_rfl).2.2,
        ite_eq_left rfl]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      rw [(row_field_pairing h b z (j := i+1) (by omega) (by omega)).2.2,
        ite_eq_right (show i+1 ≠ J by omega)]
  exact ⟨he.symm ▸ (terminal_field_integral h b z).2, he⟩

#print axioms terminal_field_integral
#print axioms row_field_pairing
#print axioms finite_pressure_field_pairing
end XXZ.AnnalsGibbs.TBA.Plane


import XXZ.PhaseThreeChartDegree

/-! Recover the polynomial data on the unscaled side. A zero in the
omitted slot is indispensable when r is positive. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r p b : ℕ} {η : ℂ} {R Q T V : ℂ[X]} {a c : ℂ}

theorem coord_injective (hp : p ≤ b)
    (hR : R.Monic) (hQ : Q.Monic) (hR' : R.natDegree=p) (hQ' : Q.natDegree=p)
    (hT : T.natDegree ≤ b) (hV : V.natDegree ≤ b) (ht : T.coeff p = 0)
    (hv : V.coeff p = 0) (hb : T.coeff b = V.coeff b)
    (ha : p=b → a=1) (hc : p=b → c=1)
    (h : coord p b a R T = coord p b c Q V) : a=c ∧ R=Q ∧ T=V := by
  have he := congrArg Auxiliary.scalar h
  rw [coord_scalar hp _ _ ha,coord_scalar hp _ _ hc] at he
  have hf := congrArg first h
  rw [coord_first hR hR',coord_first hQ hQ'] at hf
  refine ⟨he,hf,?_⟩
  ext i
  by_cases hi : i=p
  · rw [hi,ht,hv]
  rcases lt_trichotomy i b with hl|hl|hl
  · simpa [coord,hi] using congrFun h (Sum.inr ⟨i,hl⟩)
  · exact hl.symm ▸ hb
  · rw [coeff_eq_zero_of_natDegree_lt (hT.trans_lt hl),coeff_eq_zero_of_natDegree_lt (hV.trans_lt hl)]

theorem scalar_one (x : Values k r) (hr : r = 0) : Auxiliary.scalar x = 1 := by
  subst r
  simp [Auxiliary.scalar,A]

theorem raw_eq (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (hη : 0 < η.re)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r)
    (y : Limit.Point n) (z : Nearby.At m r y η)
    (h : raw w d (η,x) = coord (n-r*m) (n+r*m) (Auxiliary.scalar z.val) (first z.val)
      (C (δ m η)*Nearby.secondAt η z.val)) :
    Auxiliary.scalar x.2.1 = Auxiliary.scalar z.val ∧
    qMove w d 1 x = first z.val ∧
    tMove w d η 1 x = C (δ m η)*Nearby.secondAt η z.val := by
  have hrn := (Nat.mul_le_mul_right m hr).trans hk
  have h₀ : n-r*m+2*r*m=n+r*m := by rw [Nat.mul_assoc];omega
  have h₁ := Nearby.equation hη hm hrn y z
  obtain ⟨hq,hq'⟩ := qdata_move hm hk hr x w d 1
  obtain ⟨ht,ht',ht''⟩ := tdata_move hm hk hr w d η 1 x
  refine coord_injective (by omega) hq h₁.monic hq' h₁.degree ht
    ((natDegree_C_mul_le _ _).trans (h₁.upper.trans_eq h₀)) ht'
    (by rw [coeff_C_mul,h₁.repr,mul_zero]) ?_ (fun he => scalar_one _ ?_) (fun he => h₁.scalar ?_) h
  · by_cases hp : 0 < r
    · have he := h₁.normalized_lead hp d
      rw [h₀] at he
      have hn := left_ne_zero_of_mul (he.trans_ne (pow_ne_zero d (by norm_num)))
      rw [ht'' hp,←div_eq_mul_inv,div_eq_iff hn,mul_comm,he]
    · have hr' : r=0 := by omega
      have he : n+r*m=n-r*m := by simp [hr']
      exact (congrArg (fun j => (tMove w d η 1 x).coeff j) he).trans (ht'.trans
        ((congrArg (fun j => (C (δ m η)*Nearby.secondAt η z.val).coeff j) he).trans
          (by rw [coeff_C_mul,h₁.repr,mul_zero])).symm)
  · exact (Nat.mul_eq_zero.mp (show r*m=0 by omega)).resolve_right hm.ne'
  · exact (Nat.mul_eq_zero.mp (show r*m=0 by omega)).resolve_right hm.ne'

end XXZ.Step61.Chart


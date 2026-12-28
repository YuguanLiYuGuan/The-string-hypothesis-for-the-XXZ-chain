import XXZ.PhaseThreeChartRank

/-! Step 61 (12). A direct right inverse modulo the gauge.
Here P and S have already been composed with the orbit polynomial.
The gauge correction subtracts a multiple of Q=RP and does not
change the image under the bracket. -/
noncomputable section
open Polynomial Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d a b c e p : ℕ} {R P S Q H V W : ℂ[X]}

theorem small_mul (hp : P.natDegree ≤ p) (hq : Q.degree < a) :
    (P*Q).degree < ↑(p+a) := by
  by_cases h : P*Q = 0
  · rw [h,degree_zero]; exact WithBot.bot_lt_coe _
  rw [←natDegree_lt_iff_degree_lt h,natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact Nat.add_lt_add_of_le_of_lt hp
    ((natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h)).mpr hq)

theorem lift (hp : P.Monic) (hc : IsCoprime P S)
    (hs : S.natDegree + P.natDegree ≤ P.natDegree+b)
    (hh : H.degree < ↑(P.natDegree+e)) (he : P.natDegree + b ≤ P.natDegree + e) :
    ∃ V W : ℂ[X], V.degree < P.degree ∧ W.degree < e ∧ P*W-S*V = H := by
  obtain ⟨V,W,hv,hw⟩ := affine_solution hp hc H
  refine ⟨V,W,hv,?_,hw⟩
  rw [degree_eq_natDegree hp.ne_zero] at hv
  have hu : (P*W).degree < ↑(P.natDegree+e) := by
    rw [sub_eq_iff_eq_add.mp hw]
    refine (degree_add_le _ _).trans_lt (max_lt hh ?_)
    rw [Nat.add_comm]
    exact small_mul (by omega) hv
  by_cases h : W = 0
  · rw [h,degree_zero];exact WithBot.bot_lt_coe _
  rw [←natDegree_lt_iff_degree_lt (mul_ne_zero hp.ne_zero h),natDegree_mul hp.ne_zero h] at hu
  exact (natDegree_lt_iff_degree_lt h).mp (Nat.lt_of_add_lt_add_left hu)

def scalar (d : ℕ) (R P W : ℂ[X]) := C (W.coeff d) * (R*P)

theorem normalize (hr : R.Monic) (hp : P.Monic)
    (ha : (R*P).natDegree = a) (hae : a < e) (hw : W.degree < e) :
    (W-scalar a R P W).degree < e ∧ (W-scalar a R P W).coeff a = 0 := by
  refine ⟨(degree_sub_le _ _).trans_lt (max_lt hw ?_),?_⟩
  · exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr
      ((natDegree_C_mul_le _ _).trans_lt (ha.trans_lt hae)))
  · rw [coeff_sub,scalar,coeff_C_mul,←ha,(hr.mul hp).coeff_natDegree,mul_one,sub_self]

def right (a e : ℕ) : Submodule ℂ (Space e) where
  carrier := {W | a < e → W.val.coeff a = 0}
  zero_mem' _ := coeff_zero a
  add_mem' := by
    intro w u hw hu h
    change (w.val+u.val).coeff _ = _
    rw [coeff_add,hw h,hu h,add_zero]
  smul_mem' := by
    intro c w hw h
    change (c • w.val).coeff _ = _
    rw [smul_eq_C_mul,coeff_C_mul,hw h,mul_zero]

abbrev Input (a e : ℕ) := Space a × ↥(right a e)

def diff (P S : ℂ[X]) (a e : ℕ) : Input a e →ₗ[ℂ] ℂ[X] where
  toFun y := P*y.2.val.val-S*y.1.val
  map_add' := by
    intro v w
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add]
    ring
  map_smul' := by
    intro c w
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,RingHom.id_apply,
      smul_eq_C_mul]
    ring

structure Size (R P S : ℂ[X]) (a e b : ℕ) : Prop where
  rmonic : R.Monic
  pmonic : P.Monic
  d : R.natDegree+P.natDegree = a
  sum : P.natDegree+e = b
  tail : S.natDegree+a ≤ b
  le : a ≤ e

theorem Size.bound (h : Size R P S a e b) (y : Input a e) :
    (diff P S a e y).degree < b := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt
  · rw [←h.sum]
    exact small_mul le_rfl (mem_degreeLT.mp y.2.val.property)
  · exact (small_mul le_rfl (mem_degreeLT.mp y.1.property)).trans_le
      (WithBot.coe_le_coe.mpr h.tail)

def differential (h : Size R P S a e b) : Input a e →ₗ[ℂ] Space b :=
  (diff P S a e).codRestrict _ (fun y => mem_degreeLT.mpr (h.bound y))

theorem Size.lift (h : Size R P S a e b) (hc : IsCoprime P S) (H : Space b) :
    ∃ x : Input a e, ∃ z : ℂ, (differential h x).val = H.val - C z * (R*P^2) := by
  have hlt : H.val.degree < ↑(P.natDegree+e) := by rw [h.sum];exact mem_degreeLT.mp H.property
  have ha : (R*P).natDegree = a := by rw [natDegree_mul h.rmonic.ne_zero h.pmonic.ne_zero,h.d]
  have hl : S.natDegree ≤ e := by
    have := h.d; have := h.sum; have := h.tail; omega
  obtain ⟨V,W,hv,hw,he⟩ := Chart.lift h.pmonic hc (b:=e) (by omega) hlt le_rfl
  have hv' : V.degree < a := by
    rw [degree_eq_natDegree h.pmonic.ne_zero] at hv
    exact hv.trans_le (WithBot.coe_le_coe.mpr (show P.natDegree ≤ a from (Nat.le_add_left _ _).trans_eq h.d))
  by_cases h1 : a < e
  · obtain ⟨ht,hc⟩ := normalize h.rmonic h.pmonic ha h1 hw
    refine ⟨(⟨V,mem_degreeLT.mpr hv'⟩,⟨⟨_,mem_degreeLT.mpr ht⟩,fun _ => hc⟩),W.coeff a,?_⟩
    change P*(W-scalar a R P W)-S*V = _
    rw [←he,scalar]
    ring
  · refine ⟨(⟨V,mem_degreeLT.mpr hv'⟩,⟨⟨W,mem_degreeLT.mpr hw⟩,fun h => (h1 h).elim⟩),0,?_⟩
    change P*W-S*V = _
    simp [he]

end XXZ.Step61.Chart


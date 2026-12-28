import XXZ.PhaseThreeRadiusGlobal
import XXZ.PhaseThreeRadiusOpen
import XXZ.PhaseThreePrimitiveSimple
import XXZ.PhaseThreeAnchorActual

/-! StepElevenSegment and StepElevenFinal, retaining a prescribed real
anchor on the complex segment. The finite basis argument is the one in
Frame.baxter_injective, used in the reverse direction here. -/
noncomputable section
open Matrix Polynomial Complex
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison Step61.Fixed.Anchor
variable {n : ℕ} {b : ℂ}

theorem segment_size {β : ℝ} (bp : 0 < β) {x y : ℂ} (a : ‖exp (-x)‖ ≤ β)
    (b : ‖exp (-y)‖ ≤ β) : ∀ z ∈ segment ℝ x y, ‖exp (-z)‖ ≤ β := by
  have eq (z : ℂ) : ‖exp (-z)‖ ≤ β ↔ -z.re ≤ Real.log β := by
    rw [norm_exp,neg_re]
    conv_rhs => rw [←Real.exp_le_exp,Real.exp_log bp]
  rintro _ ⟨s,t,sp,tp,sum,rfl⟩
  rw [eq,add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left ((eq x).mp a) sp,
    mul_le_mul_of_nonneg_left ((eq y).mp b) tp,congrArg (fun u => u * Real.log β) sum]

def Joined (b : ℂ) (p t : Line n) : Prop :=
  ∃ a : ℝ, p.η = a ∧ t.η = a ∧ ‖exp (-(a:ℂ))‖ ≤ 1/2^188 ∧
    ∃ (l : PhysicalLine n a (FcWronskian.A n p.w))
      (r : PhysicalLine n a (FcWronskian.A n t.w)),
    connectedComponent (atChar (left_mem_segment ℝ (a:ℂ) b) l) =
    connectedComponent (atChar (left_mem_segment ℝ (a:ℂ) b) r)

theorem Joined.common {p t : Line n} (h : Joined b p t)
    (small : ‖exp (-b)‖ ≤ 1/4294967296) :
    globalValue p = globalValue t := by
  obtain ⟨a,hp,ht,ha,l,r,eq⟩ := h
  have sm := segment_size (by norm_num) (ha.trans (by norm_num : 1/2^188 ≤ (1:ℝ)/4294967296)) small
  have e := total_equal (fun z hz => (sm z hz).trans_lt (by norm_num)) (left_mem_segment ..) l r eq
  simpa only [globalValue,Line.q,hp,ht,Line.baxter,totalValue] using e

theorem in_frame (p : Frame n) {P : ℂ[X]} (line : PhysicalLine n p.η P) :
    ∃ j, FcWronskian.A n (p.line j).w = P := by
  obtain ⟨v,τ,hv,_,_,_,_,he⟩ := line
  let R (i : Word n) := FcWronskian.A n (p.line i).w
  have hb (y : ℂ) (j : Word n) :
      value n p.η y *ᵥ p.basis j = (R j).eval y • p.basis j := by
    rw [value_real n (by rw [←p.eta_eq j];exact (p.line j).pos)]
    have h := (p.line j).eigen_A y
    rw [p.q_eq,p.v_eq] at h
    exact h
  have hn : p.basis.repr v ≠ 0 :=
    (map_ne_zero_iff p.basis.repr p.basis.repr.injective).mpr hv
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hn
  change p.basis.repr v j ≠ 0 at hj
  refine ⟨j,Polynomial.funext fun y => ?_⟩
  have ht : ∑ k, p.basis.repr v k • (R k).eval y • p.basis k = P.eval y • v := by
    simp_rw [←hb,←mulVec_smul]
    rw [←mulVec_sum,p.basis.sum_repr,he]
  have hs := congrArg (p.basis.coord j) ht
  simp [map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply,smul_eq_mul] at hs
  apply mul_right_cancel₀ hj
  rw [mul_comm]
  exact hs

theorem distinct_of_frame (hb : ‖exp (-b)‖ ≤ 1/4294967296)
    (p : Frame n) (hp : ‖p.q‖ ≤ 1/2^188)
    (sep : ∀ i j, Joined b (p.line i) (p.line j) → i = j) :
    ∃ Q : Word n → ℂ[X], Function.Injective Q ∧ ∀ i, PhysicalLine n b (Q i) := by
  have hc : IsCompact (segment ℝ (p.η:ℂ) b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have sm := segment_size (β:=1/4294967296) (x:=(p.η:ℂ)) (by norm_num)
    (hp.trans (by norm_num : 1/2^188 ≤ (1:ℝ)/4294967296)) hb
  apply distinct_of_components hc (convex_segment _ _).isPreconnected
    (fun z hz => (sm z hz).trans_lt (by norm_num)) (right_mem_segment ..) (left_mem_segment ..)
  intro A B u v e
  obtain ⟨i,rfl⟩ := in_frame p u
  obtain ⟨j,rfl⟩ := in_frame p v
  have ij := sep i j ⟨p.η,p.eta_eq _,p.eta_eq _,hp,u,v,e⟩
  rw [ij]

end XXZ.Arithmetic.Exterior

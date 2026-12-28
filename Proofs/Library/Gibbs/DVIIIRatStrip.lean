import AnnalsGibbs.DVIIIRatRLL
import AnnalsGibbs.DVIIIRatCentre

/-! Rational conservation from the RLL identity and positivity at the centre. The centre uses the same weighted Hilbert-Schmidt form as the direct trace calculation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin (descending representative down_rep Pairs)
open Q.Generic.ABA.Limit (s s_zero s_ne s_analytic)
open Step61.Site.Fusion
variable {z r w : ℂ}

open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
variable {R : PairMatrix M M} {ρ : ℕ → ℝ} {ε : ℂ}

theorem action_sum (hb : Balance M η ε ρ) (hm : Mirror M η ε v w) (hu : IsUnit R)
    (h : liftR R * liftA M (L M η (v+η)) * liftB M (L M η (w+η)) =
      liftB M (L M η (w+η)) * liftA M (L M η (v+η)) * liftR R)
    (hw : scalar M η w ≠ 0) (G : EndSpace M) :
    (∑ i : Label, pairing R (auxAdj ρ (localAction η v G i.1 i.2)) (localAction η v G i.1 i.2)) =
      (factor M η v : ℂ) * pairing R (auxAdj ρ G) G := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hr : liftR R⁻¹ * liftR R = 1 := by
    rw [liftR_mul,Matrix.nonsing_inv_mul _ hd,liftR_one]
  have hg (x : ℂ) : liftB M (-L M η (-x-M*η)) * liftB M (L M η (x+η)) =
      scalar M η x • 1 := by rw [liftB_mul,scalar_eq,liftB_scalar]
  have hf (x : ℂ) : liftA M (-L M η (-x-M*η)) * liftA M (L M η (x+η)) =
      scalar M η x • 1 := by rw [liftA_mul,scalar_eq,liftA_scalar]
  have he := cancel_trace h hr (hg w) (hf v) hw
    (liftA_auxB _ (auxAdj ρ G)) (liftB_auxA _ G)
  conv_lhs at he =>
    rw [←liftB_spin,←liftA_spin,liftB_mul,liftB_mul,liftA_mul,liftA_mul,
      Matrix.mul_assoc _ (liftA _ _) _,physical_sum]
  conv_rhs at he =>
    rw [liftR_mul,liftR_mul,liftR_mul,trace_liftR,←hm.scalar hb,mul_conj,normSq_eq_norm_sq]
  simp only [adj_action hb hm]
  refine he.trans ?_
  rw [factor,ofReal_mul,ofReal_ofNat,pairing]
  ring

variable {x t : ℝ}

theorem mirror_pt (M : ℕ) (x t : ℝ) : Mirror M I 1 (pt M x t) (pt M x (-t)) := by
  intro k hk
  rw [S,S,pt,pt,Nat.cast_sub hk,one_mul]
  push_cast
  simp only [map_add,map_sub,map_mul,map_div₀,map_natCast,map_one,map_ofNat,conj_I,conj_ofReal]
  ring

theorem delta (M : ℕ) (x t : ℝ) : pt M x t - pt M x (-t) = t*I := by
  unfold pt
  push_cast
  ring

def value (M : ℕ) (t : ℝ) := form (den M) (restricted M 0 (t*I))

theorem conserved (M : ℕ) (ht : |t| < 1) (hx : x ≠ 0) :
    Conservation I (pt M x t) (value M t) where
  sum G := by
    have hw : (pt M x (-t) + I).re ≠ 0 := by simp [pt,hx]
    have he := rll M (pt M x t + I) hw
    rw [add_sub_add_right_eq_sub,delta] at he
    have hn := (pt_shifts M (-t) hx).scalar_ne M
    simp only [value,form,←Finset.sum_div,←Complex.re_sum]
    rw [Rational.action_sum (balance M) (mirror_pt M x t) (invertible M ht) he hn,
      re_ofReal_mul,mul_div_assoc]
  split := form_split (invertible M ht) (balance M).positive

theorem value_zero (M : ℕ) : value M 0 = hsForm M := by
  have hu := invertible M (t:=0) (by norm_num)
  rw [ofReal_zero,zero_mul] at hu
  have hh (G H : EndSpace M) : pairing (restricted M 0 0) G H = ((M:ℂ)+1)*(G*H).trace := by
    rw [pairing,Matrix.mul_assoc (auxB M G) _ (auxA _ _),exchange_at_zero,
      ←Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one,
      auxB_mul,auxB_trace]
  funext G
  rw [value,ofReal_zero,zero_mul,form,hh,hsForm,
    show (M:ℂ)+1 = ((M+1:ℝ):ℂ) by push_cast; rfl,re_ofReal_mul,
    mul_div_cancel_left₀ _ (by positivity)]

theorem ordered_arg_cont (l : List (Fin M)) :
    Continuous fun r : ℂ => ordered (fun i => scaledL M 0 (descending I r i)) l := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [ordered]
    refine Continuous.mul ?_ ih
    apply continuous_matrix
    intro q u
    simp only [atBit,Matrix.of_apply]
    apply continuous_finsetSum
    intro p _
    split
    · simp only [scaledL_zero,L,Matrix.of_apply,S,descending]
      fun_prop
    · exact continuous_const

theorem restricted_arg_cont (M : ℕ) : Continuous fun r => restricted M 0 r := by
  have hc : Continuous fun r => large M 0 r := ordered_arg_cont _
  apply continuous_matrix
  intro q p
  simp only [restricted,Matrix.of_apply,Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun _ _ => (hc.matrix_elem _ _).mul continuous_const

variable {T : Type} [TopologicalSpace T] {y : T → ℝ}

theorem value_cont (M : ℕ) (hy : Continuous y) (h : ∀ z, |y z| < 1) :
    Continuous fun q : T × EndSpace M => value M (y q.1) q.2 :=
  form_continuous (B:=fun z => restricted M 0 (y z*I)) (d:=fun _ => den M)
    ((restricted_arg_cont M).comp ((continuous_ofReal.comp hy).mul continuous_const))
    (fun _ _ => continuous_const) (fun z => invertible M (h z)) (fun _ => (balance M).positive)

#print axioms action_sum
#print axioms mirror_pt
#print axioms delta
#print axioms conserved
#print axioms value_zero
#print axioms ordered_arg_cont
#print axioms restricted_arg_cont
#print axioms value_cont
end XXZ.AnnalsGibbs.Product.Rational
end
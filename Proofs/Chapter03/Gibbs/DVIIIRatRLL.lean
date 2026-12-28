import AnnalsGibbs.DVIIIRatLimit

/-! Take the finite-dimensional limit in RLL. Regularity of all shifted factors is needed only along the approaching positive ray for the exchange at zero. -/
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
variable {ι : Type}

theorem matrix_zero {f g : ℂ → Matrix ι ι ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ y : ℝ in 𝓝[>] 0, f y = g y) : f 0 = g 0 := by
  ext i j
  exact at_zero (hf.matrix_elem i j) (hg.matrix_elem i j) (h.mono fun _ e =>
    congrArg (fun A : Matrix ι ι ℂ => A i j) e)

theorem liftR_scale (M : ℕ) (c : ℂ) (A : PairMatrix M M) :
    liftR (c • A) = c • liftR A := by
  ext i j
  simp [liftR,mul_ite]

theorem liftA_scale (M : ℕ) (c : ℂ) (A : Local M) :
    liftA M (c • A) = c • liftA M A := by
  ext i j
  simp [liftA,mul_ite]

theorem liftB_scale (M : ℕ) (c : ℂ) (A : Local M) :
    liftB M (c • A) = c • liftB M A := by
  ext i j
  simp [liftB,mul_ite]

theorem rll (M : ℕ) (v : ℂ) (hw : w.re ≠ 0) :
    liftR (restricted M 0 (v-w)) * liftA M (L M I v) * liftB M (L M I w) =
      liftB M (L M I w) * liftA M (L M I v) * liftR (restricted M 0 (v-w)) := by
  let R := fun z : ℂ => liftR (restricted M z (v-w))
  let A := fun z : ℂ => liftA M (scaledL M z v)
  let B := fun z : ℂ => liftB M (scaledL M z w)
  have hr : Continuous R := by
    apply continuous_matrix
    intro i j
    simp only [R,liftR,Matrix.of_apply]
    split
    · exact (restricted_cont M _).matrix_elem _ _
    · exact continuous_const
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    simp only [A,liftA,Matrix.of_apply]
    split
    · exact (scaledL_cont M _).matrix_elem _ _
    · exact continuous_const
  have hb : Continuous B := by
    apply continuous_matrix
    intro i j
    simp only [B,liftB,Matrix.of_apply]
    split
    · exact (scaledL_cont M _).matrix_elem _ _
    · exact continuous_const
  rw [←scaledL_zero M v,←scaledL_zero M w]
  apply matrix_zero ((hr.mul ha).mul hb) ((hb.mul ha).mul hr)
  filter_upwards [eventual_scale] with y hy
  have hh : ((y:ℂ)*w).re ≠ 0 := by
    rw [re_ofReal_mul]
    exact mul_ne_zero (ofReal_ne_zero.mp hy.1) hw
  have he := lift_exchange (v:= (y:ℂ)*v) M M hy.2 (by simp) hh
  dsimp only [Pi.mul_apply,A,B,R]
  rw [scaledL_ne M hy.1,scaledL_ne M hy.1,restricted_ne M hy.1 hy.2,mul_sub,
    liftA_scale,liftB_scale,liftR_scale]
  simp only [smul_mul_assoc,mul_smul_comm,he]
  simp only [smul_smul]
  congr 1
  ring

theorem regular_near (M : ℕ) : ∀ᶠ y : ℝ in 𝓝[>] 0, Spin.Regular M (y*I) := by
  have hd : 0 < (M:ℝ)+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos Real.pi_pos hd))] with y hy hy' k hk hk'
  have h : 0 < y := hy
  have ht : y < Real.pi / ((M:ℝ)+1) := hy'
  have hh : (k:ℝ)*y < Real.pi := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hk' : (k:ℝ) ≤ M+1) h.le).trans_lt
      ((lt_div_iff₀ hd).mp ht)
  rw [Spin.p,←mul_assoc,sinh_mul_I,←ofReal_natCast,←ofReal_mul,←ofReal_sin]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) hh).ne') I_ne_zero

theorem exchange_at_zero (M : ℕ) (G : EndSpace M) :
    restricted M 0 0 * auxA M G = auxB M G * restricted M 0 0 := by
  apply matrix_zero ((restricted_cont M 0).mul (continuous_const (y:=auxA M G)))
    ((continuous_const (y:=auxB M G)).mul (restricted_cont M 0))
  filter_upwards [eventual_scale,regular_near M] with y hy hr
  dsimp only [Pi.mul_apply]
  rw [restricted_ne M hy.1 hy.2,mul_zero,smul_mul_assoc,mul_smul_comm,exchange_both hr (by simp)]

#print axioms matrix_zero
#print axioms liftR_scale
#print axioms liftA_scale
#print axioms liftB_scale
#print axioms rll
#print axioms regular_near
#print axioms exchange_at_zero
end XXZ.AnnalsGibbs.Product.Rational
end
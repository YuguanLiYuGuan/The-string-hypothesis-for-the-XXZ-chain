import AnnalsGibbs.LimitVIIWeights
import AnnalsGibbs.DVIIIRatLocal

/-! Convergence of the rescaled symmetric-space R matrix. Restrict only after taking the product on the full auxiliary bit space. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin (descending representative down_rep Pairs)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Limit (s s_zero s_ne s_analytic)
open Step61.Site.Fusion
variable {z r w : ℂ}

def scaledL (M : ℕ) (z v : ℂ) : Local M := Matrix.of fun q r =>
  s z (v + ((M-depth q:ℕ):ℂ)*I) * (if q=r then 1 else 0) +
  s z (depth q*I) * (if opposite q=r then 1 else 0)

theorem scaledL_zero (M : ℕ) (v : ℂ) : scaledL M 0 v = L M I v := by
  ext i j
  simp [scaledL,L,s_zero,S,p]

theorem scaledL_ne (M : ℕ) (hz : z ≠ 0) (v : ℂ) :
    scaledL M z v = z⁻¹ • Spin.L M (z*I) (z*v) := by
  ext i j
  simp only [scaledL,Spin.L,s_ne hz,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Spin.S,Spin.p]
  rw [mul_add z v,show z * (((M-depth i:ℕ):ℂ)*I) = ((M-depth i:ℕ):ℂ)*(z*I) by ring,
    show z * (depth i*I) = depth i * (z*I) by ring]
  ring

theorem scaledL_cont (M : ℕ) (v : ℂ) : Continuous fun z => scaledL M z v := by
  apply continuous_matrix
  intro i j
  have hc (u : ℂ) : Continuous (fun z => s z u) :=
    continuous_iff_continuousAt.mpr fun z => (s_analytic z u).continuousAt
  exact ((hc _).mul continuous_const).add ((hc _).mul continuous_const)

theorem ordered_cont (l : List (Fin M)) (r : ℂ) :
    Continuous fun z => ordered (fun i => scaledL M z (descending I r i)) l := by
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
    · exact (scaledL_cont M _).matrix_elem _ _
    · exact continuous_const

theorem ordered_ne (l : List (Fin M)) (hz : z ≠ 0) (r : ℂ) :
    ordered (fun i => scaledL M z (descending I r i)) l =
      (z⁻¹ ^ l.length) • ordered (fun i => Spin.L M (z*I) (descending (z*I) (z*r) i)) l := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    have he : z * descending I r i = descending (z*I) (z*r) i := by unfold descending; ring
    have hf (A : Local M) : atBit i (z⁻¹ • A) = z⁻¹ • atBit i A := by
      ext p q
      simp [atBit,mul_ite,Finset.mul_sum]
    rw [ordered,ordered,scaledL_ne M hz,he,hf,ih,smul_mul_assoc,mul_smul_comm,
      smul_smul,List.length_cons,pow_succ']

def large (M : ℕ) (z r : ℂ) : Whole M M :=
  ordered (fun i => scaledL M z (descending I r i)) (List.ofFn id).reverse

def restricted (M : ℕ) (z r : ℂ) : PairMatrix M M :=
  Matrix.of fun q p => (large M z r *ᵥ embed (Pi.single p 1)) (q.1,representative q.2)

theorem large_cont (M : ℕ) (r : ℂ) : Continuous fun z => large M z r :=
  ordered_cont _ _

theorem restricted_cont (M : ℕ) (r : ℂ) : Continuous fun z => restricted M z r := by
  apply continuous_matrix
  intro q p
  simp only [restricted,Matrix.of_apply,Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun _ _ => ((large_cont M r).matrix_elem _ _).mul continuous_const

theorem scales (M : ℕ) (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (r : ℂ) (F : Pairs M M) :
    large M z r *ᵥ embed F = embed ((z⁻¹ ^ M • matrix M M (z*I) (z*r)) *ᵥ F) := by
  rw [large,ordered_ne _ hz,List.length_reverse,List.length_ofFn,Matrix.smul_mulVec,
    restricts M M he (z*r) F,Matrix.smul_mulVec]
  rfl

theorem restricted_ne (M : ℕ) (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (r : ℂ) :
    restricted M z r = z⁻¹ ^ M • matrix M M (z*I) (z*r) := by
  ext q p
  rw [restricted,Matrix.of_apply,scales M hz he,mulVec_single_one]
  simp [embed]

theorem eventual_scale :
    ∀ᶠ y : ℝ in 𝓝[>] 0, (y:ℂ) ≠ 0 ∧ sinh ((y:ℂ)*I) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds Real.pi_pos)] with y hy hy'
  have h : 0 < y := hy
  rw [sinh_mul_I,←ofReal_sin]
  exact ⟨ofReal_ne_zero.mpr h.ne',mul_ne_zero
    (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h hy').ne') I_ne_zero⟩

theorem at_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ y : ℝ in 𝓝[>] 0, f y = g y) : f 0 = g 0 := by
  have hh : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact tendsto_nhds_unique (Tendsto.congr' (show (f ∘ (↑)) =ᶠ[𝓝[>] (0:ℝ)] (g ∘ (↑)) from h) (hf.continuousAt.tendsto.comp hh))
    (hg.continuousAt.tendsto.comp hh)

theorem restricted_zero (M : ℕ) (r : ℂ) : Restricts (large M 0 r) (restricted M 0 r) := by
  intro F
  funext q
  apply at_zero (f:=fun z => (large M z r *ᵥ embed F) q)
    (g:=fun z => embed (restricted M z r *ᵥ F) q)
  · exact continuous_finsetSum _ fun _ _ => ((large_cont M r).matrix_elem _ _).mul continuous_const
  · exact continuous_finsetSum _ fun _ _ => ((restricted_cont M r).matrix_elem _ _).mul continuous_const
  filter_upwards [eventual_scale] with y hy
  rw [restricted_ne M hy.1 hy.2]
  exact congrFun (scales M hy.1 hy.2 r F) q

theorem invertible (M : ℕ) {t : ℝ} (ht : |t| < 1) :
    IsUnit (restricted M 0 (t*I)) := by
  apply (restricted_zero M _).unit
  apply ordered_unit
  intro j
  rw [scaledL_zero]
  apply L_unit
  · rw [S,descending]
    intro e
    have h := congrArg Complex.im e
    simp at h
    have hj : (j.val:ℝ)+1 ≤ M := by exact_mod_cast j.isLt
    linarith [(abs_lt.mp ht).1]
  · rw [descending]
    intro e
    have h := congrArg Complex.im e
    simp at h
    linarith [(abs_lt.mp ht).2, Nat.cast_nonneg (α:=ℝ) j.val]

#print axioms scaledL_zero
#print axioms scaledL_ne
#print axioms scaledL_cont
#print axioms ordered_cont
#print axioms ordered_ne
#print axioms large_cont
#print axioms restricted_cont
#print axioms scales
#print axioms restricted_ne
#print axioms eventual_scale
#print axioms at_zero
#print axioms restricted_zero
#print axioms invertible
end XXZ.AnnalsGibbs.Product.Rational
end
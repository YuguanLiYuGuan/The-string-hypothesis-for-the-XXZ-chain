import StringsIX.OpRatScale
import StringsIX.OpRatContinuous

/-! Fixed length and fixed fusion level. Pass to the rational limit
in both initial values and in the matrix recurrence. No convergence
assumption is imposed on joint eigenvectors or on Baxter roots. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Matrix Complex Finset Q.Generic Q.Generic.ABA Filter
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000

variable (e : RatEnds) {v : ℂ} {L M : ℕ}

private theorem at_zero {f g : ℂ → Product.Physical L}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ t : ℝ, (t:ℂ) ≠ 0 → f t = g t) : f 0 = g 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    rw [← ofReal_zero]
    exact (continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique _ (hg.tendsto.comp ht)
  refine (hf.tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  exact he t (ofReal_ne_zero.mpr h)

theorem fused_zero (hv : v.re ≠ 0) (L i : ℕ) :
    e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) := by
  refine at_zero (e.fusedZ_at hv L i 0)
    ((e.edgeZ_at hv L i).smul (continuousAt_const (y:=(1 : Product.Physical L)))) ?_
  intro t ht
  change e.fusedZ t L v i 0 = e.edgeZ t L v i • (1 : Product.Physical L)
  rw [e.fusedZ_scale ht,e.edgeZ_scale ht,(e.scaled t).fused_zero,smul_smul]

theorem initial (hv : v.re ≠ 0) (L i : ℕ) : e.Initial L v i := by
  refine ⟨e.fused_zero hv L i,?_⟩
  refine at_zero ((e.lowerZ_at hv L i).smul (e.fusedZ_at hv L i 1))
    ((e.edgeZ_at hv L i).smul (e.basicZ_at L (e.u v i))) ?_
  intro t ht
  have h : ((t:ℂ)*v).re ≠ 0 := by simp [hv,ofReal_ne_zero.mp ht]
  have he := ((e.scaled t).initial h L i).2
  change e.lowerZ t L v i • e.fusedZ t L v i 1 =
    e.edgeZ t L v i • e.basicZ t L (e.u v i)
  rw [e.lowerZ_scale ht,e.fusedZ_scale ht,e.edgeZ_scale ht,e.basicZ_scale ht,e.u_scale]
  let a := (t:ℂ)⁻¹^(2*L)
  let b := a * (t:ℂ)⁻¹
  rw [mul_smul a,mul_smul b,smul_comm ((e.scaled t).lower _ _ _) b,
    he,smul_comm ((e.scaled t).edge _ _ _) a,smul_comm a b]

theorem full_step (hv : v.re ≠ 0) (L i m : ℕ) : e.Step L v i m := by
  unfold Step
  let j := i+m+1
  refine at_zero ((e.lowerZ_at hv L j).smul (e.fusedZ_at hv L i (m+2)))
    (((e.basicZ_at L (e.u v j)).mul (e.fusedZ_at hv L i (m+1))).sub
      ((e.upperZ_at hv L j).smul (e.fusedZ_at hv L i m))) ?_
  intro t ht
  have h : ((t:ℂ)*v).re ≠ 0 := by simp [hv,ofReal_ne_zero.mp ht]
  have he := (e.scaled t).full_step h L i m
  unfold Ends.Step at he
  unfold j
  change e.lowerZ t L v (i+m+1) • e.fusedZ t L v i (m+2) =
    e.basicZ t L (e.u v (i+m+1)) * e.fusedZ t L v i (m+1) -
      e.upperZ t L v (i+m+1) • e.fusedZ t L v i m
  rw [e.lowerZ_scale ht,e.upperZ_scale ht,e.basicZ_scale ht,e.u_scale,
    e.fusedZ_scale ht,e.fusedZ_scale ht,e.fusedZ_scale ht,smul_mul_assoc,mul_smul_comm]
  let a := (t:ℂ)⁻¹^(2*L)
  let b := a * (t:ℂ)⁻¹
  rw [mul_smul a ((e.scaled t).lower _ _ _),mul_smul a ((e.scaled t).upper _ _ _),
    smul_comm ((e.scaled t).lower _ _ _) b,
    smul_comm ((e.scaled t).upper _ _ _) b,he,smul_sub,smul_sub]

variable {x : State L} {τ : ℂ → ℂ}

theorem basic_eigen (hx : e.Eigen L x τ) (v : ℂ) : op (e.basic L v) x = τ v • x :=
  WithLp.ofLp_injective 2 (hx v)

theorem fused_eigen (hv : v.re ≠ 0) (hx : e.Eigen L x τ) (i m : ℕ) :
    op (e.fused L v i m) x = e.spec L τ v i (m+1) • x := by
  have hi := e.initial hv L i
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [hi.1,value_one]
    simp only [op,map_smul,map_one,smul_apply]
    rfl
  | one =>
    have hn := e.lower_ne hv L i
    apply smul_right_injective _ hn
    dsimp only
    rw [← smul_apply,show e.lower L v i • op (e.fused L v i 1) =
      e.edge L v i • op (e.basic L (e.u v i)) by simp only [op,← map_smul,hi.2],
      smul_apply,e.basic_eigen hx,value_step,value_one,value_zero,Nat.add_zero,Function.comp_apply,
      mul_zero,sub_zero,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_comm]
  | more m ih ih' =>
    have hn := e.lower_ne hv L (i+m+1)
    have he := e.full_step hv L i m
    unfold Step at he
    have h : e.lower L v (i+m+1) • op (e.fused L v i (m+2)) =
        op (e.basic L (e.u v (i+m+1))) * op (e.fused L v i (m+1)) -
          e.upper L v (i+m+1) • op (e.fused L v i m) := by
      simp only [op,← map_smul,he,map_sub,map_mul]
    apply smul_right_injective _ hn
    dsimp only
    rw [value_step,← smul_apply,h,_root_.sub_apply,mul_apply_eq_comp,
      smul_apply,ih',ih,
      map_smul,e.basic_eigen hx,smul_smul,smul_smul,← sub_smul,
      Function.comp_apply,← Nat.add_assoc,smul_smul,mul_div_cancel₀ _ hn,mul_comm]

theorem normalized (L M N D : ℕ) (v : ℂ) :
    e.normalizedProduct L M N (D+1) v =
      (e.edge L v 0 * e.edge L v (D+1))⁻¹ • (e.fused L v 1 M * e.fused L v 0 N) := by
  have hs : e.edge L v 0 * e.edge L v (D+1) =
      (e.coeff v 0 * e.coeff v (D+1)) * (Product.Rational.scalar D I v ^ L)^2 := by
    simp only [edge,edgeZ,Limit.s_zero,id_eq,coeff,Product.Rational.scalar,
      Product.Rational.S,u,mul_pow,← pow_mul,Nat.mul_comm L]
    ring
  rw [normalizedProduct,Nat.add_sub_cancel,hs]
  simp only [fused,fusedZ,e.u_succ,e.u_zero,weight,mul_inv,inv_pow]

theorem product_action (hv : v.re ≠ 0) (hx : e.Eigen L x τ) (M N D : ℕ) :
    op (e.normalizedProduct L M N (D+1) v) x =
      (e.spec L τ v 1 (M+1) * e.spec L τ v 0 (N+1) /
        (e.edge L v 0 * e.edge L v (D+1))) • x := by
  have ha := e.fused_eigen hv hx 1 M
  have hb := e.fused_eigen hv hx 0 N
  unfold op at ha hb
  rw [e.normalized,op,map_smul,map_mul,smul_apply,mul_apply_eq_comp,hb,map_smul,
    ha,smul_smul,smul_smul,div_eq_inv_mul,mul_comm (e.spec L τ v 1 _),mul_assoc]

theorem matrix_action (hv : v.re ≠ 0) (hx : e.Eigen L x τ) :
    op (e.pMatrix L M v) x = e.P L (M+2) τ v • x := by
  rw [pMatrix,P,mul_comm (e.spec L τ v 0 _)]
  exact e.product_action hv hx _ _ _

#print axioms initial
#print axioms full_step
#print axioms fused_eigen
#print axioms normalized
#print axioms product_action
#print axioms matrix_action
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end

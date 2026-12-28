import AnnalsGibbs.FuseVIIMatrix
import AnnalsGibbs.FuseVIIRows

/-! The two initial conditions are identities of actual matrices in
the full spin coordinates, before restriction to a particle sector. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Matrix hiding row
open Complex Finset Q.Generic Q.Generic.ABA Q.Generic.ABA.Open
open Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1500000

variable (e : Ends) {v : ℂ} {L : ℕ}

theorem fused_zero (L : ℕ) (v : ℂ) (i : ℕ) :
    e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) := by
  have hw : e.weight v i 0 0 0 = e.coeff v i := by
    simp [weight,prefactor,outer,inner,coeff]
  have hu (f : Fin (0+1) → Product.Physical L) : ∑ j, f j = f 0 := Fin.sum_univ_one f
  rw [fused,Reorder.transfer,hu,hu,hw,row_zero,row_zero,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul,smul_smul,
    edge,Nat.mul_comm 2 L,pow_mul,sq,mul_assoc]

def boundaryPair (v : ℂ) (i : ℕ) (a b : Bool) :=
  e.b e.plus (if a then -e.u v (i+1) else e.u v (i+1)) *
  e.b e.minus (if b then -e.u v i else e.u v i)

theorem weight_one (hv : v.re ≠ 0) (L i : ℕ) (a b : Bool) :
    e.lower L v i * e.weight v i 1 (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      e.edge L v i * e.boundaryPair v i a b := by
  have hn := e.reflected_ne hv (i+1)
  have hc := e.pivot_ne hv i
  have hl := e.b_ne e.plus (v:=e.u v (i+1)) (by rwa [e.u_re])
  have hr := e.b_ne e.minus (v:=e.u v i) (by rwa [e.u_re])
  cases a <;> cases b <;>
    simp [weight,prefactor,inner,outer,boundaryPair,finTwoEquiv,prod_range_succ,
      lower,edge,coeff] <;> field_simp

theorem basic_sum (L : ℕ) (v : ℂ) (i : ℕ) :
    e.basic L (e.u v i) = ∑ a : Bool, ∑ b : Bool, e.boundaryPair v i a b •
      (row 1 e.η (e.u v i) Fin.revPerm (finTwoEquiv.symm a) (finTwoEquiv.symm b) *
       row 1 e.η (e.u v i) 1 (finTwoEquiv.symm b) (finTwoEquiv.symm a) : Product.Physical L) := by
  let l := List.finRange L
  have hd := Q.Generic.ABA.Open.diagonal e.η (0 : Fin L → ℂ) (ratio e.α e.minus) (e.u v i) l
  have hr : (List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L)).reverse = l.reverse := by
    exact congrArg List.reverse (List.ofFn_id _)
  simp only [basic,tau,A,D,show List.finRange L = l from rfl,hd.1,hd.2,back,neg_zero]
  simp only [show List.finRange L = l from rfl,row_one,reversed,List.ofFn_id,hr,Fintype.sum_bool,spinMatrix,Matrix.submatrix_mul_equiv,
    smul_add,smul_smul,boundaryPair,ite_true,
    Bool.false_eq_true,ite_false,e.u_succ,neg_add,sub_eq_add_neg,b,η,boundary_ratio]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem initial (hv : v.re ≠ 0) (L i : ℕ) : e.Initial L v i := by
  refine ⟨e.fused_zero L v i,?_⟩
  rw [fused,Reorder.transfer,e.basic_sum,← Equiv.sum_comp finTwoEquiv.symm]
  simp only [Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp finTwoEquiv.symm]
  exact sum_congr rfl fun b _ => by rw [smul_smul,smul_smul,e.weight_one hv]

#print axioms fused_zero
#print axioms weight_one
#print axioms basic_sum
#print axioms initial
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

/-! Nonzero polynomials on the open chain give simultaneous regular
evaluations on a dense subset. At a root of unity their squares of
hyperbolic sines have period πi in the half argument. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Filter Finset Complex
open scoped Topology
set_option maxHeartbeats 950000
variable (e : Ends) {L N D : ℕ} {τ f : ℂ → ℂ} {c : Fin (N+1) → ℂ}

theorem dense_samples (D : ℕ) (hf : ∀ z, AnalyticAt ℂ f z) (hn : f ≠ 0) :
    Dense {v : ℂ | ∀ j ≤ D+1, e.sample f v j ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨z,hz⟩ := hne
  have hs (j : Fin (D+2)) : ∀ᶠ v in 𝓝[≠] z, e.sample f v j ≠ 0 := by
    let g := fun v => e.sample f v j
    have hg : AnalyticOnNhd ℂ g Set.univ := by
      intro v _
      exact (hf _).comp (by unfold u; fun_prop : AnalyticAt ℂ (fun v => 2*e.u v j-e.η) v)
    by_contra h
    have hzero : g = 0 := hg.eq_of_frequently_eq (fun _ _ => analyticAt_const)
      (z₀:=z) (by simpa [g] using h)
    apply hn
    funext w
    have he := congrFun hzero ((w+e.η)/2 - (j.val:ℂ)*e.η)
    simp only [g,sample,u,sub_add_cancel,Pi.zero_apply] at he
    rwa [show 2*((w+e.η)/2) - e.η = w by ring] at he
  obtain ⟨v,hv,hvs⟩ := ((show ∀ᶠ v in 𝓝[≠] z, v ∈ U from
    (hU.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and (eventually_all.mpr hs)).exists
  exact ⟨v,hv,fun j hj => hvs ⟨j,by omega⟩⟩

theorem dense_open {U : Set ℂ} (ho : IsOpen U) (D : ℕ)
    (hq : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).RealSolution c) :
    Dense {v : U | ∀ j ≤ D+1,
      e.sample ((Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c) v j ≠ 0} := by
  have ha (z : ℂ) : AnalyticAt ℂ ((Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c) z := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1), (sinh (w/2)^2)^j.val * c j) z
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := dense_iff_inter_open.mp (e.dense_samples D ha hq.1)
    _ (ho.isOpenMap_subtype_val W hw) (hW.image _)
  exact ⟨v,hv,hs⟩

theorem shift_period {q : ℕ} (hp : (D:ℝ)*e.α = q*Real.pi) (v : ℂ) (j : ℕ) :
    e.u v (j+D) = e.u v j + q*(Real.pi:ℂ)*I := by
  have hc : (D:ℂ)*e.α = q*(Real.pi:ℂ) := by exact_mod_cast hp
  unfold u η
  push_cast
  rw [← hc]
  ring

theorem sinh_period (q : ℕ) (z : ℂ) :
    sinh (z+q*(Real.pi:ℂ)*I) = (-1:ℂ)^q * sinh z := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,← add_assoc,sinh_add_pi_mul_I,ih,pow_succ]
    ring

theorem sample_period {q : ℕ} (hp : (D:ℝ)*e.α = q*Real.pi) (v : ℂ) (j : ℕ)
    (L : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    e.sample ((Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c) v (j+D) =
      e.sample ((Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c) v j := by
  simp only [sample,Q.Equation.eval,Q.openEnds,dotProduct,e.shift_period hp]
  rw [show (2*(e.u v j+q*(Real.pi:ℂ)*I)-e.η)/2 =
    (2*e.u v j-e.η)/2 + q*(Real.pi:ℂ)*I by ring,sinh_period,mul_pow,pow_right_comm]
  simp

theorem edge_period {q : ℕ} (hp : (D:ℝ)*e.α = q*Real.pi) {v : ℂ} (hv : v.re ≠ 0) (L : ℕ) :
    e.edge L v 0 / e.edge L v D = e.coeff v 0 / e.coeff v D := by
  have h := e.shift_period hp v 0
  rw [zero_add] at h
  rw [edge,edge,h,sinh_period,mul_pow,pow_mul ((-1:ℂ)^q) 2 L,pow_right_comm _ q 2,neg_one_sq,one_pow,one_pow,one_mul]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (e.bulk_ne hv 0))

#print axioms dense_samples
#print axioms dense_open
#print axioms sample_period
#print axioms edge_period
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

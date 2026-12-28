import AnnalsGibbs.FuseVIIInitial

/-! The ordinary remainder, the last-level cycle and the shorter
transfer matrix in the Gibbs spin coordinates. The matrix recursion
is only needed up to the indicated level and starting at i=0,1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Filter Finset Complex
set_option maxHeartbeats 1300000
variable (e : Ends) {L N M : ℕ} {τ : ℂ → ℂ} {x : State L} {v : ℂ}
  {U : Set ℂ} {c : Fin (N+1) → ℂ}

def P (L D : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  e.spec L τ v 0 D * e.spec L τ v 1 D / (e.edge L v 0 * e.edge L v D)

def X (L M : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  e.spec L τ v 1 (M+1) / e.edge L v 0

def short (M : ℕ) (v : ℂ) : Weight M :=
  fun i j => (e.coeff v 0)⁻¹ * e.weight v 1 M i j

def Hierarchy (L D : ℕ) (v : ℂ) : Prop :=
  ∀ i ≤ 1, ∀ m, i+m+2 ≤ D → e.Step L v i m

theorem spec_eq {f : ℂ → ℂ} {D : ℕ} (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v j ≠ 0) (i m : ℕ) (hm : i+m ≤ D+1) :
    e.spec L τ v i m = F (e.sample f v) (e.edge L v) i (i+m) :=
  (e.recurrence hv hf hq).value_eq i m hm

theorem regular (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (hx : e.Eigen L x τ)
    (hq : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).RealSolution c)
    (hs : ∀ v ∈ U, e.Hierarchy L (M+2) v) :
    Dense {v : U | (e.data M (M+2) (M+2) v).Regular x (e.P L (M+2) τ v)} := by
  apply (e.dense_open ho (M+2) hq).mono
  intro z hz
  have h := hv z z.property
  have ht := hs z z.property
  have hf := e.spec_eq h hq.2.1 hz
  refine ⟨_,_,hz,mul_ne_zero (e.edge_ne h L 0) (e.edge_ne h L (M+2)),
    e.product M (M+2) (M+1) L z,?_,?_,?_⟩
  · have he := e.fused_eigen h hx 1 M (e.initial h L 1) (fun j hj => ht 1 le_rfl j (by omega))
    rw [hf 1 (M+1) (by omega),show 1+(M+1) = M+2 by omega,fused,e.u_succ,e.u_zero] at he
    exact he
  · have he := e.fused_eigen h hx 0 (M+2) (e.initial h L 0) (fun j hj => ht 0 (by omega) j (by omega))
    rw [hf 0 (M+3) (by omega),zero_add,fused,e.u_zero] at he
    exact he
  · rw [P,hf 0 (M+2) (by omega),hf 1 (M+2) (by omega),zero_add,Nat.one_add,normalized]

theorem cycle {q : ℕ} (hp : ((M+2:ℕ):ℝ)*e.α = q*Real.pi)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (hx : e.Eigen L x τ)
    (hq : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).RealSolution c)
    (hs : ∀ v ∈ U, e.Hierarchy L (M+2) v) :
    Dense {v : U | (e.data (M+1) (M+1) (M+2) v).Cycle x
      (e.P L (M+2) τ v) (e.X L M τ v) 1 (e.coeff v 0 / e.coeff v (M+2))} := by
  apply (e.dense_open ho (M+2) hq).mono
  intro z hz
  have h := hv z z.property
  have ht := hs z z.property
  have hf := e.spec_eq h hq.2.1 hz
  refine ⟨_,_,hz,e.edge_ne h L 0,e.edge_ne h L (M+2),
    e.product (M+1) (M+1) (M+1) L z,?_,?_,?_,?_,?_,?_,?_⟩
  · have he := e.fused_eigen h hx 1 (M+1) (e.initial h L 1) (fun j hj => ht 1 le_rfl j (by omega))
    rw [hf 1 (M+2) (by omega),show 1+(M+2) = M+3 by omega,fused,e.u_succ,e.u_zero] at he
    exact he
  · have he := e.fused_eigen h hx 0 (M+1) (e.initial h L 0) (fun j hj => ht 0 (by omega) j (by omega))
    rw [hf 0 (M+2) (by omega),zero_add,fused,e.u_zero] at he
    exact he
  · rw [P,hf 0 (M+2) (by omega),hf 1 (M+2) (by omega),zero_add,Nat.one_add,normalized]
  · rw [X,hf 1 (M+1) (by omega),Nat.one_add]
  · simpa only [zero_add,one_mul] using e.sample_period hp z 0 L τ c
  · simpa only [Nat.one_add,one_mul] using e.sample_period hp z 1 L τ c
  · exact (e.edge_period hp h L).symm

private theorem short_scalar (a b c : ℂ) (L : ℕ) :
    ((a ^ L)⁻¹)^2 * b⁻¹ * c = c / (b*a^(2*L)) := by
  rw [div_eq_mul_inv,mul_inv,← inv_pow,← pow_mul,Nat.mul_comm L 2]
  ring

theorem short_eigen (hv : v.re ≠ 0) (hx : e.Eigen L x τ)
    (hs : e.Hierarchy L (M+2) v) :
    op (lastMatrix L e.η v (e.short M v)) x = e.X L M τ v • x := by
  have he := e.fused_eigen hv hx 1 M (e.initial hv L 1) (fun j hj => hs 1 le_rfl j (by omega))
  have hw : transfer L e.η (v+e.η) (e.short M v) = (e.coeff v 0)⁻¹ • e.fused L v 1 M := by
    simp only [fused,e.u_succ,e.u_zero,transfer,short,smul_sum,smul_smul]
  rw [lastMatrix,hw,op,map_smul,map_smul,smul_apply,smul_apply]
  unfold op at he
  rw [he,smul_smul,smul_smul,X,edge,e.u_zero,short_scalar]

#print axioms spec_eq
#print axioms regular
#print axioms cycle
#print axioms short_eigen
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

import AnnalsGibbs.PVIIISpectrum

/-! At D α = q π the two shifts of Q have sign (-1)^(qN), where
N is the particle number. No phase restriction on the twist is used. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ : ℝ} {L N D q : ℕ} {τ : ℂ → ℂ} {c : Fin (N+1) → ℂ}
    {U : Set ℂ}

theorem dense_samples (ho : IsOpen U) (D : ℕ)
    (hq : (Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).RealSolution c) :
    Dense {v : U | ∀ j ≤ D+1,
      (grid α).sample ((Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).eval c) v j ≠ 0} := by
  have ha (z : ℂ) : AnalyticAt ℂ ((Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).eval c) z := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1),
      sinh (w/2)^j.val * cosh (w/2)^(N-j.val) * c j) z
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := dense_iff_inter_open.mp ((grid α).dense_samples D ha hq.1)
    _ (ho.isOpenMap_subtype_val W hw) (hW.image _)
  exact ⟨v,hv,hs⟩

theorem cosh_period (q : ℕ) (z : ℂ) :
    cosh (z+q*(Real.pi:ℂ)*I) = (-1:ℂ)^q * cosh z := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,← add_assoc,cosh_add_pi_mul_I,ih,pow_succ]
    ring

theorem sample_period (hp : (D:ℝ)*α = q*Real.pi) (v : ℂ) (j : ℕ)
    (φ : ℝ) (L : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    let f := (Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).eval c
    (grid α).sample f v (j+D) = (-1:ℂ)^(q*N) * (grid α).sample f v j := by
  dsimp only [Ends.sample,Q.Equation.eval,Q.periodic,dotProduct]
  rw [(grid α).shift_period hp,show (2*((grid α).u v j+q*(Real.pi:ℂ)*I)-(grid α).η)/2 =
    (2*(grid α).u v j-(grid α).η)/2 + q*(Real.pi:ℂ)*I by ring,
    Ends.sinh_period,cosh_period,pow_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ((-1:ℂ)^q)^N = ((-1:ℂ)^q)^i.val * ((-1:ℂ)^q)^(N-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [h,mul_pow,mul_pow]
  ring

theorem edge_ratio (hp : (D:ℝ)*α = q*Real.pi) {v : ℂ} (hv : v.re ≠ 0) (φ : ℝ) (L : ℕ) :
    edge α φ L v 0 / edge α φ L v D = Q.twist φ ^ D / ((-1:ℂ)^q)^L := by
  have he := (grid α).shift_period hp v 0
  rw [zero_add] at he
  have hn := (grid α).bulk_ne hv 0
  have hz := twist_ne φ
  rw [edge,edge,he,Ends.sinh_period,mul_pow,pow_zero,inv_one,one_mul]
  field_simp

theorem cycle {M : ℕ} (hp : ((M+2:ℕ):ℝ)*α = q*Real.pi)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (ht : ∀ v, AnalyticAt ℂ τ v)
    (hq : (Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).RealSolution c) (v : U) :
    P α φ L (M+2) τ v =
      (1 + (-1:ℂ)^(q*N) * X α φ L M τ v) *
      (1 + Q.twist φ ^ (M+2) / ((-1:ℂ)^q)^L * ((-1:ℂ)^(q*N) * X α φ L M τ v)) := by
  let f := (Q.periodic L N sinh cosh τ (grid α).η (Q.twist φ)).eval c
  let S := {z : U | ∀ j ≤ M+3, (grid α).sample f z j ≠ 0}
  let g := fun z : U => (1 + (-1:ℂ)^(q*N) * X α φ L M τ z) *
      (1 + Q.twist φ ^ (M+2) / ((-1:ℂ)^q)^L * ((-1:ℂ)^(q*N) * X α φ L M τ z))
  have he : Set.EqOn (U.domRestrict (P α φ L (M+2) τ)) g S := by
    intro z hz
    have hn := hv z z.property
    have hs := spec_eq hn hq.2.1 (K:=M+2) hz
    have ha : (grid α).sample f z (M+2) = (-1:ℂ)^(q*N) * (grid α).sample f z 0 := by
      simpa only [zero_add] using sample_period hp z 0 φ L τ c
    have hb : (grid α).sample f z (M+3) = (-1:ℂ)^(q*N) * (grid α).sample f z 1 := by
      simpa only [Nat.one_add] using sample_period hp z 1 φ L τ c
    have hc := Inversion.cycle (h:=edge α φ L z) (Nat.succ_pos (M+1))
      (by rw [pow_right_comm,neg_one_sq,one_pow] : ((-1:ℂ)^(q*N))^2 = 1)
      (edge_ne _ _ hn L 0) (edge_ne _ _ hn L (M+2)) (hz 0 (by omega)) (hz 1 (by omega)) ha hb
    have h₀ := edge_ne α φ hn L 0
    have h₁ := edge_ne α φ hn L (M+2)
    dsimp only [Set.domRestrict,g,P,X]
    rw [hs 0 (M+2) (by omega),hs 1 (M+2) (by omega),hs 1 (M+1) (by omega),
      zero_add,Nat.one_add,Nat.one_add,← edge_ratio hp hn φ L]
    unfold Inversion.normalized at hc
    rw [hc]
    field_simp
    rfl
  have hx := (X_holomorphic α φ hv ht L M).continuousOn.domRestrict
  have hg : Continuous g := by
    exact (continuous_const.add (continuous_const.mul hx)).mul
      (continuous_const.add (continuous_const.mul (continuous_const.mul hx)))
  exact he.closure (P_holomorphic α φ hv ht L (M+2)).continuousOn.domRestrict hg
    (dense_samples ho (M+2) hq v)

#print axioms dense_samples
#print axioms sample_period
#print axioms edge_ratio
#print axioms cycle
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end

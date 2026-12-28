import StringsIX.OpMatrix
import StringsIX.OpAnalytic

/-! The product at auxiliary dimensions M+1 and M+3 computes the
remainder. The recurrence suffices for the eigenvector identity, even
if a shifted value of Q vanishes. We also give the finite sums on the
dense set where their individual terms are defined. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 1100000

variable (e : SineEnds) {L M N : ℕ} {τ : ℂ → ℂ} {x : State L} {v : ℂ}

theorem scalar_identity (hv : Real.sin (2*v.im) ≠ 0) (L : ℕ) (τ : ℂ → ℂ) (n : ℕ) :
    e.spec L τ v 0 (n+1) * e.spec L τ v 1 (n+1) -
      e.spec L τ v 0 (n+2) * e.spec L τ v 1 n =
        e.edge L v 0 * e.edge L v (n+1) := by
  unfold spec
  induction n with
  | zero => simp [value_one,value_zero]
  | succ n ih =>
    have hn := e.lower_ne hv L (n+1)
    apply mul_left_cancel₀ hn
    rw [value_step (i:=1) n,value_step (i:=0) (n+1),Nat.one_add,zero_add,
      mul_sub,mul_left_comm _ _ (_ / _),mul_div_cancel₀ _ hn,
      ← mul_assoc _ (_ / _) _,mul_div_cancel₀ _ hn]
    linear_combination e.upper L v (n+1) * ih - e.edge L v 0 * e.balance hv L (n+1)

theorem remainder_action (hv : Real.sin (2*v.im) ≠ 0) (hx : e.Eigen L x τ) :
    op ((e.data M (M+2) (M+2) v).normalizedProduct L) x =
      (e.P L (M+2) τ v - 1) • x := by
  have h₁ := e.fused_eigen hv hx 1 M (e.initial hv L 1) (fun j _ => e.full_step hv L 1 j)
  have h₀ := e.fused_eigen hv hx 0 (M+2) (e.initial hv L 0) (fun j _ => e.full_step hv L 0 j)
  rw [fused,e.u_succ,e.u_zero] at h₁
  rw [fused,e.u_zero] at h₀
  have hn := mul_ne_zero (e.edge_ne hv L 0) (e.edge_ne hv L (M+2))
  have he : e.spec L τ v 0 (M+2) * e.spec L τ v 1 (M+2) -
      e.edge L v 0 * e.edge L v (M+2) = e.spec L τ v 1 (M+1) * e.spec L τ v 0 (M+3) := by
    linear_combination e.scalar_identity hv L τ (M+1)
  rw [P,div_sub_one hn,he]
  exact Data.eigen (e.product M (M+2) (M+1) L v) h₁ h₀

variable {U : Set ℂ} {c : Fin (N+1) → ℂ} {f : ℂ → ℂ}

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

theorem spec_eq {f : ℂ → ℂ} {D : ℕ} (hv : Real.sin (2*v.im) ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v j ≠ 0) (i m : ℕ) (hm : i+m ≤ D+1) :
    e.spec L τ v i m = F (e.sample f v) (e.edge L v) i (i+m) :=
  (e.recurrence hv hf hq).value_eq i m hm

theorem regular (ho : IsOpen U) (hv : ∀ v ∈ U, Real.sin (2*v.im) ≠ 0)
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

#print axioms scalar_identity
#print axioms remainder_action
#print axioms dense_open
#print axioms spec_eq
#print axioms regular
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end

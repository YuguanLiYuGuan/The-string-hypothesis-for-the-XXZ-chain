import StringsIX.OpRatEdges

/-! At the rational point the boundary factors are affine in u.
Use the recurrence throughout the two half-planes, and the sum over
Q only where all its finitely many denominators are nonzero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Complex Finset Filter Q.Generic.ABA
open scoped Topology
set_option maxHeartbeats 1000000
variable (e : RatEnds) {v : ℂ} {τ : ℂ → ℂ}

theorem b_analytic (g : ℝ) (v : ℂ) : AnalyticAt ℂ (e.b g) v := by
  simp only [b,bZ,Limit.s_zero,Limit.c_zero]
  unfold Q.boundary
  fun_prop

theorem B_analytic (v : ℂ) : AnalyticAt ℂ e.B v :=
  (e.b_analytic e.plus v).mul (e.b_analytic e.minus v)

theorem u_analytic (v : ℂ) (j : ℕ) : AnalyticAt ℂ (fun z => e.u z j) v := by unfold u; fun_prop

theorem r_analytic (hv : v.re ≠ 0) (j : ℕ) : AnalyticAt ℂ (fun z => e.rZ 0 z j) v := by
  apply Finset.analyticAt_fun_prod
  intro k _
  exact ((e.B_analytic _).comp (e.u_analytic v k)).div
    ((e.B_analytic _).comp (e.u_analytic v k).neg) (e.reflected_ne hv k)

theorem coeff_analytic (hv : v.re ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => e.coeff z j) v := by
  simp only [coeff,coeffZ,Limit.s_zero,id_eq]
  exact ((e.r_analytic hv j).mul (by unfold u; fun_prop)).div
    ((e.B_analytic _).comp (e.u_analytic v j).neg) (e.reflected_ne hv j)

theorem edge_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.edge L z j) v := by
  simp only [edge,edgeZ,Limit.s_zero,id_eq]
  exact (e.coeff_analytic hv j).mul (by unfold u; fun_prop)

theorem upper_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.upper L z j) v := by
  simp only [upper,upperZ,Limit.s_zero,id_eq]
  have h₁ : AnalyticAt ℂ (fun z => (2*e.u z (j+1))) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v j)
  have h₃ : AnalyticAt ℂ (fun z => (e.u z (j+1)) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => (2*e.u z j + I)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem lower_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.lower L z j) v := by
  simp only [lower,lowerZ,Limit.s_zero,id_eq]
  have h₁ : AnalyticAt ℂ (fun z => (2*e.u z j)) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v (j+1)).neg
  have h₃ : AnalyticAt ℂ (fun z => (e.u z j) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => (2*e.u z j + I)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem spec_analytic (hv : v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L i m : ℕ) :
    AnalyticAt ℂ (fun z => e.spec L τ z i m) v := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero => simp only [value_zero]; exact analyticAt_const
  | one => simp only [value_one]; exact e.edge_analytic hv _ _
  | more m ih ih' =>
    simp only [value_step,Function.comp_apply]
    exact ((((ht _).comp (e.u_analytic v (i+m))).mul ih').sub
      ((e.upper_analytic hv L (i+m)).mul ih)).div (e.lower_analytic hv L (i+m)) (e.lower_ne hv L (i+m))

variable {U : Set ℂ}

theorem P_holomorphic (hv : ∀ v ∈ U, v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L D : ℕ) :
    DifferentiableOn ℂ (e.P L D τ) U := by
  intro z hz
  have h := hv z hz
  exact (((e.spec_analytic h ht L 0 D).mul (e.spec_analytic h ht L 1 D)).div
    ((e.edge_analytic h L 0).mul (e.edge_analytic h L D))
    (mul_ne_zero (e.edge_ne h L 0) (e.edge_ne h L D))).differentiableAt.differentiableWithinAt


def sample (f : ℂ → ℂ) (v : ℂ) (j : ℕ) := f (2*e.u v j - I)

variable {L N K : ℕ} {f : ℂ → ℂ}

theorem tq_at (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).TQ f) (j : ℕ) :
    τ (e.u v j) * e.sample f v (j+1) =
      e.upper L v j * e.sample f v j + e.lower L v j * e.sample f v (j+2) := by
  have ht := hf (e.u v j)
  simp only [Q.openEnds,id_eq] at ht
  simp only [lower,lowerZ,upper,upperZ,Limit.s_zero,id_eq]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    eq_div_iff (e.pivot_ne hv j),mul_comm _ (2*e.u v j+I),← mul_assoc]
  simp only [sample,e.u_succ,BZ,Limit.s_zero,Limit.c_zero,show ∀ z : ℂ, 2*z+2*I + -I = 2*z+I by intros; ring,
    show ∀ z : ℂ, 2*z+2*I+2*I + -I = 2*z+3*I by intros; ring,
    show ∀ z : ℂ, 2*(z+I) = 2*z+2*I by intros; ring, neg_add,sub_eq_add_neg] at ht ⊢
  exact ht

theorem recurrence (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).TQ f)
    (hq : ∀ j ≤ K+1, e.sample f v j ≠ 0) :
    Recurrence (e.sample f v) (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v) K :=
  ⟨hq,fun j _ => e.lower_ne hv L j,fun j _ => e.tq_at hv hf j,fun j _ => e.balance hv L j⟩


variable {c : Fin (N+1) → ℂ}

theorem dense_samples (D : ℕ) (hf : ∀ z, AnalyticAt ℂ f z) (hn : f ≠ 0) :
    Dense {v : ℂ | ∀ j ≤ D+1, e.sample f v j ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨z,hz⟩ := hne
  have hs (j : Fin (D+2)) : ∀ᶠ v in 𝓝[≠] z, e.sample f v j ≠ 0 := by
    let g := fun v => e.sample f v j
    have hg : AnalyticOnNhd ℂ g Set.univ := by
      intro v _
      exact (hf _).comp (by unfold u; fun_prop : AnalyticAt ℂ (fun v => 2*e.u v j-I) v)
    by_contra h
    have hzero : g = 0 := hg.eq_of_frequently_eq (fun _ _ => analyticAt_const)
      (z₀:=z) (by simpa [g] using h)
    apply hn
    funext w
    have he := congrFun hzero ((w+I)/2 - (j.val:ℂ)*I)
    simp only [g,sample,u,sub_add_cancel,Pi.zero_apply] at he
    rwa [show 2*((w+I)/2) - I = w by ring] at he
  obtain ⟨v,hv,hvs⟩ := ((show ∀ᶠ v in 𝓝[≠] z, v ∈ U from
    (hU.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and (eventually_all.mpr hs)).exists
  exact ⟨v,hv,fun j hj => hvs ⟨j,by omega⟩⟩

theorem dense_open {U : Set ℂ} (ho : IsOpen U) (D : ℕ)
    (hq : (Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).RealSolution c) :
    Dense {v : U | ∀ j ≤ D+1,
      e.sample ((Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).eval c) v j ≠ 0} := by
  have ha (z : ℂ) : AnalyticAt ℂ ((Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).eval c) z := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1), ((w/2)^2)^j.val * c j) z
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := dense_iff_inter_open.mp (e.dense_samples D ha hq.1)
    _ (ho.isOpenMap_subtype_val W hw) (hW.image _)
  exact ⟨v,hv,hs⟩

theorem spec_eq {f : ℂ → ℂ} {D : ℕ} (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v j ≠ 0) (i m : ℕ) (hm : i+m ≤ D+1) :
    e.spec L τ v i m = F (e.sample f v) (e.edge L v) i (i+m) :=
  (e.recurrence hv hf hq).value_eq i m hm

#print axioms spec_analytic
#print axioms P_holomorphic
#print axioms recurrence
#print axioms dense_open
#print axioms spec_eq
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end

import XXZ.Paper93BGARecovery

/-! The reverse inclusion between the algebras of matrices in 2.4.
Large spectral arguments make the monic Q matrix invertible. The
identity theorem then deals with every zero of the scalar or matrix
denominator. No diagonalization or semisimplicity is used. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step60.Fusion Step61.Site Bethe
open Step61.Site.Fusion
variable {n : ℕ} {η : ℂ} {θ : FcSite n}

private theorem cancel (S : Subalgebra ℂ (FcMat n)) {A B : FcMat n}
    (hu : IsUnit B) (hb : B ∈ S) (ha : A*B ∈ S) : A ∈ S := by
  let f := LinearMap.mulRight ℂ (⟨B,hb⟩ : S)
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (hu.mul_right_cancel (congrArg Subtype.val e))
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective hi ⟨A*B,ha⟩
  have h : c.val = A := hu.mul_right_cancel (congrArg Subtype.val hc)
  exact h ▸ c.property

private theorem continue_mem (S : Subalgebra ℂ (FcMat n)) {F : ℂ → FcMat n}
    (h : AnalyticOnNhd ℂ F Set.univ) {a : ℂ} (he : ∀ᶠ u in 𝓝 a, F u ∈ S) :
    ∀ u, F u ∈ S := by
  let V := S.toSubmodule
  obtain ⟨g,hg⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let p := (V.subtype.comp g).toContinuousLinearMap
  have hp : AnalyticOnNhd ℂ (fun u => p (F u)) Set.univ :=
    fun u _ => (p.analyticAt _).comp (h u trivial)
  have hh : (fun u => p (F u)) =ᶠ[𝓝 a] F := by
    filter_upwards [he] with u hu
    exact congrArg V.subtype (LinearMap.congr_fun hg (⟨F u,hu⟩ : V))
  intro u
  have heq : p (F u) = F u := congrFun (hp.eq_of_eventuallyEq h hh) u
  exact heq ▸ (show p (F u) ∈ S from (g (F u)).property)

private theorem limit_Q (η : ℂ) (k : ℕ) (B : Fin k → FcMat n) :
    Tendsto (fun u : ℝ => rayScale η u ^ k • evaluate n k 1 B (s (u+η/2)))
      atTop (𝓝 1) := by
  induction k with
  | zero => simp [evaluate]
  | succ k ih =>
    have h := ((shift0 η).smul (ih (fun i => B i.succ))).add
      (((rayScale_zero η).pow (k+1)).smul (tendsto_const_nhds (x:=B 0)))
    rw [zero_pow (by omega : k+1 ≠ 0),zero_smul,add_zero,one_smul] at h
    apply h.congr'
    filter_upwards with u
    simp only [evaluate,smul_add,smul_smul,pow_succ]
    rw [mul_comm (rayScale η u * s _),mul_assoc]

private theorem evaluate_mem (S : Subalgebra ℂ (FcMat n)) (k : ℕ)
    (B : Fin k → FcMat n) (h : ∀ i, B i ∈ S) (y : ℂ) :
    evaluate n k 1 B y ∈ S := by
  induction k with
  | zero => simp [evaluate]
  | succ k ih =>
    exact S.add_mem (S.smul_mem (ih (fun j => B j.succ) (fun j => h j.succ)) y) (h 0)

private theorem evaluate_continuous (k : ℕ) (B : Fin k → FcMat n) :
    Continuous (evaluate n k 1 B) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (continuous_id.smul (ih (fun i => B i.succ))).add continuous_const

set_option maxHeartbeats 850000 in
theorem reverse {P : Formula n} (hP : UnscaledRead P) (he : Eligible P η θ) :
    ∀ u, inhomogeneousSectorTransfer (2*n) n η θ u ∈
      Algebra.adjoin ℂ (Set.range (recovered P (η,θ) ∘ Sum.inl)) := by
  let B : Fin n → FcMat n := recovered P (η,θ) ∘ Sum.inl
  let S := Algebra.adjoin ℂ (Set.range B)
  let T := inhomogeneousSectorTransfer (2*n) n η θ
  have hf : AnalyticOnNhd ℂ T Set.univ := fun _ _ =>
    fcTransfer_analyticAt n η (δ:=fun _ => θ) analyticAt_const (u:=id) analyticAt_id
  have hn : ∀ᶠ u : ℝ in atTop, normDen n η u ≠ 0 := by
    filter_upwards [eventually_gt_atTop (|η.re|+1)] with u hu
    apply mul_ne_zero _ (pow_ne_zero _ he.1)
    apply sinh_right
    simp only [two_mul,add_re,ofReal_re]
    linarith [neg_le_abs η.re,abs_nonneg η.re]
  have hu := (limit_Q η n B).eventually (show ∀ᶠ M : FcMat n in 𝓝 1, IsUnit M from Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨r,hr,hd⟩ := (hu.and hn).exists
  let c := rayScale η r ^ n
  have hc : Continuous (fun u => c • Qmat P u 1 η θ) :=
    (continuous_const (y:=c)).smul ((evaluate_continuous n B).comp (show Continuous (fun u => xi η u 1)
      by unfold xi shift s; fun_prop))
  have hi : IsUnit (c • Qmat P r 1 η θ) := by
    change IsUnit (c • evaluate n n 1 B (s (shift η r 1-η/2)))
    rw [show shift η r 1-η/2=(r:ℂ)+η/2 by simp [shift]; ring]
    exact hr
  have hD : Continuous (fun u : ℂ => normDen n η u) := by unfold normDen; fun_prop
  apply continue_mem S hf (a:=(r:ℂ))
  filter_upwards [hc.continuousAt.eventually (show ∀ᶠ M in 𝓝 (c • Qmat P r 1 η θ), IsUnit M from Units.isOpen.mem_nhds hi),
    hD.continuousAt.eventually_ne hd] with u hunit hden
  have hm (j : ℕ) : Qmat P u j η θ ∈ S :=
    evaluate_mem S n B (fun i => Algebra.subset_adjoin ⟨i,rfl⟩) _
  apply cancel S hunit (S.smul_mem (hm 1) c)
  rw [Matrix.mul_smul]
  apply S.smul_mem
  have hh := Step61.Site.Node.baxter hP he u
  have ha : normDen n η u • (T u * Qmat P u 1 η θ) ∈ S := by
    unfold T
    rw [hh]
    exact S.add_mem (S.smul_mem (hm 0) _) (S.smul_mem (hm 2) _)
  simpa only [inv_smul_smul₀ hden] using S.smul_mem ha (normDen n η u)⁻¹

theorem generated {P : Formula n} (hP : UnscaledRead P) (he : Eligible P η θ) :
    Algebra.adjoin ℂ (Set.range (inhomogeneousSectorTransfer (2*n) n η θ)) =
      Algebra.adjoin ℂ (Set.range (recovered P (η,θ))) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨u,rfl⟩
    exact Algebra.adjoin_mono (Set.range_comp_subset_range _ _) (reverse hP he u)
  rintro _ ⟨j,rfl⟩
  apply (P j).matrix_mem
  rintro (f|k|u)
  · exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  · exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  exact Algebra.subset_adjoin ⟨u,rfl⟩

end XXZ.Paper93B.GA

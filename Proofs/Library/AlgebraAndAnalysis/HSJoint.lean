import XXZ.Paper93BHSSpan
import XXZ.Paper93BHSStrip
import XXZ.Paper93BHNode

/-! Joint extension in the angle and the ordered sites. Every coefficient
belongs, as the angle varies, to a finite-dimensional space of entire
functions of the sites. A basis of this space reduces the question to
one-variable extensions, tested on a neighbourhood of the origin. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS
open Step33 Step37 Step37.FcWronskian Step61.Site Step65.Det Step65.Station

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → ℂ} {α : ℂ} {T : Set E}

private theorem punctured {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[≠] α, p w) :
    ∀ᶠ z in 𝓝 α, ∀ᶠ w in 𝓝[≠] z, p w := by
  filter_upwards [eventually_nhds_nhdsWithin.mpr hp] with z hz
  by_cases h : z = α
  · subst z; exact hp
  have h₀ : ({α} : Set ℂ)ᶜ ∈ 𝓝 z := eventually_ne_nhds h
  rw [nhdsWithin_eq_nhds.mpr h₀] at hz
  exact hz.filter_mono nhdsWithin_le_nhds

theorem joint_fill (hF : HasFiniteSpan F) (ha : ∀ z, AnalyticOnNhd ℂ (F z) Set.univ)
    (hT : T ∈ 𝓝 0)
    (ht : ∀ θ ∈ T, ∃ g : ℂ → ℂ, AnalyticAt ℂ g α ∧ (fun z => F z θ) =ᶠ[𝓝[≠] α] g)
    (θ : E) : AnalyticAt ℂ (fun p : ℂ × E => fill (fun w => F w p.2) p.1) (α,θ) := by
  obtain ⟨V,hV,hv⟩ := hF
  let W := Submodule.span ℂ (Set.range F)
  let : FiniteDimensional ℂ V := Module.Finite.of_fg hV
  have hw : W ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hw
  let y (z : ℂ) : W := ⟨F z,Submodule.subset_span (Set.mem_range_self z)⟩
  have hA (v : W) : AnalyticOnNhd ℂ v.val Set.univ := span_entire ha v.property
  let b := Module.finBasis ℂ W
  choose g hg he using fun i => coordinate hA y hT ht (b.coord i)
  let G (p : ℂ × E) := ∑ i, g i p.1 * (b i).val p.2
  have heq : ∀ᶠ w in 𝓝[≠] α, ∀ x, F w x = G (w,x) := by
    filter_upwards [eventually_all.mpr he] with w hw x
    have ha : (∑ i, g i w • b i) = y w := by
      have h (i) : g i w = b.repr (y w) i := (hw i).symm
      simp only [h,b.sum_repr]
    let ev : W →ₗ[ℂ] ℂ := (LinearMap.proj x).comp W.subtype
    have hb := congrArg ev ha
    rw [map_sum] at hb
    simp only [map_smul,smul_eq_mul] at hb
    exact hb.symm
  have hG : AnalyticAt ℂ G (α,θ) := by
    exact Finset.univ.analyticAt_fun_sum fun i _ =>
      ((hg i).comp (f:=Prod.fst) analyticAt_fst).mul
        (((hA (b i)) θ trivial).comp (f:=Prod.snd) analyticAt_snd)
  apply hG.congr
  have h₁ : ∀ᶠ z in 𝓝 α, ∀ x, G (z,x) = fill (fun w => F w x) z := by
    filter_upwards [punctured heq,eventually_all.mpr fun i => (hg i).eventually_analyticAt]
      with z hz h zθ
    have hc : ContinuousAt (fun w => G (w,zθ)) z := by
      exact (Finset.univ.analyticAt_fun_sum fun i _ =>
        (h i).mul (analyticAt_const (v:=(b i).val zθ))).continuousAt
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hz.mono fun _ h' => (h' zθ).symm)).limUnder_eq.symm
  have hf : Tendsto Prod.fst (𝓝 (α,θ)) (𝓝 α) := continuous_fst.continuousAt
  exact (hf.eventually h₁).mono fun p hp => hp p.2

variable {n m d : ℕ} {P : Formula n}

private theorem poly_nhds (n : ℕ) :
    {θ : FcSite n | ∀ i, ‖θ i‖ ≤ 1/8} ∈ 𝓝 (0 : FcSite n) := by
  filter_upwards [Metric.ball_mem_nhds (0 : FcSite n) (show (0:ℝ) < 1/8 by norm_num)]
    with θ hθ i
  rw [Metric.mem_ball,dist_zero_right] at hθ
  exact (norm_le_pi_norm θ i).trans hθ.le

private theorem matrix_joint {p : E} {M : E → FcMat n}
    (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) p) : AnalyticAt ℂ M p := by
  have hf : M = ∑ i, ∑ j, fun q => M q i j • Matrix.single i j (1 : ℂ) := by
    funext q
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

private theorem applied_sites_entry (q : FcExpr (Step61.Site.Symbol n))
    (s t : Word n) (z : ℂ) :
    AnalyticOnNhd ℂ (fun θ => applied q z θ s t) Set.univ := by
  intro θ _
  exact ((Matrix.entryLinearMap ℂ ℂ s t).toContinuousLinearMap.analyticAt _).comp
    (applied_sites q z θ trivial)

theorem joint_Q (hn : 0 < n) (hP : UnscaledRead P)
    (he : ∀ z, Pivots n z → ∀ θ, Eligible P z θ) (j : Fin n) :
    AnalyticOnNhd ℂ (fun p : ℂ × FcSite n => first P p.2 j p.1) Set.univ := by
  rintro ⟨α,θ⟩ _
  apply matrix_joint
  intro s t
  refine joint_fill (applied_span (P (.inl j)) s t)
    (applied_sites_entry _ _ _) (poly_nhds n) ?_ θ
  intro x hx
  refine ⟨fun z => first P x j z s t,?_,fill_germ (applied_entries (P (.inl j)) x s t α)⟩
  by_cases hi : α.re = 0
  · exact analytic_entry (first_axis hn hP hi hx j).1 s t
  exact fill_regular (analytic_entry ((he α (off_axis n hi) x).2 (.inl j)) s t)

theorem joint_scaled (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (j : Index n) (θ : FcSite n) :
    AnalyticAt ℂ (fun p : ℂ × FcSite n => H.extended P m p.2 j p.1)
      (Step60.Fusion.angle d m,θ) := by
  apply matrix_joint
  intro s t
  let F (z : ℂ) (x : FcSite n) := H.scaled P m x j z s t
  let c (z : ℂ) : ℂ := Sum.elim (fun _ => 1) (fun _ => Step61.Orbit.δ m z) j
  have hF : HasFiniteSpan F := by
    have hc : HasFiniteSpan (fun z (_ : FcSite n) => c z) := by
      simpa only [mul_one] using HasFiniteSpan.separated c (fun _ : FcSite n => 1)
    exact hc.mul (applied_span (P j) s t)
  have ha (z : ℂ) : AnalyticOnNhd ℂ (F z) Set.univ := fun x hx =>
    (analyticAt_const (v:=c z)).mul (applied_sites_entry (P j) s t z x hx)
  refine joint_fill hF ha (poly_nhds n) ?_ θ
  intro x hx
  exact ⟨_,(H.at_node hr hel hm hn hd h0 h1 hx j s t).1,
    fill_germ (H.scaled_meromorphic (P:=P) m x j s t _)⟩

end XXZ.Paper93B.HS
end

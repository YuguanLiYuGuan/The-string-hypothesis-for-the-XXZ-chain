import AFYCross
import AFYPhase
import AFYJensen

/-! Analytic conditions for excluding residual available mass at an end.
The bound on the product is needed on just one fixed regular interval per
radius. The interval can shrink with the radius, with no uniform rate of
convergence of the phase on these intervals. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter MeasureTheory Metric
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {S : ι → Set ℝ} {y : ℝ → ℝ}

/-- The numerator and denominator use the same local coordinate and the
same scale. The implication uses the punctured germ in the definition of
available positions. No regularity of the quotient at common zeros is imposed. -/
def EndEstimate (F : Filter ι) (N : ι → ℕ) (S : ι → Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ C D R : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < R ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (u v s σ : ℝ) (f : ℝ → ℝ) (Ψ : ι → ℂ → ℂ),
      u < v ∧ ContinuousOn f (Icc u v) ∧ (∀ x ∈ Icc u v, 0 < f x) ∧
      (σ = 1 ∨ σ = -1) ∧
      (∀ᶠ i in F, Pairs.Regular (Ψ i) u v s) ∧
      TendstoUniformlyOn (fun i (x : ℝ) => Har.DD (N i) (Ψ i) ((x:ℂ) - s * Complex.I))
        (fun x => -2 * σ * f x) F (Icc u v) ∧
      ∀ᶠ i in F, ∃ A B : ℂ → ℂ,
        AnalyticOnNhd ℂ A (closedBall 0 R) ∧ AnalyticOnNhd ℂ B (closedBall 0 R) ∧
        (∀ z ∈ closedBall (0:ℂ) R, ‖A z‖ ≤ Real.exp (C * N i)) ∧
        (∀ z ∈ closedBall (0:ℂ) R, ‖B z‖ ≤ Real.exp (C * N i)) ∧
        (∀ x ∈ S i, 0 < |y x| → |y x| ≤ δ → ∃ φ ψ : ℂ → ℂ,
           Avail ψ x ∧ Tendsto φ (𝓝[≠] (x:ℂ)) (𝓝 (y x : ℂ)) ∧
           ψ =ᶠ[𝓝[≠] (x:ℂ)] fun z => A (φ z) / B (φ z)) ∧
        ∀ x ∈ Icc u v, |y x| ≤ 2 * δ ∧
           Ψ i (x - s * Complex.I) = A (y x) / B (y x) ∧
           Real.exp (-(D * N i)) ≤ ‖A (y x) * B (y x)‖

/-- A single end contributes arbitrarily little. The omitted point y=0
may be a removable singularity or the coordinate convention for 1/0. -/
theorem EndEstimate.small (h : EndEstimate F N S y)
    (hi : Function.Injective y) (hn : Tendsto (fun i => (N i : ℝ)) F atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in F,
      {x ∈ S i | |y x| ≤ δ}.Finite ∧
      ({x ∈ S i | |y x| ≤ δ}.ncard : ℝ) / N i ≤ ε := by
  obtain ⟨C,D,R,hC,hD,hR,hc⟩ := h
  obtain ⟨r,hr,hj⟩ := endpoint_count (show 0 ≤ 2*C+1 by positivity) hD hR (half_pos hε)
  filter_upwards [hc, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr),
    nhdsWithin_le_nhds (Iio_mem_nhds hR)] with δ he hδ hδr hδR
  obtain ⟨u,v,s,σ,f,Ψ,huv,hf,hp,hσ,hreg,hd,hab⟩ := he
  filter_upwards [imaginary_value huv hf hp hn hσ hreg hd, hab,
    hn.eventually (eventually_gt_atTop (0:ℝ)), hn.eventually (eventually_ge_atTop (2/ε))] with i hv hdata hpos hlarge
  change 0 < (N i : ℝ) at hpos
  change 2/ε ≤ (N i : ℝ) at hlarge
  have hn' : 0 < N i := by exact_mod_cast hpos
  obtain ⟨a,ha,he⟩ := hv
  obtain ⟨A,B,hA,hB,ha',hb',hz,hv⟩ := hdata
  obtain ⟨hay,hval,hl⟩ := hv a ha
  rw [hval] at he
  have hl' : Real.exp (-(D * N i)) ≤ ‖crossPhase A B (y a)‖ := by
    rw [cross_peak A B _ he]
    linarith [norm_nonneg (A (y a) * B (y a))]
  let U := {x ∈ S i | |y x| ≤ δ ∧ 0 < |y x|}
  have inj : InjOn (fun x => (y x : ℂ)) U :=
    fun _ _ _ _ hxy => hi (Complex.ofReal_injective hxy)
  have zero : ∀ x ∈ U, ‖(y x : ℂ)‖ ≤ δ ∧ crossPhase A B (y x) = 0 := by
    rintro x ⟨hx,h₁,h₂⟩
    have hxs : ‖(y x : ℂ)‖ ≤ δ := by simpa using h₁
    have hxR : (y x : ℂ) ∈ closedBall (0:ℂ) R := by
      rw [mem_closedBall,dist_zero_right]
      exact hxs.trans (le_of_lt hδR)
    obtain ⟨φ,ψ,h₃,h₄,h₅⟩ := hz x hx h₂ h₁
    exact ⟨hxs,cross_zero h₃ h₄ h₅ (hA _ hxR).continuousAt (hB _ hxR).continuousAt⟩
  obtain ⟨hfin,hbound⟩ := hj δ hδ (le_of_lt hδr) (N i) hn' (crossPhase A B) (y a)
    (by simpa using hay) (cross_analytic hA hB) (cross_upper hn' ha' hb') hl' U _ inj zero
  let Z := {x | y x = 0}
  have hsub : Z.Subsingleton := fun _ hx _ hy => hi (Eq.trans hx (Eq.symm hy))
  have hun := hfin.union hsub.finite
  have hs : {x ∈ S i | |y x| ≤ δ} ⊆ U ∪ Z := by
    rintro x ⟨hx,hx'⟩
    rcases eq_or_ne (y x) 0 with e|e
    · exact Or.inr e
    · exact Or.inl ⟨hx,hx',abs_pos.mpr e⟩
  have hsub1 : Z.ncard ≤ 1 := (Set.ncard_le_one hsub.finite).mpr fun _ ha _ hb => hsub ha hb
  have hb := (ncard_le_ncard hs hun).trans ((ncard_union_le U Z).trans
    (Nat.add_le_add_left hsub1 _))
  refine ⟨hun.subset hs, ?_⟩
  have hx : 1 / (N i : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith [(div_le_iff₀ hε).mp hlarge]
  apply le_trans (b := ((U.ncard:ℝ)+1) / N i)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hpos.le
  rw [add_div]
  linarith

#print axioms EndEstimate.small
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end

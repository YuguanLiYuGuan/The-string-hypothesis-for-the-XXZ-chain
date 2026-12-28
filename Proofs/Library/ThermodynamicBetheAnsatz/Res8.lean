import AnnalsGibbs.ClaudeTBARes7

/-!
# (5.19) in the norm of the state, from the estimates of Sections 3.2 and 5.3

Let e be the ends of a chain at α = p/s, and let ψ_a be an orthonormal basis of common eigenvectors of the operators of
Section 5.3 on one sector.  For a state ρ that is diagonal in this basis, ‖X‖_ρ = ‖ρ^{1/2}Xρ^{1/2}‖₁ is the mean of the
absolute eigenvalues of X.  The module derives (5.19),

  ‖𝐍_*/(rL) - [mμ_0 + μ_s - (1+m)j/2 + U]‖_ρ → 0,

from the estimates of the paper (11_resonance.tex:172-187): ‖𝐂/h_0‖_ρ → 0 with 𝐂/h_0 bounded in norm (Proposition 3.2 at the last
level), ‖𝐔/(rL) - U‖_ρ → 0 with 𝐔/(rL) bounded in norm (after (3.14)), and (5.18).

* `mean_deriv`: Cauchy's estimate in the mean; it gives the estimate for the derivative of 𝐂/h_0.
* `mean_nav`: (5.19) for the eigenvalues, in the mean at one point.
* `EigChain`: the eigenbasis of Lemma 5.4 and the state, for one value of the boundary parameter.
* `First`: (5.18) in the norm of the state.
* `MeanChain`: these data with the estimates of Section 3.2.
* `EigChain.norm_iff`: the norm of the state is the mean of the absolute eigenvalues.
* `MeanChain.nav`: (5.19) in the norm of the state.
* `ResIn.of_mean`: at a resonant value of the boundary parameter, the inputs of `ResIn` follow from the estimates of `MeanChain`
  at the neighbouring values.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg Lim Inv Har

/-! ### Convergence in the mean -/

section Mean
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {𝔉 : Filter ℕ} {P : ∀ L, Measure (Ω L)} {c g g' : ∀ L, Ω L → ℂ}

/-- E_L|g_L| → 0 along the filter 𝔉 of lengths. -/
def Mean0 (𝔉 : Filter ℕ) (P : ∀ L, Measure (Ω L)) (g : ∀ L, Ω L → ℂ) : Prop :=
  Tendsto (fun L => ∫⁻ a, ‖g L a‖ₑ ∂P L) 𝔉 (𝓝 0)

/-- For large L the numbers g_L(a) are bounded uniformly in a and L. -/
def UBdd (𝔉 : Filter ℕ) (g : ∀ L, Ω L → ℂ) : Prop := ∃ K : ℝ, ∀ᶠ L in 𝔉, ∀ a, ‖g L a‖ ≤ K

theorem Mean0.congr (h : Mean0 𝔉 P g) (h1 : ∀ᶠ L in 𝔉, ∀ a, g' L a = g L a) : Mean0 𝔉 P g' :=
  Tendsto.congr' (h1.mono fun L hL => by simp only [hL]) h

theorem Mean0.add [∀ L, DiscreteMeasurableSpace (Ω L)] (h : Mean0 𝔉 P g) (h' : Mean0 𝔉 P g') :
    Mean0 𝔉 P fun L a => g L a + g' L a := by
  have h1 := Tendsto.add h h'
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L => ?_
  beta_reduce
  rw [← lintegral_add_left .of_discrete]
  exact lintegral_mono fun a => eNorm_add_le _ _

theorem Mean0.bmul (h : Mean0 𝔉 P g) (hc : UBdd 𝔉 c) : Mean0 𝔉 P fun L a => c L a * g L a := by
  obtain ⟨K, hK⟩ := hc
  have h1 := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := K)))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hK] with L hL
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [eNorm_mul]
  gcongr
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hL a)

theorem Mean0.of_const [∀ L, IsProbabilityMeasure (P L)] {c : ℕ → ℂ} (hc : Tendsto c 𝔉 (𝓝 0)) :
    Mean0 𝔉 P fun L _ => c L := by
  have h1 := hc.eNorm
  rw [eNorm_zero] at h1
  refine h1.congr fun L => ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem UBdd.mul (h : UBdd 𝔉 g) (h' : UBdd 𝔉 g') : UBdd 𝔉 fun L a => g L a * g' L a := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨K', hK'⟩ := h'
  refine ⟨K * K', (hK.and hK').mono fun L hL a => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hL.1 a) (hL.2 a) (norm_nonneg _) ((norm_nonneg _).trans (hL.1 a))

theorem UBdd.add (h : UBdd 𝔉 g) (h' : UBdd 𝔉 g') : UBdd 𝔉 fun L a => g L a + g' L a := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨K', hK'⟩ := h'
  exact ⟨K + K', (hK.and hK').mono fun L hL a => (norm_add_le _ _).trans (add_le_add (hL.1 a) (hL.2 a))⟩

theorem UBdd.of_tendsto {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c 𝔉 (𝓝 c₀)) : UBdd (Ω := Ω) 𝔉 fun L _ => c L :=
  ⟨‖c₀‖ + 1, (hc.norm.eventually_lt_const (lt_add_one _)).mono fun _ hL _ => hL.le⟩

theorem UBdd.const (c₀ : ℂ) : UBdd (Ω := Ω) 𝔉 fun _ _ => c₀ := ⟨‖c₀‖, Eventually.of_forall fun _ _ => le_rfl⟩

theorem UBdd.congr (h : UBdd 𝔉 g) (h1 : ∀ᶠ L in 𝔉, ∀ a, g' L a = g L a) : UBdd 𝔉 g' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, (hK.and h1).mono fun L hL a => by rw [hL.2 a]; exact hL.1 a⟩

end Mean

/-! ### The identities for one eigenvector -/

section One
variable {s : ℕ} {η₀ ω w : ℂ} {Q : ℂ → ℂ} {q : ℂ → ℂ → ℂ} {e : Ends} {L : ℕ} {p : ℤ}

/-- (5.16) for one eigenvector at a point where no factor of the Baxter polynomial vanishes. -/
theorem Line.ident (l : Line s η₀ Q ω q) (hs : 1 ≤ s) (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w)
    (h0 : NV s η₀ q w) :
    psE e s η₀ L q w * (M1 e s η₀ L ω q w - ((1 + mult e s p η₀ L w) * logDeriv (hK e s η₀ L 0 0) w / 2 +
        lamE s (hK e s η₀ L) w) - ω / hK e s η₀ L 0 0 w * deriv (FK s η₀ q (hK e s η₀ L) 1 s 0) w) +
      usE e s η₀ L q w * (1 + ω / hK e s η₀ L 0 0 w * FK s η₀ q (hK e s η₀ L) 1 s 0 w) =
    (1 - mult e s p η₀ L w) * psE e s η₀ L q w * logDeriv Q (w - η₀) := by
  have h2 := N_star_sum (l.branch (e := e) (L := L) hs hp h h0) h0
  have h3 : logDeriv (q 0) w = logDeriv Q (w - η₀) := by
    have h4 : q 0 = fun v => Q (v - η₀) := funext l.zero
    rw [logDeriv_apply, logDeriv_apply, h4, deriv_comp_sub_const]
  rw [h3] at h2
  unfold Nst at h2
  simp only [smul_eq_mul, mul_one] at h2
  exact h2

/-- (3.11): p_s = (1 + ω_* C_*/h_0)(1 + ω_* C_*/h_s) with h_s = m h_0. -/
theorem Line.ps_eq (l : Line s η₀ Q ω q) (hs : 1 ≤ s) (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w)
    (h0 : NV s η₀ q w) : psE e s η₀ L q w - 1 =
      ω * (FK s η₀ q (hK e s η₀ L) 1 s 0 w / hK e s η₀ L 0 0 w) +
        (mult e s p η₀ L w)⁻¹ * (ω * (FK s η₀ q (hK e s η₀ L) 1 s 0 w / hK e s η₀ L 0 0 w)) +
        (mult e s p η₀ L w)⁻¹ * (ω * (FK s η₀ q (hK e s η₀ L) 1 s 0 w / hK e s η₀ L 0 0 w)) *
          (ω * (FK s η₀ q (hK e s η₀ L) 1 s 0 w / hK e s η₀ L 0 0 w)) := by
  have b := l.branch (e := e) (L := L) hs hp h h0
  have g := fun i j (hj : j ≤ s+1) => isF_FK (i := i) b hj fun l hl => h0 l ((Finset.mem_Icc.1 hl).2.trans hj)
  have h2 := b.pS_eq (mult_ne e p h L) (g 0 s (by omega)) (g 1 (s+1) le_rfl) (g 1 s (by omega)) (g 0 (s+1) le_rfl)
  have h3 := b.h_ne
  have h5 := mult_ne (s := s) e p h L
  unfold psE
  rw [h2, b.h_s]
  field_simp
  ring

/-- The factors do not vanish near a point where they do not vanish. -/
theorem Line.NV_nhds (l : Line s η₀ Q ω q) (h0 : NV s η₀ q w) : ∀ᶠ v in 𝓝 w, NV s η₀ q v := by
  have c1 : ∀ v, ContinuousAt (q 0) v := fun v =>
    ContinuousAt.comp (g := fun x : ℂ × ℂ => q x.1 x.2) (f := fun u : ℂ => ((0:ℂ), u)) (l.hol v).continuousAt
      (by fun_prop : Continuous fun u : ℂ => ((0:ℂ), u)).continuousAt
  have c2 : ∀ k ∈ Finset.range (s+2), ∀ᶠ v in 𝓝 w, q 0 (v + 2*k*η₀) ≠ 0 := fun k hk =>
    (ContinuousAt.comp (f := fun v : ℂ => v + 2*k*η₀) (c1 _)
      (by fun_prop : Continuous fun v : ℂ => v + 2*k*η₀).continuousAt).eventually_ne
      (h0 k (by have := Finset.mem_range.1 hk; omega))
  filter_upwards [(Finset.eventually_all _).2 c2] with v h1 j hj
  exact h1 j (Finset.mem_range.2 (by omega))

/-- C'/h = (C/h)' + J_h C/h (11_resonance.tex:181-182). -/
theorem Line.dC_eq (l : Line s η₀ Q ω q) (hs : 1 ≤ s) (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w)
    (h0 : NV s η₀ q w) : ω / hK e s η₀ L 0 0 w * deriv (FK s η₀ q (hK e s η₀ L) 1 s 0) w =
      ω * deriv (fun v => FK s η₀ q (hK e s η₀ L) 1 s 0 v / hK e s η₀ L 0 0 v) w +
        logDeriv (hK e s η₀ L 0 0) w * (ω * (FK s η₀ q (hK e s η₀ L) 1 s 0 w / hK e s η₀ L 0 0 w)) := by
  have b := l.branch (e := e) (L := L) hs hp h h0
  have a := (isF_FK (i := 1) (j := s) b (by omega) fun k hk => h0 k ((Finset.mem_Icc.1 hk).2.trans (by omega))).1
  have c : ∀ {G : ℂ → ℂ → ℂ}, AnalyticAt ℂ (fun x : ℂ × ℂ => G x.1 x.2) (0, w) → DifferentiableAt ℂ (G 0) w := fun hG =>
    DifferentiableAt.comp (f := fun v : ℂ => ((0:ℂ), v)) w hG.differentiableAt (by fun_prop)
  have h3 := b.h_ne
  rw [deriv_fun_div (c a) (c (hK_an e h L 0)) h3, logDeriv_apply]
  field_simp
  ring

end One

/-! ### (5.19) in the mean -/

section Chain
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {s : ℕ} {p : ℤ} {α : ℝ} {e : Ends} {k : ℕ}
  {ω : ℕ → ℂ} {Q : ∀ L, Ω L → ℂ → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {U μ₀ μ₁ : ℂ → ℂ}

/-- **(5.19) for the eigenvalues, in the mean** (11_resonance.tex:172-187), along the lengths of parity k at a point w where no
factor of the Baxter polynomials vanishes. -/
theorem mean_nav [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (P L)] (hs : 1 ≤ s) (hα : (s:ℝ) * α = p)
    {w : ℂ} (reg : Reg (eta0 α) w) (hl : ∀ L, L % 2 = k → ∀ a, Line s (eta0 α) (Q L a) (ω L) (q L a))
    (h0 : ∀ L, L % 2 = k → ∀ a, NV s (eta0 α) (q L a) w)
    (small : Mean0 (Par k) P fun L a => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 w / hK e s (eta0 α) L 0 0 w)
    (small' : Mean0 (Par k) P fun L a =>
      deriv (fun v => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 v / hK e s (eta0 α) L 0 0 v) w)
    (split : Mean0 (Par k) P fun L a => usE e s (eta0 α) L (q L a) w / ((e.r*L : ℕ) : ℂ) - U w)
    (bdd : UBdd (Par k) fun L a => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 w / hK e s (eta0 α) L 0 0 w)
    (bdd' : UBdd (Par k) fun L a => usE e s (eta0 α) L (q L a) w / ((e.r*L : ℕ) : ℂ))
    (first : Mean0 (Par k) P fun L a => M1 e s (eta0 α) L (ω L) (q L a) w / ((e.r*L : ℕ) : ℂ) -
      (mult e s p (eta0 α) L w * μ₀ w + μ₁ w)) :
    Mean0 (Par k) P fun L a => ((e.r*L : ℕ) : ℂ)⁻¹ *
        ((1 - mult e s p (eta0 α) L w) * (psE e s (eta0 α) L (q L a) w * logDeriv (Q L a) (w - eta0 α))) -
      (mult e s p (eta0 α) L w * μ₀ w + μ₁ w - (1 + mult e s p (eta0 α) L w) / 2 * jW w + U w) := by
  have hp := eta0_per hα
  have hP := Par_mem k
  set m := mult e s p (eta0 α) k w with hm
  have hmL : ∀ L, L % 2 = k → mult e s p (eta0 α) L w = m := fun L hL => by rw [mult_mod, hL]
  let c : ∀ L, Ω L → ℂ := fun L a =>
    ω L * (FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 w / hK e s (eta0 α) L 0 0 w)
  let J : ℕ → ℂ := fun L => logDeriv (hK e s (eta0 α) L 0 0) w / ((e.r*L : ℕ) : ℂ)
  have hr : Tendsto (fun L => ((e.r*L : ℕ) : ℂ)⁻¹) (Par k) (𝓝 0) := by
    have h1 : Tendsto (fun L => ((e.r*L : ℕ) : ℝ)) (Par k) atTop :=
      tendsto_natCast_atTop_atTop.comp (e.tendsto_rL.mono_left (Par_le k))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp h1)
    rw [Complex.ofReal_zero] at h2
    exact h2.congr fun L => by simp
  have hJ : Tendsto J (Par k) (𝓝 (jW w)) := by
    have h1 := (hr.const_mul (logDeriv (e.c₀ Complex.sinh Complex.cosh (eta0 α) 0) w)).add_const (jW w)
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (e.tendsto_rL.mono_left (Par_le k))
    filter_upwards [h2.eventually_gt_atTop 0] with L hL
    have h3 : ((e.r*L : ℕ) : ℂ) ≠ 0 := by
      have h4 : ((e.r*L : ℕ) : ℝ) ≠ 0 := ne_of_gt hL
      exact_mod_cast h4
    simp only [J]
    rw [Jh_eq e reg]
    field_simp
  have hlam : Tendsto (fun L => lamE s (hK e s (eta0 α) L) w * ((e.r*L : ℕ) : ℂ)⁻¹) (Par k) (𝓝 0) := by
    have h1 := hr.const_mul (lamB e s (eta0 α) w)
    rw [mul_zero] at h1
    exact h1.congr fun L => by rw [lam_eq e hs hp reg]
  have hω : ∀ L, L % 2 = k → ∀ a, ‖ω L‖ = 1 := fun L hL a => (hl L hL a).ω_norm
  have bω : UBdd (Par k) fun L (_ : Ω L) => ω L := ⟨1, mem_of_superset hP fun L hL a => (hω L hL a).le⟩
  have mc : Mean0 (Par k) P c := small.bmul bω
  have bc : UBdd (Par k) c := bω.mul bdd
  have bm : UBdd (Ω := Ω) (Par k) fun _ _ => m⁻¹ := UBdd.const _
  have mp : Mean0 (Par k) P fun L a => psE e s (eta0 α) L (q L a) w - 1 :=
    ((mc.add (mc.bmul bm)).add (mc.bmul (bm.mul bc))).congr (mem_of_superset hP fun L hL a => by
      have h1 := (hl L hL a).ps_eq (e := e) (L := L) hs hp reg (h0 L hL a)
      rw [hmL L hL] at h1; exact h1)
  have bp : UBdd (Par k) fun L a => psE e s (eta0 α) L (q L a) w := by
    refine ((UBdd.const 1).add ((bc.add (bm.mul bc)).add ((bm.mul bc).mul bc))).congr (mem_of_superset hP fun L hL a => ?_)
    have h1 := (hl L hL a).ps_eq (e := e) (L := L) hs hp reg (h0 L hL a)
    rw [hmL L hL] at h1
    linear_combination h1
  have md : Mean0 (Par k) P fun L (_ : Ω L) =>
      (1 + m) / 2 * (J L - jW w) + lamE s (hK e s (eta0 α) L) w * ((e.r*L : ℕ) : ℂ)⁻¹ := by
    refine Mean0.of_const ?_
    have h1 := ((hJ.sub_const (jW w)).const_mul ((1+m)/2)).add hlam
    rwa [sub_self, mul_zero, zero_add] at h1
  have mC : Mean0 (Par k) P fun L a => (ω L * ((e.r*L : ℕ) : ℂ)⁻¹) *
      deriv (fun v => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 v / hK e s (eta0 α) L 0 0 v) w + J L * c L a :=
    (small'.bmul (bω.mul (UBdd.of_tendsto hr))).add (mc.bmul (UBdd.of_tendsto hJ))
  refine ((((first.bmul bp).add (mp.bmul (UBdd.const (m * μ₀ w + μ₁ w - (1+m)/2 * jW w)))).add
    (((md.add mC).bmul bp).bmul (UBdd.const (-1)))).add (split.add (mc.bmul bdd'))).congr
    (mem_of_superset hP fun L hL a => ?_)
  have h1 := (hl L hL a).ident (e := e) (L := L) hs hp reg (h0 L hL a)
  rw [(hl L hL a).dC_eq (e := e) (L := L) hs hp reg (h0 L hL a)] at h1
  rw [hmL L hL] at h1 ⊢
  simp only [J, c]
  linear_combination (-((e.r*L : ℕ) : ℂ)⁻¹) * h1

end Chain

/-! ### Cauchy's estimate in the mean -/

/-- The map x ↦ x₁ + i(π+x₂) carries null sets to null sets. -/
theorem ae_of_wp {R : ℂ → Prop} (h : ∀ᵐ x : ℝ × ℝ, R (wp x)) : ∀ᵐ v : ℂ, R v := by
  have h1 : MeasurePreserving (fun v : ℂ => Complex.measurableEquivRealProd (v + -(π * Complex.I))) volume volume :=
    Complex.volume_preserving_equiv_real_prod.comp (measurePreserving_add_right volume _)
  filter_upwards [h1.quasiMeasurePreserving.ae h] with v hv
  have h2 : wp (Complex.measurableEquivRealProd (v + -(π * Complex.I))) = v :=
    Complex.ext (by rw [wp_re]; simp [Complex.measurableEquivRealProd]) (by rw [wp_im]; simp [Complex.measurableEquivRealProd])
  rwa [h2] at hv

section Cauchy
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, Fintype (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {𝔉 : Filter ℕ}
  {P : ∀ L, Measure (Ω L)}

/-- Cauchy's estimate with the area mean: r·πr²|g'(w)| ≤ ∫_{|v-w|≤2r} |g|. -/
theorem deriv_area {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : closedBall w (2*r) ⊆ U) :
    ‖deriv g w‖ₑ ≤ (ENNReal.ofReal (r * (π * r^2)))⁻¹ * ∫⁻ v in closedBall w (2*r), ‖g v‖ₑ := by
  have hK : IsCompact (closedBall w (2*r)) := isCompact_closedBall _ _
  set I := ∫⁻ v in closedBall w (2*r), ‖g v‖ₑ with hI
  have hfin : I ≠ ⊤ := by
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hw)
    refine ne_of_lt ((setLIntegral_mono' measurableSet_closedBall fun v hv => ?_ : I ≤ ∫⁻ _ in closedBall w (2*r),
      ENNReal.ofReal c).trans_lt ?_)
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc v hv)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have ha : 0 < π * r^2 := by positivity
  have h1 : ∀ v ∈ sphere w r, ‖g v‖ ≤ I.toReal / (π * r^2) := fun v hv => by
    have h2 : closedBall v r ⊆ closedBall w (2*r) := closedBall_subset_closedBall' (by rw [mem_sphere.1 hv]; linarith)
    have h3 := (submean hU hg hr (h2.trans hw)).trans (lintegral_mono_set h2)
    have h4 := ENNReal.toReal_mono hfin h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, toReal_eNorm] at h4
    rw [le_div_iff₀ ha]; linarith
  have h5 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) hr
    ((hg.mono ((closedBall_subset_closedBall (by linarith)).trans hw)).diffContOnCl_ball Subset.rfl) h1
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h5.trans_eq ?_)
  field_simp

/-- If holomorphic functions are bounded on compact sets, uniformly in the sample and the length, and tend to zero in the mean
almost everywhere, then their derivatives tend to zero in the mean everywhere. -/
theorem mean_deriv [∀ L, IsProbabilityMeasure (P L)] [𝔉.IsCountablyGenerated] {U : Set ℂ} (hU : IsOpen U)
    {f : ∀ L, Ω L → ℂ → ℂ} (hf : ∀ᶠ L in 𝔉, ∀ a, DifferentiableOn ℂ (f L a) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ c : ℝ, ∀ᶠ L in 𝔉, ∀ a, ∀ v ∈ K, ‖f L a v‖ ≤ c)
    (h0 : ∀ᵐ v : ℂ, v ∈ U → Mean0 𝔉 P fun L a => f L a v) {w : ℂ} (hw : w ∈ U) :
    Mean0 𝔉 P fun L a => deriv (f L a) w := by
  obtain ⟨r', hr', hrU⟩ := Metric.isOpen_iff.1 hU w hw
  set r := r' / 4 with hr
  have r0 : 0 < r := by positivity
  set B := closedBall w (2*r) with hB
  have hBU : B ⊆ U := (closedBall_subset_ball (by rw [hr]; linarith)).trans hrU
  have hBc : IsCompact B := isCompact_closedBall _ _
  obtain ⟨c, hc⟩ := hb B hBU hBc
  classical
  let g : ∀ L, Ω L → ℂ → ℂ := fun L a => B.piecewise (f L a) 0
  have hg : ∀ L a, ∀ v ∈ B, g L a v = f L a v := fun L a v hv => piecewise_eq_of_mem B (f L a) 0 hv
  have mg : ∀ᶠ L in 𝔉, ∀ a, Measurable (g L a) := hf.mono fun L hL a =>
    ((hL a).continuousOn.mono hBU).measurable_piecewise continuousOn_const measurableSet_closedBall
  have h1 : Tendsto (fun L => ∫⁻ v in B, ∫⁻ a, ‖g L a v‖ₑ ∂P L) 𝔉 (𝓝 (∫⁻ _ in B, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal c) ?_ ?_ ?_ ?_
    · filter_upwards [mg] with L hL
      simp only [lintegral_fintype]
      exact Finset.measurable_fun_sum _ fun a _ => (hL a).eNorm.mul_const (P L {a})
    · filter_upwards [hc] with L hL
      refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun v hv => ?_)
      refine (lintegral_mono fun a => (?_ : ‖g L a v‖ₑ ≤ ENNReal.ofReal c)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      rw [← ofReal_norm, hg L a v hv]; exact ENNReal.ofReal_le_ofReal (hL a v hv)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBc.measure_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_closedBall).2 ?_
      filter_upwards [h0] with v hv h2
      exact (hv (hBU h2)).congr (Eventually.of_forall fun L a => hg L a v h2)
  rw [lintegral_zero] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (r * (π * r^2)))⁻¹) h1
    (Or.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hf, mg] with L hL mL
  calc ∫⁻ a, ‖deriv (f L a) w‖ₑ ∂P L ≤ ∫⁻ a, ((ENNReal.ofReal (r * (π * r^2)))⁻¹ * ∫⁻ v in B, ‖g L a v‖ₑ) ∂P L :=
        lintegral_mono fun a => (deriv_area hU (hL a) r0 hBU).trans_eq (by
          congr 1
          exact setLIntegral_congr_fun measurableSet_closedBall fun v hv => by rw [hg L a v hv])
    _ = (ENNReal.ofReal (r * (π * r^2)))⁻¹ * ∫⁻ a, (∫⁻ v in B, ‖g L a v‖ₑ) ∂P L := lintegral_const_mul _ .of_discrete
    _ = _ := by
      congr 1
      simp only [lintegral_fintype]
      rw [lintegral_finsetSum _ fun a _ => (mL a).eNorm.mul_const (P L {a})]
      exact Finset.sum_congr rfl fun a _ => (lintegral_mul_const _ (mL a).eNorm).symm

end Cauchy

/-! ### (5.19) in the norm of the state -/

/-- A nonzero entire function has countably many zeros. -/
theorem zeros_countable {Q : ℂ → ℂ} (h : Differentiable ℂ Q) (h0 : Q ≠ 0) : {v | Q v = 0}.Countable := by
  have h1 : AnalyticOnNhd ℂ Q univ := fun v _ => h.analyticAt v
  rcases h1.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h2 | h2
  · exact absurd (funext fun v => h2 (mem_univ v)) h0
  · have h3 : IsDiscrete ({v | Q v = 0} ∩ univ) := isDiscrete_of_codiscreteWithin (mem_of_superset h2 fun v hv => hv)
    rw [inter_univ] at h3
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete h3

section Norm
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, Fintype (Ω L)] {V : ℕ → Type*} [∀ L, NormedAddCommGroup (V L)]
  [∀ L, InnerProductSpace ℂ (V L)] [∀ L, CompleteSpace (V L)]

/-- The eigenbasis of Lemma 5.4 and the state, for the chains with the ends e at α and the lengths L of parity k.  V_L is the
sector of the chain of length L, and ρ_L is the normalized sector state.

`op`, `nz`, `orth`: the operators 𝐀 = 𝐅_{0s}, 𝐁_* = 𝐅_{1,s+1}, 𝐂 = 𝐅_{1s}, 𝐃 = 𝐅_{0,s+1} with the eigenvectors ψ_a(κ) and nonzero
Baxter polynomials Q_a; the vectors ψ_a at κ = 0 are orthonormal.
`state`: ρ_L is diagonal in this basis, and P_L is its distribution on the basis. -/
structure EigChain (s : ℕ) (α : ℝ) (e : Ends) (k : ℕ) (P : ∀ L, Measure (Ω L)) (ρ : ∀ L, V L →L[ℂ] V L) (ω : ℕ → ℂ)
    (A B C D : ∀ L, ℂ → ℂ → V L →L[ℂ] V L) (ψ : ∀ L, Ω L → ℂ → V L) (Q : ∀ L, Ω L → ℂ → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ) :
    Prop where
  op : ∀ L, L % 2 = k → OpChain s (eta0 α) e L (ω L) (A L) (B L) (C L) (D L) (ψ L) (Q L) (q L)
  nz : ∀ L, L % 2 = k → ∀ a, Q L a ≠ 0
  orth : ∀ L, L % 2 = k → Orthonormal ℂ fun a => ψ L a 0
  state : ∀ L, L % 2 = k → ∀ a, ρ L (ψ L a 0) = (((P L {a}).toReal : ℝ) : ℂ) • ψ L a 0

/-- (5.18) in the norm of the sector state: ‖𝐌_1'/(rL) - (mμ_0+μ_s)‖_ρ → 0 at almost every w = x + i(π+y), |y| < π/s, x ≠ 0, along
the lengths of parity k, with 𝐌_1' = [κ]𝐌_κ of (5.14) and the multiplier m of (2.4). -/
def First (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (k : ℕ) (ρ : ∀ L, V L →L[ℂ] V L) (ω : ℕ → ℂ) (C D : ∀ L, ℂ → ℂ → V L →L[ℂ] V L)
    (μ₀ μ₁ : ℂ → ℂ) : Prop :=
  ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => wN (ρ L) ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ •
      deriv (MK (ω L) (hK e s (eta0 α) L 0) (C L) (D L) (wp x)) 0 -
    (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x)) • 1)) (Par k) (𝓝 0)

/-- The estimates of Sections 3.2 and 5.3 for the chains with the ends e at α = p/s and the lengths L of parity k, with
‖X‖_ρ = ‖ρ^{1/2}Xρ^{1/2}‖₁ as in (3.6).

`small`: Proposition 3.2 at the last level, ‖𝐂/h_0‖_ρ → 0, and the operators 𝐂/h_0 are bounded in norm, uniformly on compact
subsets of |y| < π/s, x ≠ 0 (11_resonance.tex:179-181).
`split`: after (3.14), ‖𝐔/(rL) - U‖_ρ → 0 with 𝐔 = 𝐁_* ∂_w𝐀/(h_0h_s), and the operators 𝐔/(rL) are bounded in norm
(11_resonance.tex:174-178).
`first`: (5.18).
The convergence is required at almost every w = x + i(π+y), |y| < π/s, x ≠ 0. -/
structure MeanChain (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (k : ℕ) (P : ∀ L, Measure (Ω L)) (ρ : ∀ L, V L →L[ℂ] V L) (ω : ℕ → ℂ)
    (A B C D : ∀ L, ℂ → ℂ → V L →L[ℂ] V L) (ψ : ∀ L, Ω L → ℂ → V L) (Q : ∀ L, Ω L → ℂ → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ)
    (U μ₀ μ₁ : ℂ → ℂ) : Prop extends EigChain s α e k P ρ ω A B C D ψ Q q where
  small : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s →
    Tendsto (fun L => wN (ρ L) ((hK e s (eta0 α) L 0 0 (wp x))⁻¹ • C L 0 (wp x))) (Par k) (𝓝 0)
  smallB : ∀ K ⊆ Str s, IsCompact K → ∃ c : ℝ, ∀ᶠ L in Par k, ∀ w ∈ K, ‖(hK e s (eta0 α) L 0 0 w)⁻¹ • C L 0 w‖ ≤ c
  split : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => wN (ρ L) ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ •
    uS s (hK e s (eta0 α) L) (A L) (B L) (wp x) - U (wp x) • 1)) (Par k) (𝓝 0)
  splitB : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → ∃ c : ℝ, ∀ᶠ L in Par k,
    ‖(((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • uS s (hK e s (eta0 α) L) (A L) (B L) (wp x)‖ ≤ c
  first : First s p α e k ρ ω C D μ₀ μ₁

variable {P : ∀ L, Measure (Ω L)} {s : ℕ} {p : ℤ} {α : ℝ} {e : Ends} {k : ℕ} {ρ : ∀ L, V L →L[ℂ] V L} {ω : ℕ → ℂ}
  {A B C D : ∀ L, ℂ → ℂ → V L →L[ℂ] V L} {ψ : ∀ L, Ω L → ℂ → V L} {Q : ∀ L, Ω L → ℂ → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ}
  {U μ₀ μ₁ : ℂ → ℂ}

/-- In the eigenbasis of the state ‖X_L‖_ρ → 0 means that the mean of the absolute eigenvalues of X_L tends to zero
(03_gibbs.tex:184-185). -/
theorem EigChain.norm_iff [∀ L, MeasurableSingletonClass (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (M : EigChain s α e k P ρ ω A B C D ψ Q q) {X : ∀ L, V L →L[ℂ] V L} {x : ∀ L, Ω L → ℂ}
    (hX : ∀ L, L % 2 = k → ∀ a, X L (ψ L a 0) = x L a • ψ L a 0) :
    Tendsto (fun L => wN (ρ L) (X L)) (Par k) (𝓝 0) ↔ Mean0 (Par k) P x := by
  unfold Mean0
  rw [← ENNReal.tendsto_toReal_iff (fun L => ?_) ENNReal.zero_ne_top, ENNReal.toReal_zero]
  · refine tendsto_congr' (mem_of_superset (Par_mem k) fun L hL => ?_)
    have hL : L % 2 = k := hL
    let b := OrthonormalBasis.mk (M.orth L hL) (M.op L hL).span.ge
    have hb : ∀ a, b a = ψ L a 0 := fun a => by simp [b]
    have : FiniteDimensional ℂ (V L) := b.toBasis.finiteDimensional_of_finite
    rw [mem_ofPred_eq]
    beta_reduce
    rw [wN_diag b (p := fun a => (P L {a}).toReal) (fun a => ENNReal.toReal_nonneg) (c := x L)
      (fun a => by rw [hb]; exact M.state L hL a) (fun a => by rw [hb]; exact hX L hL a),
      lintegral_fintype, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top eNorm_ne_top (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun a _ => by rw [ENNReal.toReal_mul, toReal_eNorm, mul_comm]
  · rw [lintegral_fintype]
    exact (ENNReal.sum_lt_top.2 fun a _ => ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top _ _)).ne

/-- The eigenvalues of an operator are bounded by its norm. -/
theorem EigChain.eig_le (M : EigChain s α e k P ρ ω A B C D ψ Q q) {L : ℕ} (hL : L % 2 = k) {X : V L →L[ℂ] V L}
    {x : ℂ} {a : Ω L} (hX : X (ψ L a 0) = x • ψ L a 0) : ‖x‖ ≤ ‖X‖ := by
  have h1 := X.le_opNorm (ψ L a 0)
  have h2 : ‖ψ L a 0‖ = 1 := (M.orth L hL).1 a
  rwa [hX, norm_smul, h2, mul_one, mul_one] at h1

/-- The eigenvalue of 𝐔 = 𝐁_* ∂_w𝐀/(h_0h_s) on ψ_a. -/
theorem OpChain.eigU {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {s : ℕ} {η₀ w : ℂ} {e : Ends} {L : ℕ} {ω : ℂ}
    {A B C D : ℂ → ℂ → V →L[ℂ] V} {ψ : ι → ℂ → V} {Q : ι → ℂ → ℂ} {q : ι → ℂ → ℂ → ℂ} (O : OpChain s η₀ e L ω A B C D ψ Q q)
    (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (h0 : ∀ a, NV s η₀ (q a) w) (a : ι) :
    uS s (hK e s η₀ L) A B w (ψ a 0) = usE e s η₀ L (q a) w • ψ a 0 := by
  have F := O.family hs hp h h0
  have e2 := (F.eb a).self_of_nhds
  have e4 := (F.ea a).deriv F.hA (F.fa a).1.differentiableAt
  simp only at e2
  unfold usE uS
  simp only [smul_apply, mul_apply_eq_comp, e4, map_smul, e2, smul_eq_mul]
  module

/-- The derivative of the eigenvalue of 𝐂/h_0 tends to zero in the mean, by Cauchy's estimate (11_resonance.tex:179-181). -/
theorem MeanChain.small' [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (M : MeanChain s p α e k P ρ ω A B C D ψ Q q U μ₀ μ₁) (hη : Complex.sinh (eta0 α) ≠ 0)
    {w : ℂ} (hw : w ∈ Str s) (h0 : ∀ L, L % 2 = k → ∀ a, NV s (eta0 α) (q L a) w) : Mean0 (Par k) P fun L a =>
      deriv (fun v => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 v / hK e s (eta0 α) L 0 0 v) w := by
  have hP := Par_mem k
  have regS : ∀ v ∈ Str s, Reg (eta0 α) v := fun v hv => ⟨⟨π*α, rfl⟩, hη, hv.2⟩
  let f : ∀ L, Ω L → ℂ → ℂ := fun L a v => inner ℂ (ψ L a 0) (((hK e s (eta0 α) L 0 0 v)⁻¹ • C L 0 v) (ψ L a 0))
  -- the eigenvalue of 𝐂/h_0
  have ev : ∀ L, L % 2 = k → ∀ a, ∀ v ∈ Str s, NV s (eta0 α) (q L a) v → ((hK e s (eta0 α) L 0 0 v)⁻¹ • C L 0 v) (ψ L a 0) =
      (FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 v / hK e s (eta0 α) L 0 0 v) • ψ L a 0 := fun L hL a v hv h1 => by
    have h2 := ((M.op L hL).eC a v hv.2 h1).self_of_nhds
    simp only at h2
    rw [smul_apply, h2, smul_smul, div_eq_inv_mul]
  have n1 : ∀ L, L % 2 = k → ∀ a, ‖ψ L a 0‖ = 1 := fun L hL a => (M.orth L hL).1 a
  have fv : ∀ L, L % 2 = k → ∀ a, ∀ v ∈ Str s, NV s (eta0 α) (q L a) v →
      f L a v = FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 v / hK e s (eta0 α) L 0 0 v := fun L hL a v hv h1 => by
    simp only [f]
    rw [ev L hL a v hv h1, inner_smul_right, inner_self_eq_norm_sq_to_K, n1 L hL a]
    simp
  have df : ∀ L, L % 2 = k → ∀ a, DifferentiableOn ℂ (f L a) (Str s) := fun L hL a v hv => by
    have d1 : DifferentiableAt ℂ (hK e s (eta0 α) L 0 0) v :=
      DifferentiableAt.comp (g := fun x : ℂ × ℂ => hK e s (eta0 α) L 0 x.1 x.2) (f := fun v : ℂ => ((0:ℂ), v)) v
        (hK_an (s := s) e (regS v hv) L 0).differentiableAt (by fun_prop)
    have d2 : DifferentiableAt ℂ (C L 0) v :=
      DifferentiableAt.comp (g := fun x : ℂ × ℂ => C L x.1 x.2) (f := fun v : ℂ => ((0:ℂ), v)) v
        ((M.op L hL).dC v hv.2) (by fun_prop)
    have d3 := ((d1.inv (hK_ne e (regS v hv) L 0)).smul d2).clm_apply (differentiableAt_const (ψ L a 0))
    exact ((innerSL ℂ (ψ L a 0)).differentiableAt.comp v d3).differentiableWithinAt
  have good : ∀ᵐ v : ℂ, ∀ L, L % 2 = k → ∀ a, NV s (eta0 α) (q L a) v := by
    refine ae_all_iff.2 fun L => ?_
    by_cases hL : L % 2 = k
    · have h1 : ∀ᵐ v : ℂ, ∀ a, NV s (eta0 α) (q L a) v := ae_all_iff.2 fun a => by
        have l := (M.op L hL).line a
        filter_upwards [(NV_countable l (zeros_countable l.Q_diff (M.nz L hL a))).ae_notMem volume] with v hv
        exact not_not.1 hv
      filter_upwards [h1] with v hv _ using hv
    · exact Eventually.of_forall fun v h => absurd h hL
  have h1 : ∀ᵐ v : ℂ, v ∈ Str s → Mean0 (Par k) P fun L a => f L a v := by
    have h2 : ∀ᵐ v : ℂ, v ∈ Str s → Tendsto (fun L => wN (ρ L) ((hK e s (eta0 α) L 0 0 v)⁻¹ • C L 0 v)) (Par k) (𝓝 0) :=
      ae_of_wp (M.small.mono fun x hx h3 => hx (wp_mem.1 h3))
    filter_upwards [h2, good] with v h3 h4 hv
    exact (M.norm_iff fun L hL a => by rw [fv L hL a v hv (h4 L hL a)]; exact ev L hL a v hv (h4 L hL a)).1 (h3 hv)
  have hb : ∀ K ⊆ Str s, IsCompact K → ∃ c : ℝ, ∀ᶠ L in Par k, ∀ a, ∀ v ∈ K, ‖f L a v‖ ≤ c := fun K hK hKc => by
    obtain ⟨c, hc⟩ := M.smallB K hK hKc
    refine ⟨c, ?_⟩
    filter_upwards [hc, hP] with L h2 hL a v hv
    refine (norm_inner_le_norm _ _).trans ?_
    rw [n1 L hL a, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [n1 L hL a, mul_one]
    exact h2 v hv
  refine (mean_deriv (Str_open s) (mem_of_superset hP df) hb h1 hw).congr (mem_of_superset hP fun L hL a => ?_)
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [((M.op L hL).line a).NV_nhds (h0 L hL a), (Str_open s).mem_nhds hw] with v h2 h3
  exact (fv L hL a v h3 h2).symm

/-- At almost every w no factor of the Baxter polynomials vanishes. -/
theorem EigChain.good (M : EigChain s α e k P ρ ω A B C D ψ Q q) :
    ∀ᵐ x : ℝ × ℝ, ∀ L, L % 2 = k → ∀ a, NV s (eta0 α) (q L a) (wp x) := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L % 2 = k
  · have h1 : ∀ᵐ x : ℝ × ℝ, ∀ a, NV s (eta0 α) (q L a) (wp x) := ae_all_iff.2 fun a => by
      have l := (M.op L hL).line a
      filter_upwards [ae_wp (NV_countable l (zeros_countable l.Q_diff (M.nz L hL a)))] with x hx
      exact not_not.1 hx
    filter_upwards [h1] with x hx _ using hx
  · exact Eventually.of_forall fun x h => absurd h hL

/-- (5.18) for the eigenvalues: E_L|M_1'/(rL) - (mμ_0+μ_s)| → 0 at almost every w. -/
theorem EigChain.first_eig [∀ L, MeasurableSingletonClass (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (M : EigChain s α e k P ρ ω A B C D ψ Q q) (h518 : First s p α e k ρ ω C D μ₀ μ₁) (hs : 1 ≤ s) (hα : (s:ℝ) * α = p)
    (hη : Complex.sinh (eta0 α) ≠ 0) :
    ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Mean0 (Par k) P fun L a => M1 e s (eta0 α) L (ω L) (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) -
      (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x)) := by
  filter_upwards [M.good, h518] with x hg h5 hx
  have reg : Reg (eta0 α) (wp x) := ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩
  refine (M.norm_iff fun L hL a => ?_).1 (h5 hx)
  rw [sub_apply, smul_apply, ((M.op L hL).family hs (eta0_per hα) reg (hg L hL)).M_one a, smul_apply, one_apply_eq_self,
    smul_smul, Complex.ofReal_natCast, sub_smul, div_eq_inv_mul]
  rfl

/-- **(5.19)** in the norm of the sector state, at almost every w = x + i(π+y), |y| < π/s, x ≠ 0. -/
theorem MeanChain.nav [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (M : MeanChain s p α e k P ρ ω A B C D ψ Q q U μ₀ μ₁) (hs : 1 ≤ s) (hα : (s:ℝ) * α = p) (hη : Complex.sinh (eta0 α) ≠ 0) :
    ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => wN (ρ L) ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ •
        Nop e s p (eta0 α) L (ω L) (A L) (B L) (C L) (D L) (wp x) -
      (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x) - (1 + mult e s p (eta0 α) L (wp x)) / 2 * jW (wp x) +
        U (wp x)) • 1)) (Par k) (𝓝 0) := by
  have hP := Par_mem k
  have hp := eta0_per hα
  filter_upwards [M.good, M.small, M.split, M.splitB, M.first_eig M.first hs hα hη] with x hg h1 h3 h4 h5 hx
  have hw := wp_mem.2 hx
  have reg : Reg (eta0 α) (wp x) := ⟨⟨π*α, rfl⟩, hη, hw.2⟩
  -- the eigenvalues of the operators
  have eC : ∀ L, L % 2 = k → ∀ a, ((hK e s (eta0 α) L 0 0 (wp x))⁻¹ • C L 0 (wp x)) (ψ L a 0) =
      (FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 (wp x) / hK e s (eta0 α) L 0 0 (wp x)) • ψ L a 0 := fun L hL a => by
    have h2 := ((M.op L hL).eC a (wp x) hw.2 (hg L hL a)).self_of_nhds
    simp only at h2
    rw [smul_apply, h2, smul_smul, div_eq_inv_mul]
  have eU : ∀ L, L % 2 = k → ∀ a, ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • uS s (hK e s (eta0 α) L) (A L) (B L) (wp x)) (ψ L a 0) =
      (usE e s (eta0 α) L (q L a) (wp x) / ((e.r*L : ℕ) : ℂ)) • ψ L a 0 := fun L hL a => by
    rw [smul_apply, (M.op L hL).eigU hs hp reg (hg L hL) a, smul_smul, Complex.ofReal_natCast, div_eq_inv_mul]
  -- the estimates for the eigenvalues
  have s1 := (M.norm_iff eC).1 (h1 hx)
  have s2 := M.small' hη hw hg
  have s3 := (M.norm_iff (x := fun L a => usE e s (eta0 α) L (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) - U (wp x)) fun L hL a => by
    rw [sub_apply, eU L hL a, smul_apply, one_apply_eq_self, sub_smul]).1 (h3 hx)
  have s4 : UBdd (Par k) fun L a => FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 (wp x) / hK e s (eta0 α) L 0 0 (wp x) := by
    obtain ⟨c, hc⟩ := M.smallB {wp x} (singleton_subset_iff.2 hw) isCompact_singleton
    refine ⟨c, ?_⟩
    filter_upwards [hc, hP] with L h2 hL a
    exact (M.eig_le hL (eC L hL a)).trans (h2 _ rfl)
  have s5 : UBdd (Par k) fun L a => usE e s (eta0 α) L (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) := by
    obtain ⟨c, hc⟩ := h4 hx
    refine ⟨c, ?_⟩
    filter_upwards [hc, hP] with L h2 hL a
    exact (M.eig_le hL (eU L hL a)).trans h2
  refine (M.norm_iff fun L hL a => ?_).2 (mean_nav hs hα reg (fun L hL => (M.op L hL).line) hg s1 s2 s3 s4 s5 (h5 hx))
  rw [sub_apply, smul_apply, (M.op L hL).eig hs hp reg (hg L hL) a, smul_apply, one_apply_eq_self, smul_smul,
    Complex.ofReal_natCast, sub_smul]

/-- **The inputs at a resonant value from the estimates at the neighbouring values.**  At every physical λ ≠ λ₀ near λ₀ let the
estimates of `MeanChain` hold for the chains with the value λ of the boundary parameter and the sector states ρ_λ.  Then (5.19)
holds at these values, and with the remaining inputs of 11_resonance.tex:214-257 `ResIn` holds at λ₀. -/
theorem ResIn.of_mean [∀ L, DiscreteMeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool}
    {b : ∀ L, OrthonormalBasis (Ω L) ℂ (V L)} {ρ : ∀ L, ℂ → V L →L[ℂ] V L} {A B C D : ∀ L, ℂ → ℂ → ℂ → V L →L[ℂ] V L}
    {ψ : ∀ L, ℂ → Ω L → ℂ → V L} {Q : ∀ L, ℂ → Ω L → ℂ → ℂ} {q : ∀ L, ℂ → Ω L → ℂ → ℂ → ℂ} {𝔊 : ℕ → Filter ℂ}
    {Pl : ∀ L, ℂ → Measure (Ω L)} [∀ L l, IsProbabilityMeasure (Pl L l)] (hs : 1 ≤ s) (hα : (s:ℝ) * α = p)
    (hη : Complex.sinh (eta0 α) ≠ 0)
    (chain : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, MeanChain s p α (atE e l) k (fun L => Pl L l) (fun L => ρ L l) ω
      (fun L => A L l) (fun L => B L l) (fun L => C L l) (fun L => D L l) (fun L => ψ L l) (fun L => Q L l) (fun L => q L l)
      U μ₀ μ₁)
    (bot : ∀ L, L % 2 = k → NeBot (𝔊 L)) (near : ∀ L, L % 2 = k → 𝔊 L ≤ 𝓝[PhysE e \ {lam₀ e}] lam₀ e)
    (vec : ∀ L, L % 2 = k → ∀ a, Tendsto (fun l => ψ L l a 0) (𝔊 L) (𝓝 (b L a)))
    (pol : ∀ L, L % 2 = k → ∀ a, TendstoLocallyUniformly (fun l => Q L l a) (Qplane (r L a)) (𝔊 L))
    (state : ∀ L, L % 2 = k → ∀ a, ρ L (lam₀ e) (b L a) = (((P L {a}).toReal : ℝ) : ℂ) • b L a)
    (pos : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∀ L, L % 2 = k → 0 ≤ ρ L l ∧ IsUnit (ρ L l))
    (cut : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∃ c : ℝ, 0 ≤ c ∧ ∀ L, L % 2 = k → ρ L (lam₀ e) ≤ (c:ℂ) • ρ L l)
    (rat : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → ∃ (Dn : Polynomial ℂ) (d : ℕ) (X : ∀ L, ℕ → V L →L[ℂ] V L), Dn.eval (lam₀ e) ≠ 0 ∧
      ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∀ L, L % 2 = k →
        Dn.eval l • Nop (atE e l) s p (eta0 α) L (ω L) (A L l) (B L l) (C L l) (D L l) (wp x) = polV d (X L) l) :
    ResIn s p α e k P r b ρ ω A B C D ψ Q q 𝔊 U μ₀ μ₁ where
  op L hL := chain.mono fun _ h => h.op L hL
  bot := bot
  near := near
  vec := vec
  pol := pol
  state := state
  pos := pos
  cut := cut
  rat := rat
  nav := chain.mono fun l h _ => by
    have h1 := h.nav hs hα hη
    rwa [atE_r] at h1

end Norm

#print axioms mean_nav
#print axioms mean_deriv
#print axioms MeanChain.nav
#print axioms ResIn.of_mean
end XXZ.AnnalsGibbs.TBA.Res

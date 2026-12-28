import GermVectors
import Uniform
import ZeroEnds

/-! The rank-one projection of the physical transfer operator.
The continuation agrees with the positive eigenvalue at every nearby
real field. This step uses the spectral gap in both directions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs.Centered.Cluster
open scoped Topology

theorem perron_normalized {b Δ z : ℝ} {v : H} {ψ : StrongDual ℂ H}
    (h : PerronData b Δ z v ψ) :
    Nonempty (Perron ⟨(lambda b Δ z : ℂ)⁻¹ • oneStep b Δ z, ψ.smulRight v,
      leftEnd b z, rightEnd⟩) := by
  obtain ⟨hr,hl,hn,hp,hv,hψ⟩ := h
  let a : ℂ := lambda b Δ z
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
  refine ⟨⟨v,ψ,hn,?_,?_,fun _ => rfl,hv,hψ,?_,?_⟩⟩
  · intro x
    change ψ (a⁻¹ • oneStep b Δ z x) = ψ x
    rw [map_smul,hl,smul_eq_mul]
    exact inv_mul_cancel_left₀ ha _
  · change a⁻¹ • oneStep b Δ z v = v
    exact (inv_smul_eq_iff₀ ha).mpr hr
  · change IsCompactOperator ((a⁻¹ • oneStep b Δ z)^2 : H →L[ℂ] H)
    rw [smul_pow]
    exact (compact_oneStep_sq b Δ z).smul ((a⁻¹)^2)
  · intro μ hm x hx he
    have he' : oneStep b Δ z x = (a*μ) • x := by
      rw [mul_smul]
      exact (inv_smul_eq_iff₀ ha).mp he
    apply hp (a*μ) x hx he'
    rw [norm_mul,show ‖a‖ = lambda b Δ z by
      rw [show a = (lambda b Δ z : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (lambda_pos _ _ _).le]]
    exact le_mul_of_one_le_right (lambda_pos _ _ _).le hm

theorem eigenvalue_of_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A Q : E →L[ℂ] E} {a μ : ℂ} {ℓ : E →L[ℂ] ℂ} {r x : E}
    (ha : a ≠ 0) (h : Gap ⟨a⁻¹ • A,Q,ℓ,r⟩)
    (hx : x ≠ 0) (he : A x = μ • x) (hm : ‖a‖ ≤ ‖μ‖) : a = μ := by
  let c := a⁻¹ * μ
  have hc : 1 ≤ ‖c‖ := by
    rw [show c = μ / a from (div_eq_inv_mul μ a).symm, norm_div]
    exact (one_le_div (norm_pos_iff.mpr ha)).mpr hm
  have hv : (a⁻¹ • A) x = c • x := by
    rw [_root_.smul_apply, he, smul_smul]
  by_contra hn
  have hz : Q x = 0 := by
    have hp : Q ((a⁻¹ • A) x) = Q x := DFunLike.congr_fun h.left x
    rw [hv,map_smul] at hp
    have hz : (c-1) • Q x = 0 := by rw [sub_smul,one_smul,hp,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (mt (inv_mul_eq_one₀ ha).mp hn))
  have hv' : Module.End.HasEigenvector ((a⁻¹ • A - Q : E →L[ℂ] E) : Module.End ℂ E) c x := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
    change (a⁻¹ • A - Q : E →L[ℂ] E) x = c • x
    rw [sub_apply,hv,hz,sub_zero]
  have hc' : c ∈ spectrum ℂ (a⁻¹ • A - Q) := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hv').mem_spectrum
  exact hc.not_gt (h.spectrum_lt c hc')

theorem gap_identifies_lambda (b Δ w : ℝ) {a : ℂ} {P : H →L[ℂ] H}
    {ℓ : H →L[ℂ] ℂ} {r : H}
    (ha : a ≠ 0) (h : Gap ⟨a⁻¹ • oneStep b Δ w,P,ℓ,r⟩) :
    a = (lambda b Δ w : ℂ) := by
  rcases le_total (lambda b Δ w) ‖a‖ with hm | hm
  · obtain ⟨_,_,_,_,he,_⟩ := perron_gap b Δ w
    have hz : ℓ (P r) ≠ 0 := h.nonzero
    have hp : P r ≠ 0 := fun hh => hz (by rw [hh,map_zero])
    exact (he a (P r) hp (projected_vectors ha h).2.1 hm).1
  · obtain ⟨x,hx,he⟩ := (principal_complex b Δ w).1
    apply eigenvalue_of_gap ha h hx he
    rwa [Complex.norm_real,Real.norm_of_nonneg (lambda_pos _ _ _).le]

/-- Complex field continuation, with no restriction on the real coupling.
The left endpoint in the gap condition is evaluated at the centre z. -/
theorem oneStep_analytic_branch (b Δ z : ℝ) :
    ∃ (t : ℂ → ℂ) (P : ℂ → (H →L[ℂ] H)),
      AnalyticBranch (oneStep b Δ) (z : ℂ) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      ∀ᶠ w : ℝ in 𝓝 z, t w = (lambda b Δ w : ℂ) := by
  obtain ⟨v,ψ,h⟩ := perron_data b Δ z
  obtain ⟨hF⟩ := perron_normalized h
  have ha : (lambda b Δ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
  obtain ⟨t,P,hb,_⟩ := analytic_branch hF ha (oneStep_analytic_field b Δ z) rfl
  refine ⟨t,P,hb,?_⟩
  filter_upwards [(Complex.continuous_ofReal.continuousAt (x := z)).eventually hb.near] with w hw
  exact gap_identifies_lambda b Δ w hw.1 hw.2

theorem lambda_analytic_field (b Δ z : ℝ) : AnalyticAt ℝ (lambda b Δ) z := by
  obtain ⟨t,_,hb,he⟩ := oneStep_analytic_branch b Δ z
  have ht : AnalyticAt ℝ t (z : ℂ) := hb.root.restrictScalars
  have hr : AnalyticAt ℝ (fun w : ℝ => (t w).re) z :=
    (Complex.reCLM.analyticAt _).comp (ht.comp (Complex.ofRealCLM.analyticAt z))
  refine hr.congr ?_
  filter_upwards [he] with w hw
  simp [hw]

end XXZ.AnnalsGibbs.Original

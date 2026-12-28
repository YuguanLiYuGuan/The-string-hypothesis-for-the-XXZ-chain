import XXZ.Paper93BGBOrbit
import XXZ.PhaseThreeAxisRoute
import XXZ.PhaseFourSiteNodeValues
import XXZ.PhaseFourDetNodeFrame

/-! Appendix A.4 for each joint line at homogeneous sites. The scale is
328n independently of the reduced fraction. No estimate on the given
factorization, the inverse, or the site derivatives is an input. -/
noncomputable section
open Polynomial Filter Complex
open scoped Topology
namespace XXZ.Paper93B.GB
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step61.Orbit Step61.Site
  Step61.Chart Step65.Det Step65.Orbits Step65.Orbits.Annulus
variable {n s p : ℕ} {O : Mat n} {H : ℂ → FcMat n}
  {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem node_coefficients (hs : 2 ≤ s) (hn : s ≤ n) (hp : p.Coprime s)
    (h₀ : 0 < p) (h₁ : p < s) (h : Homogeneous n s p O H A B τ) (i : Word n) :
    NodeValues n s p (Real.exp (328*n)) (A i) (B i) := by
  have hA (j : Fin n) : Recovered H (angle p s) (Node.value s (.inl j))
      (fun i z => (A i z).coeff j.val) := by
    rw [show Node.value (n:=n) s (.inl j) = fun b => b.w (.inl j) from by
      funext b;rw [Node.value,Sum.elim_inl,one_mul]]
    exact h.first j
  have ha (j : Fin n) := Node.scalar hs hn hp h₀ h₁ h.frame (.inl j) (hA j) i
  have hb (j : Fin n) := Node.scalar hs hn hp h₀ h₁ h.frame (.inr j) (h.second j) i
  exact ⟨fun j => (ha j).1,fun j => (hb j).1,fun j => (ha j).2,fun j => (hb j).2⟩

theorem top_bounds {F : ℂ → ℂ[X]} {U : ℂ[X]} {t a : ℂ} (hd : PolySlope F a U)
    (h : ∀ᶠ z in 𝓝 a, (F z).natDegree ≤ n ∧ (F z).coeff n=t) (ht : ‖t‖ ≤ 1)
    (h₀ : ∀ j : Fin n, ‖(F a).coeff j.val‖ ≤ Real.exp (328*n))
    (h₁ : ∀ j : Fin n, ‖deriv (fun z => (F z).coeff j.val) a‖ ≤ Real.exp (328*n))
    (j : ℕ) : ‖(F a).coeff j‖ ≤ Real.exp (328*n) ∧ ‖U.coeff j‖ ≤ Real.exp (328*n) := by
  rcases lt_trichotomy j n with hj|hj|hj
  · rw [←(hd.coeff j).deriv]
    exact ⟨h₀ ⟨j,hj⟩,h₁ ⟨j,hj⟩⟩
  · subst j
    have he : U.coeff n=0 := (hd.coeff _).unique
      ((hasDerivAt_const _ t).congr_of_eventuallyEq (h.mono fun _ hz => hz.2))
    rw [h.self_of_nhds.2,he,norm_zero]
    exact ⟨ht.trans (Real.one_le_exp_iff.mpr (by positivity)),(Real.exp_pos _).le⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.self_of_nhds.1.trans_lt hj),
    coeff_eq_zero_of_natDegree_lt ((hd.bound (h.mono fun _ hz => hz.1)).trans_lt hj),norm_zero]
  exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le⟩

theorem second_top {F T : ℂ → ℂ[X]} (hs : 2 ≤ s) (hp : p.Coprime s)
    (h : RegularPair n s p F T) :
    ∀ᶠ z in 𝓝 (angle p s), (T z).natDegree ≤ n ∧ (T z).coeff n=0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    (h.equation.and (Jac.delta_event hs hp))] with z hz
  by_cases h₀ : z=angle p s
  · subst z
    exact ⟨by simpa using h.center.upper,h.center.repr⟩
  obtain ⟨he,_,hn⟩ := hz h₀
  have hu := he.upper
  have hr := he.repr
  rw [natDegree_C_mul (inv_ne_zero hn)] at hu
  rw [coeff_C_mul] at hr
  exact ⟨by simpa using hu,(mul_eq_zero.mp hr).resolve_left (inv_ne_zero hn)⟩

/-- The argument T is the polynomial -εS, so that B=δT_physical=R(T∘λ).
The positive sign in the Bézout combination uses q₁=-(T∘λ). -/
theorem homogeneous_orbit : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ {n s p : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    2 ≤ s → s ≤ n → p.Coprime s → 0 < p → p < s →
    Homogeneous n s p O H A B τ → ∀ (i : Word n) (R P T : ℂ[X]), R.Monic →
      A i (angle p s) = R*P.comp (orbitLambda s p) →
      B i (angle p s) = R*T.comp (orbitLambda s p) →
      OrbitBounds n s p R P T (Real.exp (C₀*n)) := by
  obtain ⟨c,hc,hf⟩ := factor_control
  refine ⟨c*328,by positivity,?_⟩
  intro n s p O H A B τ hs hn hp h₀ h₁ h i R P T hr ha hb
  have hv := node_coefficients hs hn hp h₀ h₁ h i
  have he := h.solution i
  obtain ⟨U,hu⟩ := has_slope he.first
  obtain ⟨V,hw⟩ := has_slope he.second
  have ht : ∀ᶠ z in 𝓝 (angle p s), (A i z).natDegree ≤ n ∧ (A i z).coeff n=1 := by
    filter_upwards [he.monic] with z hz
    exact ⟨hz.1.le,by rw [←hz.1,hz.2.coeff_natDegree]⟩
  have hq := top_bounds hu ht (by simp) hv.a hv.du
  have hT := top_bounds hw (second_top hs hp he) (by simp) hv.b hv.dv
  let x : Centre :=
    ⟨n,s,p,328*n,hs,hn,hp,h₀,h₁,by linarith [Nat.cast_nonneg (α:=ℝ) n],
      A i,B i,R,P,T,U,V,he,hr,ha,hb,hu,hw,fun j => (hq j).1,fun j => (hT j).1,
      fun j => (hq j).2,fun j => (hT j).2⟩
  rw [mul_assoc]
  exact orbit_bounds x (Real.one_le_exp_iff.mpr (by positivity)) (hf x).2



/-- The local change of variable is made on a common neighbourhood, with
a derivative bounded independently of numerator and denominator. -/
theorem delta_inverse (hs : 2 ≤ s) (hp : p.Coprime s) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = angle p s ∧
      (∀ᶠ t in 𝓝 0, δ s (g t) = t) ∧ ‖deriv g 0‖ ≤ 1 := by
  have hδ : AnalyticAt ℂ (δ s) (angle p s) :=
    Family.delta (η:=id) analyticAt_id (Nodes.xi_sinh hs hp) s
  obtain ⟨g,hg,hg₀,_,he⟩ := Arithmetic.Axis.coordinate_inverse hδ (delta_deriv hs hp)
  rw [delta_zero (by omega) p] at hg hg₀ he
  refine ⟨g,hg,hg₀,he,?_⟩
  have hv := hδ.differentiableAt.hasDerivAt.comp_of_eq 0 hg.differentiableAt.hasDerivAt hg₀.symm
  have h₀ : deriv (δ s) (angle p s) * deriv g 0 = 1 :=
    hv.unique ((hasDerivAt_id' (0:ℂ)).congr_of_eventuallyEq he)
  have h₁ := congrArg norm h₀
  rw [norm_mul, norm_one, delta_norm hs hp] at h₁
  have h₂ : 1 ≤ ‖sinh (angle p s)‖⁻¹ :=
    (one_le_inv₀ (norm_pos_iff.mpr (Nodes.xi_sinh hs hp))).mpr
      (imaginary_hyp (angle_re p s)).1
  have h₃ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h₃ h₂)).trans_eq h₁

theorem scaled_entries (hs : 2 ≤ s) (hn : s ≤ n) (hp : p.Coprime s)
    (h₀ : 0 < p) (h₁ : p < s) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = angle p s ∧
      (∀ᶠ t in 𝓝 0, δ s (g t) = t) ∧
      ∀ (j : Index n) (a : Word n → ℂ → ℂ), Recovered H (angle p s) (Node.value s j) a →
      ∀ r t : Word n, AnalyticAt ℂ (fun u => localMatrix H a (g u) r t) 0 ∧
        ‖localMatrix H a (g 0) r t‖ ≤ Real.exp (320*n) ∧
        ‖deriv (fun u => localMatrix H a (g u) r t) 0‖ ≤ Real.exp (320*n) := by
  obtain ⟨g,hg,he,hi,hb⟩ := delta_inverse hs hp
  refine ⟨g,hg,he,hi,?_⟩
  intro j a hr r t
  obtain ⟨ha,hd⟩ := Node.estimate hs hn hp h₀ h₁ j hr.regular hr.continuation r t
  have hf := hr.regular r t
  refine ⟨hf.comp_of_eq hg he, by rw [he]; exact ha,?_⟩
  have hD : HasDerivAt (fun u => localMatrix H a (g u) r t)
      (deriv (fun z => localMatrix H a z r t) (angle p s) * deriv g 0) 0 :=
    hf.differentiableAt.hasDerivAt.comp_of_eq 0 hg.differentiableAt.hasDerivAt he.symm
  rw [hD.deriv,
    norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hd

end XXZ.Paper93B.GB

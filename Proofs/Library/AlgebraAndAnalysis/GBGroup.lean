import XXZ.Paper93BGBPhysical
import XXZ.Paper93BGBReal
import XXZ.PhaseFourDetFixedLog

/-! The estimates for every actual joint line. The old eventual quantifier
in fixed_jacobian is removed for the exceptional range s ≤ n. -/
noncomputable section
open Polynomial Real Set
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.GB
open Step33 Step34 Step37 Step37.FcWronskian Step61.Site Step65.Orbits Step65.Station
variable {s p : ℕ}

theorem actual_orbit : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n s p : ℕ}
    {O : Mat n} {H : ℂ → FcMat n} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ},
    2 ≤ s → s ≤ n → p.Coprime s → 0 < p → p < s →
    Homogeneous n s p O H A B τ → ∀ i : Word n,
      ∃ (k : ℕ) (w : Step61.Chart.Normal n s k 0) (x : Step61.Chart.Param n s k 0),
        Base p (A i (Step60.Fusion.angle p s)) (B i (Step60.Fusion.angle p s)) w x ∧
        OrbitBounds n s p (Step61.Chart.monic x.1) (Step61.Auxiliary.first x.2.1)
          (Step61.Chart.companion p x) (exp (C*n)) := by
  obtain ⟨C,hC,h⟩ := homogeneous_orbit
  refine ⟨C,hC,?_⟩
  intro n s p O H A B τ hs hn hp h₀ h₁ hh i
  obtain ⟨k,w,x,hx⟩ := (hh.solution i).base hs hp
  refine ⟨k,w,x,hx,?_⟩
  exact h hs hn hp h₀ h₁ hh i _ _ _ (Step61.Chart.monic_degree _).1
    hx.first_eq hx.second_eq

theorem regular_Q {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Formula n, UnscaledRead P ∧
    ∀ x ∈ Ioo (-2:ℝ) 2, x ∉ exceptions n →
      ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Fin n,
      AnalyticAt ℂ (fun z => recovered P (z,θ) (.inl j)) (param x) ∧
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (recovered P (param x,θ) (.inl j))‖ ≤
        exp (208*n) := by
  obtain ⟨_,_,_,h⟩ := Step61.Site.Station.actual
  obtain ⟨P,hP,hp⟩ := h n
  refine ⟨P,hP,?_⟩
  intro x hx hne θ hθ j
  obtain ⟨hd,ha⟩ := gap_bounds hx hne
  let d := min 1 (gap n x)
  have hd₀ : 0 < d := lt_min one_pos hd
  have hp' := resume hx hd₀ ha
  have hr : (param x).re=0 := Step65.Ray.pure _
  have he := (hp _ hp' hr).1 θ
  have hd₁ : d ≤ 1 := min_le_left _ _
  have h₁ := ((Fusion.hierarchy hr he.1 hθ).measured hn hP he hr hθ).first_entry
    hn hr he.1 (show 0 < d/4 by positivity) (by linarith)
      (fun _ h₁ h₂ => Step65.Station.gap hx ha h₁ h₂) j
  refine ⟨he.2 _,(op_le (by positivity) h₁).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (dim_exp n) (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem actual_variations (hs : 2 ≤ s) (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) :
    ∃ a : ℝ, 328 ≤ a ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    s ≤ n → Homogeneous n s p O H A B τ → ∀ i : Word n,
      NodeValues n s p (exp (a*n)) (A i) (B i) ∧
      NodeVariation n s p (exp (a*n)) (A i) (B i) := by
  obtain ⟨c,hc,hc',h⟩ := Step61.Site.Station.actual
  let b := 222+4*(212-log (c/2))
  let x := Arithmetic.Near.node s p
  obtain ⟨hx,hp'⟩ := node_data h₀ h₁
  refine ⟨max 328 (b*cost x),le_max_left _ _,?_⟩
  intro n O H A B τ hn hh i
  have ht := node_coefficients hs hn hp h₀ h₁ hh i
  have hl : exp (328*n) ≤ exp (max 328 (b*cost x)*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨⟨fun j => (ht.a j).trans hl,fun j => (ht.b j).trans hl,
    fun j => (ht.du j).trans hl,fun j => (ht.dv j).trans hl⟩,?_⟩
  intro y
  obtain ⟨P,hP,hz⟩ := h n
  have hr := small_radius (show 0 < c/2 by positivity) (by linarith) hx
  rw [hp'] at hr
  have he : c/2*‖Complex.sinh (Step60.Fusion.angle p s)‖ < c*‖Complex.sinh (Step60.Fusion.angle p s)‖ :=
    mul_lt_mul_of_pos_right (by linarith) (pos_of_mul_pos_right
      ((exp_pos _).trans_le hr) (by positivity))
  obtain ⟨e,he₁,he₂,he₃⟩ := pole_variation hh hP hs hp i hz hc' (exp_pos _)
    (K:=exp (210*n*cost x)) (by positivity) (hr.trans_lt he)
    (axis_input hs hn hp h₀ h₁ hP) y
  refine ⟨e,he₁,he₂,he₃.trans (mul_le_mul_of_nonneg_right
    ((inverse_exponent (by omega : 1 ≤ n) hc hc' hx).trans ?_) (norm_nonneg _))⟩
  apply exp_le_exp.mpr
  change b*n*cost x ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem group_residual (hs : 2 ≤ s) (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    s ≤ n → Homogeneous n s p O H A B τ → ∀ i : Word n,
      ∃ f : Nodes.Frame, f.n=n ∧ f.m=s ∧ f.d=p ∧ f.A=A i ∧ f.B=B i ∧
        f.bounded ∧ f.euclideanEstimates (exp (C*n*log (2*n))) := by
  obtain ⟨a,ha,hh⟩ := actual_variations hs hp h₀ h₁
  obtain ⟨b,hb,hc⟩ := Nodes.Frame.select_control.add
    (Nodes.Frame.residual_control.add Nodes.Frame.inverse_control Nodes.Frame.growth_scale)
    Nodes.Frame.growth_scale
  have ha₀ : 0 ≤ a := by linarith
  refine ⟨12+6*(b*a)+4*0,by positivity,?_⟩
  intro n O H A B τ hn h i
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hv,hu⟩ := hh hn h i
  obtain ⟨f,hf,hm,hd,hs',hA,hB,hh'⟩ := actual_frame hs hn hp h₀ h₁
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ a by linarith)) h i hv hu
  refine ⟨f,hf,hm,hd,hA,hB,hh',?_⟩
  have ht := (hc f).2
  rw [Nodes.Frame.growth,Nodes.Frame.logScale,hf,hs',
    show b*(a*n*(1+log n))=b*a*n*(1+log n) by ring] at ht
  have h₂ := Nodes.Frame.select_control.nonneg f
  have h₃ := Nodes.Frame.inverse_control.nonneg f
  have h₄ := Nodes.Frame.residual_control.nonneg f
  obtain ⟨U,hU,he,hrest⟩ := f.euclidean_estimates (exp_pos (b*a*n*(1+log n))).le
    (fun j => (f.residue_bound hh' j).trans (by linarith))
    ((f.direct_bound hh').trans (by linarith))
    (fun v => (f.inverse_bound hh' v).trans (mul_le_mul_of_nonneg_right
      (by linarith) (norm_nonneg _)))
  rw [hf] at he
  exact ⟨U,hU,he.trans (log_budget hx (mul_nonneg hb ha₀) (le_refl 0)).1,hrest⟩

end XXZ.Paper93B.GB

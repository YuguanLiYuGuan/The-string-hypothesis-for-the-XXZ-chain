import StringsIX.AxisPointwise
import StringsIX.CoreSelected

/-! Proposition 5.5 in the frame obtained by changing the angle with the
physical boundary fixed. Take a nonzero spin coordinate to read the analytic
eigenvalue, so no evaluation of a Baxter polynomial is used as a divisor.
This works at a resonant boundary as well as at a nonresonant one. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 1000000

variable (c : Model) {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem M_joint {r : ℝ} {x : c.Site → ℂ} {q : c.QVec} (h : c.Joint r x q) :
    ∃ u : ℂ, c.M (c.arc r) *ᵥ x = u • x := by
  obtain ⟨τ,hτ,_⟩ := h
  have ht (j) : c.T (c.atW r (-c.arc r)) j *ᵥ x =
      (τ ∘ (c.ends r).u (c.x (-c.arc r))) j • x := by
    rw [c.T_at]; exact hτ _
  have hD := c.action ht 0 (c.s+1)
  have hC := c.action ht 1 (c.s-1)
  unfold atW at hD hC
  rw [M,D,smul_mulVec,sub_mulVec,hD,hC,← sub_smul,smul_smul]
  exact ⟨_,rfl⟩

/-- The germ records the moving eigenvector too. The argument of M is κ,
so the angle on the real arc is r = t + κ/(2si). -/
def MBranch (v : c.Site → ℂ) (g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ g 0 ∧ ∃ X : ℂ → c.Site → ℂ, X 0 = v ∧
    (∀ j, AnalyticAt ℂ (fun z => X z j) 0) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), c.M z *ᵥ X z = g z • X z

theorem M_branch (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    ∃ g, c.MBranch (V i).ofLp g := by
  obtain ⟨e⟩ := c.lift hf
  have hn : e.X i 0 ≠ 0 := by
    rw [e.X0]
    exact (WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change e.X i 0 j ≠ 0 at hj
  let Y (z : ℂ) := c.M z *ᵥ e.X i z
  have hy (k : c.Site) : AnalyticAt ℂ (fun z => Y z k) 0 := by
    simp only [Y,mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun l _ => (c.a_M k l).mul (e.aX i l)
  let g (z : ℂ) := Y z j / e.X i z j
  have hg : AnalyticAt ℂ g 0 := (hy j).div (e.aX i j) hj
  refine ⟨g,hg,e.X i,e.X0 i,e.aX i,?_⟩
  have h : ∀ᶠ r in 𝓝 c.t, Y (c.arc r) = g (c.arc r) • e.X i (c.arc r) := by
    filter_upwards [e.along,c.arc_tendsto.eventually ((e.aX i j).continuousAt.eventually_ne hj)]
      with r hr hk
    obtain ⟨u,hu⟩ := c.M_joint (hr i)
    change Y (c.arc r) = u • e.X i (c.arc r) at hu
    dsimp only [g]
    rw [hu,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hk]
  simp only [funext_iff]
  exact eventually_all.mpr fun k =>
    c.identity (hy k) (hg.mul (e.aX i k)) (h.mono fun _ he => congrFun he k)

theorem MBranch.derivative {c : Model} {v : c.Site → ℂ} {g : ℂ → ℂ}
    (h : c.MBranch v g) (hn : v ≠ 0) (h0 : c.M 0 = (1+c.m) • 1) :
    g 0 = 1+c.m ∧ derivM c.M *ᵥ v = deriv g 0 • v := by
  obtain ⟨hg,X,rfl,hX,he⟩ := h
  have hy := he.self_of_nhds
  rw [h0,smul_mulVec,one_mulVec] at hy
  have h₁ : 1+c.m = g 0 := (smul_left_injective ℂ hn) hy
  refine ⟨h₁.symm,?_⟩
  exact eigen_deriv (U:=derivM c.M) (x:=fun j => deriv (fun z => X z j) 0)
    (fun i j => (c.a_M i j).differentiableAt.hasDerivAt)
    (fun j => (hX j).differentiableAt.hasDerivAt) hg.differentiableAt.hasDerivAt
    (by rw [h0,h₁]) he

theorem angle_M_derivative (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    (∃ g, c.MBranch (V i).ofLp g ∧ g 0 = 1+c.m ∧
      deriv g 0 = c.element V i (derivM c.M)) ∧
    derivM c.M *ᵥ (V i).ofLp = c.element V i (derivM c.M) • (V i).ofLp := by
  obtain ⟨g,hg⟩ := c.M_branch hf i
  have hn : (V i).ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)
  obtain ⟨h0,he⟩ := hg.derivative hn (c.angle_pointwise hf).1
  have h := c.element_eigen V i he
  exact ⟨⟨g,hg,h0,h.symm⟩,by rw [h]; exact he⟩

theorem prescribed_M_derivative (hf : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f a)
    (hn : c.m ≠ 1) (i : c.Site) :
    derivM c.M *ᵥ (V i).ofLp = c.element V i (derivM c.M) • (V i).ofLp :=
  (c.angle_M_derivative (hf.1 (by by_contra h; exact hn (c.resonance_m h))) i).2

#print axioms XXZ.StringsIX.Resonance.Model.M_branch
#print axioms XXZ.StringsIX.Resonance.Model.MBranch.derivative
#print axioms XXZ.StringsIX.Resonance.Model.angle_M_derivative
#print axioms XXZ.StringsIX.Resonance.Model.prescribed_M_derivative
end XXZ.StringsIX.Resonance.Model
end

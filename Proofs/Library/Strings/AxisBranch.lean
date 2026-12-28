import StringsIX.AxisExtension
import StringsIX.SelectAlmost
import StringsIX.SelectPaths

/-! Continue the actual angle-selected eigenvectors and Baxter
coefficients. Their common interval on the physical arc suffices
for all spectral parameters, including the moving one w-κ. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
open MeasureTheory
variable (c : Model)

abbrev QVec := Fin (c.N+1) → ℂ
abbrev Basis := Frame c.L c.N
abbrev Eigenvalues := Values c.L c.N
abbrev Polys := Coeff c.L c.N
abbrev Choice := Selected c.per c.L c.N c.p c.s c.t c.b c.d

def poly (a : c.QVec) (z : ℂ) :=
  if c.per then ∑ j : Fin (c.N+1),
    sinh (z/2)^j.val * cosh (z/2)^(c.N-j.val) * a j
  else ∑ j : Fin (c.N+1), (sinh (z/2)^2)^j.val * a j

theorem poly_eval (r : ℝ) (τ : ℂ → ℂ) (a : c.QVec) :
    (Selection.equation c.per c.L c.N r c.b c.d τ).eval a = c.poly a := by
  funext z
  unfold Selection.equation poly
  split <;> rfl

theorem polynomial_eq (r : ℝ) (f : c.Eigenvalues) (a : c.Polys) (i : c.Site) :
    polynomial c.per c.L c.N r c.b c.d f a i = c.poly (a i) :=
  c.poly_eval _ _ _

def RegularAt (a : c.QVec) (w : ℂ) : Prop :=
  ∀ j ≤ c.s+1, c.poly a (w + (2*(j:ℂ)-1)*(I*c.t)) ≠ 0

theorem regular_ae {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (μ : MeasureTheory.Measure ℂ) [MeasureTheory.NullSingletonClass μ] :
    ∀ᵐ w ∂μ, ∀ i, c.RegularAt (a i) w := by
  have hh : ∀ᵐ w ∂μ, ∀ (i : c.Site) (j : ℕ), c.poly (a i) (w + (2*(j:ℂ)-1)*(I*c.t)) ≠ 0 := by
    refine MeasureTheory.ae_all_iff.mpr fun i => MeasureTheory.ae_all_iff.mpr fun j => ?_
    rw [← c.polynomial_eq c.t f a i]
    exact hf.ae_shift μ i _
  exact hh.mono fun _ hw i j _ => hw i j

def Joint (r : ℝ) (x : c.Site → ℂ) (a : c.QVec) : Prop :=
  ∃ τ : ℂ → ℂ, (∀ u, Selection.transfer c.per c.L c.N r c.b c.d u *ᵥ x = τ u • x) ∧
    (Selection.equation c.per c.L c.N r c.b c.d τ).TQ (c.poly a)

theorem joint {r : ℝ} {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (hf : Fixed c.per c.L c.N r c.b c.d V f a) (i : c.Site) :
    c.Joint r (V i).ofLp (a i) := by
  refine ⟨f i,(hf i).1,?_⟩
  rw [← c.poly_eval r (f i)]
  exact (hf i).2.2.1

/-- Every column is holomorphic near the origin. Orthogonality
is needed at zero, where the frame is the selected one. -/
structure Lift (V : c.Basis) (a : c.Polys) where
  X : c.Site → ℂ → c.Site → ℂ
  Q : c.Site → ℂ → c.QVec
  X0 : ∀ i, X i 0 = (V i).ofLp
  Q0 : ∀ i, Q i 0 = a i
  aX : ∀ i j, AnalyticAt ℂ (fun z => X i z j) 0
  aQ : ∀ i j, AnalyticAt ℂ (fun z => Q i z j) 0
  along : ∀ᶠ r in 𝓝 c.t, ∀ i, c.Joint r (X i (c.arc r)) (Q i (c.arc r))

theorem lift {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (h : AtAngle c.per c.L c.N c.t c.b c.d V f a) : Nonempty (c.Lift V a) := by
  obtain ⟨B,τ,q,j,rfl,rfl,rfl,hB,hq⟩ := h
  have ax (i k : c.Site) : AnalyticAt ℝ (fun r => B r i k) c.t :=
    (hB.self_of_nhds i).2.2 k
  have aq (i : c.Site) (k : Fin (c.N+1)) : AnalyticAt ℝ (fun r => q r i k) c.t :=
    (analyticAt_pi_iff (f:=fun k r => q r i k)).mp (hq.self_of_nhds.2 i).1 k
  choose X ha hx using fun i k => c.extend (ax i k)
  choose Q hb hy using fun i k => c.extend (aq i k)
  have hX : ∀ᶠ r in 𝓝 c.t, ∀ i, (fun k => X i k (c.arc r)) = (B r i).ofLp := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hx i)] with r hr i
    exact funext (hr i)
  have hQ : ∀ᶠ r in 𝓝 c.t, ∀ i, (fun k => Q i k (c.arc r)) = q r i := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hy i)] with r hr i
    exact funext (hr i)
  refine ⟨⟨fun i z k => X i k z,fun i z k => Q i k z,?_,?_,ha,hb,?_⟩⟩
  · simpa only [arc_zero] using hX.self_of_nhds
  · simpa only [arc_zero] using hQ.self_of_nhds
  filter_upwards [hq,hX,hQ] with r hr hX' hQ' i
  rw [hX' i,hQ' i]
  exact c.joint hr.1 i

theorem basis_span (V : c.Basis) :
    Submodule.span ℂ (Set.range fun i => (V i).ofLp) = ⊤ := by
  let e := WithLp.linearEquiv 2 ℂ (c.Site → ℂ)
  simpa only [Module.Basis.coe_map,OrthonormalBasis.coe_toBasis,Function.comp_def] using!
    (V.toBasis.map e).span_eq

#print axioms XXZ.StringsIX.Resonance.Model.regular_ae
#print axioms XXZ.StringsIX.Resonance.Model.lift
#print axioms XXZ.StringsIX.Resonance.Model.basis_span
end Model
end XXZ.StringsIX.Resonance
end

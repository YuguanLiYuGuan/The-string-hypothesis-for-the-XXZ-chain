import StringsIX.AxisAction

/-! Lemma 5.4 at a regular observation point for a fixed-boundary
angle selection. The matrix derivatives below are computed entirely
from the transfer matrix and edge weights, independently of the frame. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 1250000
namespace Model
variable (c : Model)

def Conclusion (V : c.Basis) (f : c.Eigenvalues) (a : c.Polys) : Prop :=
  c.M 0 = (1+c.m) • 1 ∧
  (∀ i, c.op *ᵥ (V i).ofLp = ((1-c.m)*c.product (f i)*c.P (a i)) • (V i).ofLp) ∧
  (c.m = 1 → c.op = 0)

theorem axis_at_angle {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a)
    (hr : ∀ i, c.RegularAt (a i) c.w) : c.Conclusion V f a := by
  obtain ⟨e⟩ := c.lift hf
  have hs := c.hs
  have hn (i) : c.RegularAt (e.Q i 0) c.w := by rw [e.Q0]; exact hr i
  let d (i : c.Site) := c.row (e.Q i) (e.aQ i) (hn i)
  have zero (i) : c.Joint c.t (e.X i 0) (e.Q i 0) := by
    simpa only [arc_zero] using e.along.self_of_nhds i
  have eig (i) (j n : ℕ) (hj : j+n ≤ c.s+1) :
      ∀ᶠ z in 𝓝 (0:ℂ), c.fused (0,z) j n *ᵥ e.X i 0 =
        (d i).f j (j+n) (0,z) • e.X i 0 :=
    c.spectral_action (x:=e.X i) (e.aQ i) (hn i) (zero i) j n hj
  have ea (i) : ∀ᶠ z in 𝓝 (0:ℂ), c.A z *ᵥ e.X i 0 = (d i).f 0 c.s (0,z) • e.X i 0 := by
    simpa only [A,zero_add] using eig i 0 c.s (by omega)
  have eb (i) : c.Bstar *ᵥ e.X i 0 = (d i).f 1 (c.s+1) 0 • e.X i 0 := by
    have he := (eig i 1 c.s (by omega)).self_of_nhds
    rw [Nat.add_comm 1] at he
    exact he
  have ec (i) : ∀ᶠ z in 𝓝 (0:ℂ), c.C z *ᵥ e.X i 0 = (d i).f 1 c.s (0,z) • e.X i 0 := by
    simpa only [C,show 1+(c.s-1) = c.s by omega] using eig i 1 (c.s-1) (by omega)
  have em (i) : ∀ᶠ z in 𝓝 (0:ℂ), c.M z *ᵥ e.X i z = (d i).M z • e.X i z :=
    c.M_action (x:=e.X i) (e.aQ i) (hn i) (e.aX i) (e.along.mono fun _ h => h i)
  have span : Submodule.span ℂ (Set.range fun i => e.X i 0) = ⊤ := by
    simp only [e.X0]
    exact c.basis_span V
  have h := Resonance.diagonal (d:=d) (x:=e.X) (A:=c.A) (B:=c.Bstar) (C:=c.C) (M:=c.M)
    (h:=c.h 0 0) (hs:=c.h 0 c.s) (m:=c.m) (J:=logSlope c.base) (ν:=c.lambda)
    span (fun i j => (e.aX i j).differentiableAt)
    (fun i j => (c.a_A i j).differentiableAt) (fun i j => (c.a_C i j).differentiableAt)
    (fun i j => (c.a_M i j).differentiableAt) ea eb ec em
    (fun _ => ⟨rfl,rfl,c.U_zero,rfl,c.lambda_eq⟩)
  refine ⟨h.1,?_,h.2.2⟩
  intro i
  have ht : (Selection.equation c.per c.L c.N c.t c.b c.d (f i)).TQ (c.poly (e.Q i 0)) := by
    rw [e.Q0,← c.poly_eval c.t (f i)]
    exact (hf.fixed i).2.2.1
  have hp : c.product (f i) =
      (d i).f 0 c.s 0 * (d i).f 1 (c.s+1) 0 / (c.h 0 0 * c.h 0 c.s) :=
    c.product_sum (a:=e.Q i) ht (e.aQ i) (hn i)
  have hP : logSlope (d i).Q = c.P (a i) :=
    (c.logSlope_Q (e.Q i) (e.aQ i) (hn i)).trans (congrArg c.P (e.Q0 i))
  have hi := h.2.1 i
  rw [e.X0,← hp,hP] at hi
  exact hi

theorem selected_nonresonant (V : c.Choice)
    (hn : Nonresonant c.per c.L c.p c.s c.t c.b c.d)
    (hr : ∀ i, c.RegularAt (V.q i) c.w) :
    c.Conclusion V.B V.τ V.q :=
  c.axis_at_angle (V.chosen.1 hn) hr

theorem Conclusion.transfer {c : Model} {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (h : c.Conclusion V f a) (hm : c.m = 1) (S : c.Choice) :
    c.Conclusion S.B S.τ S.q := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i
  rw [h.2.2 hm,zero_mulVec,hm,sub_self,zero_mul,zero_mul,zero_smul]

def observe (w : ℂ) (hw : w.re ≠ 0) : Model := { c with w := w, hw := hw }

open MeasureTheory

theorem selected_ae (S : c.Choice) (hR : Rellich c.Site)
    (μ : Measure ℂ) [NullSingletonClass μ] :
    ∀ᵐ w ∂μ, ∀ hw : w.re ≠ 0, (c.observe w hw).Conclusion S.B S.τ S.q := by
  by_cases hn : Nonresonant c.per c.L c.p c.s c.t c.b c.d
  · filter_upwards [c.regular_ae S.joint μ] with w hw hu
    exact (c.observe w hu).selected_nonresonant S hn hw
  obtain ⟨V,f,a,hf⟩ := Selection.select_angle (L:=c.L) (M:=c.N) hR c.hn c.per c.b c.d
  filter_upwards [c.regular_ae hf.fixed μ] with w hw hu
  exact ((c.observe w hu).axis_at_angle hf hw).transfer ((c.observe w hu).resonance_m hn) S

#print axioms XXZ.StringsIX.Resonance.Model.axis_at_angle
#print axioms XXZ.StringsIX.Resonance.Model.selected_nonresonant
#print axioms XXZ.StringsIX.Resonance.Model.selected_ae
end Model
end XXZ.StringsIX.Resonance
end

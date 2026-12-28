import Bridge.StepsAngleRes
import Bridge.Rational
import Bridge.TermActual
import Bridge.ImpSource

/-! Fixed boundary, varying angle before the boundary limit in §5.3.
Uses Bridge.Steps and the finite-chain identities in StringsIX. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Smooth (mulC)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff AtAngle Nonresonant)
open Gibbs.Bond (pressure)

open XXZ.StringsIX.Resonance (derivM)
variable {c : XXZ.StringsIX.Resonance.Model}

/-- The cleared identity includes points where division is impossible. -/
theorem angle_identity {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (h : AtAngle c.per c.L c.N c.t c.b c.d V f q) :
    c.Pointwise V f q ∧
    (∀ i, (∃ g, c.MBranch (V i).ofLp g ∧ g 0 = 1 + c.m ∧
      deriv g 0 = c.element V i (derivM c.M)) ∧
      Matrix.mulVec (derivM c.M) (V i).ofLp = c.element V i (derivM c.M) • (V i).ofLp) ∧
    (∀ i, c.poly (q i) (c.w - Complex.I * c.t) ≠ 0 →
      Matrix.mulVec c.op (V i).ofLp = ((1 - c.m) * c.product (f i) * c.P (q i)) • (V i).ofLp) := by
  have e := c.angle_pointwise h
  exact ⟨e, c.angle_M_derivative h, c.eigenvalue e⟩

/-- Equation (5.18) at the fixed boundary. -/
theorem angle_returns {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
    {b z ν : ℝ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
    {q : ∀ L, Coeff L (m L)} (hs : c.strip)
    (hF : ∀ L, AtAngle c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) : Tendsto (fun L => ∫⁻ i, ‖c.dValue m V L i / (c.multiplicity * (L:ℂ)) -
      ((c.withLength m L).m * c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t))‖ₑ
        ∂gibbs c.per c.t c.b c.d V b L) atTop (𝓝 0) :=
  mean_of_vanishing (hs.centered (clusters b z _) (fun L => (hF L).fixed) hν hν' hn hz)

open XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.Resonance.Opp.Primitive

/-- For every reduced angle recover the terminal index from the physical
model itself. No terminal data or limit law is an input. -/
theorem terminal_at_angle {α : ℝ} (hs : c.strip) (ha : c.t = π * α)
    (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ J, Complete α J ∧ c.s = Src.dimD α J ∧
      ∀ b z : ℝ, ∀ u ∈ band (π / c.s),
        returns c b z u = (((c.s:ℝ)/2 : ℝ):ℂ) *
          ∫ y : ℝ, (WE α J b z y : ℂ) * Complex.tanh (((c.s:ℝ)/2 : ℝ) * (u-y)) := by
  have hα : α = c.p / c.s := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr c.hs.ne')).mpr
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [← c.hp, ha]; ring
  obtain ⟨J, _, hc, _, _, hsJ, _, he⟩ := Rational.model_of hs.1 hα h0 h
  have eq := he.symm.trans hsJ
  exact ⟨J, hc, eq, fun b z => Rows.returns524_actual hc hs ha eq b z⟩

private theorem limit_line {ι : Type} [Fintype ι] (y : ι → ℂ) (hy : y ≠ 0)
    {A : ℂ → Matrix ι ι ℂ} {ev : ℂ → ℂ} (hA : ContinuousAt A 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Matrix.mulVec (A z) y = ev z • y) :
    ∃ lam : ℂ, Matrix.mulVec (A 0) y = lam • y ∧ Tendsto ev (𝓝[≠] 0) (𝓝 lam) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  let a := fun z => Matrix.mulVec (A z) y
  have ha : ContinuousAt a 0 := by
    have hv : Continuous (fun M : Matrix ι ι ℂ => Matrix.mulVec M y) := by fun_prop
    exact hv.continuousAt.comp' (f := A) hA
  let ell : ℂ → ℂ := fun z => a z j / y j
  have hc : ContinuousAt ell 0 := ((continuous_apply j).continuousAt.comp' (f := a) ha).div_const _
  have eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ell z = ev z := by
    filter_upwards [h] with z hz
    exact (div_eq_iff hj).mpr (congrFun hz j)
  refine ⟨ell 0, ?_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' eq⟩
  apply XXZ.StringsIX.Resonance.Model.at_zero (g := a) (h := fun z => ell z • y)
    ha (hc.smul continuousAt_const)
  filter_upwards [eq, h] with z he hz
  rw [he]; exact hz

/-- An eigenvalue at an evaluation zero is a limit. In particular this
assertion never interprets the singular quotient by division by zero. -/
theorem angle_diagonal {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (h : AtAngle c.per c.L c.N c.t c.b c.d V f q) (i : c.Site) :
    ∃ lam : ℂ, Matrix.mulVec c.op (V i).ofLp = lam • (V i).ofLp ∧
      Tendsto (fun z => (1 - (c.slide z).m) * (c.slide z).product (f i) *
        (c.slide z).P (q i)) (𝓝[≠] (0 : ℂ)) (𝓝 lam) := by
  let y := (V i).ofLp
  have hy : y ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)
  have hs := limit_line y hy (A := fun z => ((c.slide z).op : c.Mat))
    (ev := fun z => (1 - (c.slide z).m) * (c.slide z).product (f i) * (c.slide z).P (q i))
    c.cont_op ((c.punctured h).mono fun _ hz => hz.2.1 i)
  rw [c.op_at_center] at hs
  exact hs

/-- The terminal formula expressed at w itself. -/
theorem terminal_mu {α : ℝ} (hs : c.strip) (ha : c.t = π * α)
    (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ J, Complete α J ∧ c.s = Src.dimD α J ∧ ∀ b z : ℝ,
      c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      (((c.s:ℝ)/2 : ℝ):ℂ) * ∫ y : ℝ, (WE α J b z y : ℂ) *
        Complex.tanh (((c.s:ℝ)/2 : ℝ) * (c.w - π * Complex.I - y)) := by
  obtain ⟨J, hJ, he, hh⟩ := terminal_at_angle hs ha h0 h
  have hw : c.w ∈ central c.s := ⟨c.hw, hs.2⟩
  refine ⟨J, hJ, he, fun b z => ?_⟩
  have ht := hh b z _ (from_central hw)
  rw [returns_on c b z hw, show c.onStrip c.w hw.1 = c from rfl] at ht
  simpa only [coordinate, sub_eq_add_neg] using ht

#print axioms angle_diagonal
#print axioms terminal_mu
#print axioms angle_identity
#print axioms angle_returns
#print axioms terminal_at_angle
#print axioms ImpZ.insertion
end XXZ.AnnalsGibbs.TBA.Bridge.Steps

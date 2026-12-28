import StringsIX.SampleIXActionResonance
import StringsIX.SampleIXActionSequence
import StringsIX.CoreUnit

/-! Resonance in the real boundary parameter. The operator comes from
AxisPointwise. The sign is fixed by its factor 1 - m. The branch data
are precisely Prescribed, with no separate differentiability requirement
on eigenvectors, transfer eigenvalues, or Baxter coefficients. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

open Matrix
variable {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}

/-- Only coprimality of the rational angle is used from the strip
condition in the applications below. -/
theorem m_b_op_coprime (h : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f q)
    (hp : c.p.Coprime c.s) (hm : c.m = 1) (hn : ∀ i, c.poly (q i) (c.w-I*c.t) ≠ 0)
    (hd : ∀ i j : c.Site, DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).op i j) c.b) :
    c.op = 0 ∧ ∀ i,
      SampleIX.entryDeriv (fun x : ℝ => ({c with b := x} : Model).op) c.b *ᵥ (V i).ofLp =
      (-deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b *
        c.product (f i) * c.P (q i)) • (V i).ofLp := by
  obtain ⟨hb,rfl⟩ := h.2 (c.m_one_not_nonresonant hp hm)
  exact c.m_b_op_of_boundary_limit hb hm hn hd

theorem m_b_op_action (h : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f q)
    (hs : c.strip) (hm : c.m = 1) (hn : ∀ i, c.poly (q i) (c.w-I*c.t) ≠ 0)
    (hd : ∀ i j : c.Site, DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).op i j) c.b) (i : c.Site) :
    SampleIX.entryDeriv (fun x : ℝ => ({c with b := x} : Model).op) c.b *ᵥ (V i).ofLp =
      (-deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b *
        c.product (f i) * c.P (q i)) • (V i).ofLp :=
  (c.m_b_op_coprime h hs.1 hm hn hd).2 i

open scoped Matrix.Norms.Elementwise in
theorem m_b_op_deriv (h : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f q)
    (hs : c.strip) (hm : c.m = 1) (hn : ∀ i, c.poly (q i) (c.w-I*c.t) ≠ 0)
    (hd : ∀ i j : c.Site, DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).op i j) c.b) (i : c.Site) :
    deriv (fun x : ℝ => ({c with b := x} : Model).op) c.b *ᵥ (V i).ofLp =
      (-deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b *
        c.product (f i) * c.P (q i)) • (V i).ofLp := by
  have hD := (SampleIX.hasDerivAt_entries (a:=c.b) (m:=c.Site) (n:=c.Site)
    (fun x : ℝ => ({c with b := x} : Model).op) hd).deriv
  exact (congrArg (fun A : c.Mat => A *ᵥ (V i).ofLp) hD).trans
    (c.m_b_op_action h hs hm hn hd i)

/-- The normalized derivative, with the derivative of 1 - m in the
denominator, acts by the desired product at resonance. -/
theorem m_b_op_normalized (h : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f q)
    (hs : c.strip) (hm : c.m = 1) (hn : ∀ i, c.poly (q i) (c.w-I*c.t) ≠ 0)
    (hd : ∀ i j : c.Site, DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).op i j) c.b) (i : c.Site) :
    ((-deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b)⁻¹ •
      SampleIX.entryDeriv (fun x : ℝ => ({c with b := x} : Model).op) c.b) *ᵥ (V i).ofLp =
      (c.product (f i) * c.P (q i)) • (V i).ofLp := by
  rw [Matrix.smul_mulVec,c.m_b_op_action h hs hm hn hd i,smul_smul,mul_assoc,
    inv_mul_cancel_left₀ (neg_ne_zero.mpr (c.m_b_deriv_ne hs.1 hm))]

#print axioms XXZ.StringsIX.Resonance.Model.m_b_op_coprime
#print axioms XXZ.StringsIX.Resonance.Model.m_b_op_action
#print axioms XXZ.StringsIX.Resonance.Model.m_b_op_deriv
#print axioms XXZ.StringsIX.Resonance.Model.m_b_op_normalized
end XXZ.StringsIX.Resonance.Model
end

import AFGPeriodic
import AFGRotate

/-! Proposition 2.6, open chain. Use the product form of both K matrices
with the full prefactor of the double-row transfer matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Step61.Site.Fusion.Spin.Pass (Bits)
open Finset
variable {t a b : ℝ} {M L : ℕ} {q : Fin (M+1) → ℂ} {τ s c v : ℂ → ℂ}
  {e : Lim.Ends} {x : State L} {z : ℂ}

open Inversion.Reorder.Fusion
open Complex (I)
variable {g : ℝ}

def openTransfer (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (m L : ℕ) (v : ℂ) :=
  openF s m η L v (boundary s c η b g m v)

private theorem open_ends (h : Weight s c) (sol : Bax.Solves (.op b g) s c (t*I) L τ q)
    (i : ℤ) (m : ℕ)
    (hx : ∀ᶠ w in 𝓝[≠] (2:ℂ), op (openTransfer s c (t*I) b g m L (u (t*I) i w)) x =
      Inv.fusedT (.op b g) s c t L τ 0 (m+1) (2*u (t*I) i w) • x) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op (factor (.op b g) s c (t*I) i w •
      openTransfer s c (t*I) b g m L (u (t*I) i w)) x =
      F (.op b g) s c (t*I) L (Bax.poly s c q (.op b g)) i (i+↑(m+1)) w • x := by
  have hv : Differentiable ℂ (u (t*I) i) := by unfold u; fun_prop
  have ha : Entries (fun w => openTransfer s c (t*I) b g m L (u (t*I) i w)) :=
    entries_open h.ds hv m L (t*I) (A:=fun w => boundary s c (t*I) b g m (u (t*I) i w))
      (h.meromorphic_boundary hv _ b g m)
  exact h.action sol i m ha hx z

private theorem open_hyperbolic_eq (t b g : ℝ) (m L : ℕ) {v : ℂ} (hv : v.re ≠ 0) :
    openTransfer Complex.sinh Complex.cosh (t*I) b g m L v =
      (Inversion.Reorder.Fusion.Ends.mk t b g).fused L v 0 m := by
  let e := Inversion.Reorder.Fusion.Ends.mk t b g
  have hη : (t:ℂ)*I = e.η := mul_comm _ _
  rw [openTransfer,hη,hyperbolic_boundary e hv,Inversion.Reorder.Fusion.Ends.fused,
      Inversion.Reorder.Fusion.Ends.u_zero]
  rfl

private theorem open_rational_eq (b g : ℝ) (m L : ℕ) {v : ℂ} (hv : v.re ≠ 0) :
    openTransfer id (fun _ => 1) ((1:ℝ)*I) b g m L v =
      (RatEnds.mk b g).fused L v 0 m := by
  rw [openTransfer,Complex.ofReal_one,one_mul,rational_boundary (RatEnds.mk b g) hv,
      RatEnds.fused,RatEnds.fusedZ,RatEnds.u_zero]
  simp only [openF,RatEnds.transferZ,rowZ_zero]
  rfl

private theorem open_sine_eq (t b g : ℝ) (m L : ℕ) {v : ℂ}
    (hv : Real.sin (2*(v/I).im) ≠ 0) :
    openTransfer Complex.sin Complex.cos (t*I) b g m L v =
      Complex.I^(2*L+1) • (SineEnds.mk t b g).fused L (v/I) 0 m := by
  have hh := open_rotate t b g m L (v/I)
  have hb := sine_boundary (SineEnds.mk t b g) (v:=v/I) hv m
  simp only [SineEnds.η] at hb
  rw [div_mul_cancel₀ _ Complex.I_ne_zero,hb] at hh
  rw [SineEnds.fused,SineEnds.u_zero]
  exact hh

theorem open_hyperbolic (hx : (Inversion.Reorder.Fusion.Ends.mk t b g).Eigen L x τ)
    (sol : Bax.Solves (.op b g) Complex.sinh Complex.cosh (t*I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op (factor (.op b g) Complex.sinh Complex.cosh (t*I) i w •
      openTransfer Complex.sinh Complex.cosh (t*I) b g m L (u (t*I) i w)) x =
      F (.op b g) Complex.sinh Complex.cosh (t*I) L (Bax.poly Complex.sinh Complex.cosh q
        (.op b g)) i (i+↑(m+1)) w • x := by
  refine open_ends sinh_weight sol i m ?_ z
  filter_upwards [at_two t i] with w hw
  let e := Inversion.Reorder.Fusion.Ends.mk t b g
  have he := e.fused_eigen hw.1 hx 0 m (e.initial hw.1 L 0) (fun j _ => e.full_step hw.1 L 0 j)
  rw [open_hyperbolic_eq t b g m L hw.1,he,Bridge.spec_op,Nat.zero_add]

theorem open_rational (hx : (RatEnds.mk b g).Eigen L x τ)
    (sol : Bax.Solves (.op b g) id (fun _ => 1) ((1:ℝ)*I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op (factor (.op b g) id (fun _ => 1) ((1:ℝ)*I) i w •
      openTransfer id (fun _ => 1) ((1:ℝ)*I) b g m L (u ((1:ℝ)*I) i w)) x =
      F (.op b g) id (fun _ => 1) ((1:ℝ)*I) L (Bax.poly id (fun _ => 1) q
        (.op b g)) i (i+↑(m+1)) w • x := by
  refine open_ends rational_weight sol i m ?_ z
  filter_upwards [at_two 1 i] with w hw
  have he := (RatEnds.mk b g).fused_eigen hw.1 hx 0 m
  rw [open_rational_eq b g m L hw.1,he,Bridge.spec_op_id,Nat.zero_add]

theorem open_sine
    (hx : ∀ v, ((SineEnds.mk t b g).sineMatrix L v).mulVec x.ofLp = τ v • x.ofLp)
    (sol : Bax.Solves (.op b g) Complex.sin Complex.cos (t*I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op (factor (.op b g) Complex.sin Complex.cos (t*I) i w •
      openTransfer Complex.sin Complex.cos (t*I) b g m L (u (t*I) i w)) x =
      F (.op b g) Complex.sin Complex.cos (t*I) L (Bax.poly Complex.sin Complex.cos q
        (.op b g)) i (i+↑(m+1)) w • x := by
  let e := SineEnds.mk t b g
  have hx' : e.Eigen L x (SineEnds.rescale L τ) := by
    intro v
    have hh := hx (v*I)
    rw [e.sineMatrix_mul_I, Matrix.smul_mulVec] at hh
    rw [SineEnds.rescale,← smul_smul,← hh,inv_smul_smul₀ (pow_ne_zero _ Complex.I_ne_zero)]
  refine open_ends sin_weight sol i m ?_ z
  filter_upwards [at_two t i] with w hw
  have he := e.fused_eigen hw.2.2 hx' 0 m (e.initial hw.2.2 L 0)
    (fun j _ => e.full_step hw.2.2 L 0 j)
  have hs := Bridge.spec_op_sin t b g L (u (t*I) i w / I) τ 0 (m+1)
  rw [Nat.zero_add,mul_assoc,div_mul_cancel₀ _ Complex.I_ne_zero] at hs
  rw [open_sine_eq t b g m L hw.2.2,hs]
  simp only [op,map_smul,smul_apply] at he ⊢
  rw [he,smul_smul]

#print axioms open_hyperbolic
#print axioms open_rational
#print axioms open_sine
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end

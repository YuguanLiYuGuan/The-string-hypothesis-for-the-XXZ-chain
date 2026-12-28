import AFHBasis
import AFGScalar

/-! Proposition 2.6 at every level of the homogeneous joint frame.
The two rows of the open chain are in manuscript order throughout
the conclusions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Matrix
variable {L M : ℕ}
open Complex (I)
open scoped ComplexConjugate
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open Gibbs.Bond (liftVector)
open XXZ.Annals55.BetheFrame (Hom transfer_zero equation_zero)
variable {V : Frame L M} {f : Values L M} {q : Coeff L M}
  {t b g : ℝ} {z : ℂ} {per : Bool}

open Inversion.Reorder.Fusion
open XXZ.Annals55.BetheFrame (s_one hom_one)

/-- Periodic b = φ. Open b = g₊, g = g₋. The level is j = i + m + 1. -/
def paperMatrix (per : Bool) (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ)
    (L : ℕ) (i : ℤ) (m : ℕ) (w : ℂ) : Product.Physical L :=
  if per then (Q.twist b)^(-i-(m:ℤ)) • traceF s m η b L (u η i w)
  else factor (.op b g) s c η i w • paperOpen s c η b g m L (u η i w)

theorem paper_zero {s : ℂ → ℂ} (h : s 0 = 0) (per : Bool) (c : ℂ → ℂ)
    (η : ℂ) (b g : ℝ) (L : ℕ) (i : ℤ) (w : ℂ) :
    paperMatrix per s c η b g L i 0 w =
      edge (Bridge.ends per b g) s c η L i w • (1 : Product.Physical L) := by
  cases per
  · have he := congrArg reflect (open_zero h c η b g L i w)
    rw [reflect_smul,reflect_smul,show reflect (1 : Product.Physical L) = 1 from
      Matrix.submatrix_one_equiv _] at he
    rw [paperMatrix,ite_eq_right (by decide),← reflect_fused]
    exact he
  · exact periodic_zero h c η b L i w

def paperAction (per : Bool) (s c : ℂ → ℂ) (t b g : ℝ) (V : Frame L M)
    (q : Coeff L M) : Prop :=
  ∀ (k : Sector L M) (i : ℤ) (m : ℕ) (p : ℂ), ∀ᶠ w in 𝓝[≠] p,
    op (paperMatrix per s c (t*I) b g L i m w) (liftVector (spinBasis V k)) =
      F (Bridge.ends per b g) s c (t*I) L (Bax.poly s c (q k) (Bridge.ends per b g))
        i (i+↑(m+1)) w • liftVector (spinBasis V k)

private theorem open_action {s c : ℂ → ℂ}
    (h : ∀ (k : Sector L M) (i : ℤ) (m : ℕ) (p : ℂ), ∀ᶠ w in 𝓝[≠] p,
      op (factor (.op b g) s c (t*I) i w • openTransfer s c (t*I) b g m L (u (t*I) i w))
        (flipState (liftVector (spinBasis V k))) =
      F (.op b g) s c (t*I) L (Bax.poly s c (q k) (.op b g)) i (i+↑(m+1)) w •
        flipState (liftVector (spinBasis V k))) : paperAction false s c t b g V q := by
  intro k i m p
  filter_upwards [h k i m p] with w hw
  have hh := flip_fused hw
  rw [reflect_smul,reflect_fused] at hh
  exact hh

private theorem grid_shift (t : ℝ) : (Twisted.grid t).η = (t:ℂ)*I := mul_comm _ _

theorem action_hyperbolic (h : Hom per (Energy.chain L) 1 t b g V f q) :
    paperAction per Complex.sinh Complex.cosh t b g V q := by
  have hc : Limit.c 1 = Complex.cosh := by funext v; simp [Limit.c]
  have sol := solves_basis h
  rw [s_one,hc] at sol
  cases per
  · refine open_action fun k => open_hyperbolic (t:=t) (b:=b) (g:=g) (τ:=f k) ?_ (sol k)
    intro v
    have he := open_lift_flip h k v
    have h₁ (x : ℝ) : Limit.ratio 1 t x * 1⁻¹ = Open.ratio t x := by
      unfold Limit.ratio Open.ratio
      rw [s_one,inv_one,mul_one]
    rw [Energy.op_full_scale one_ne_zero,h₁,h₁,inv_one,one_pow,one_smul,one_mul,one_mul] at he
    exact he
  · intro k i m p
    have hi := (hom_one (per:=true) |>.mp h).periodic_line k
    have he := periodic_hyperbolic hi (sol k) i m p
    rw [grid_shift] at he
    exact he

theorem action_sine (h : Hom per (Energy.chain L) I t b g V f q) :
    paperAction per Complex.sin Complex.cos t b g V q := by
  have sol := solves_basis h
  rw [Limit.s_I,Limit.c_I] at sol
  cases per
  · refine open_action fun k => open_sine (t:=t) (b:=b) (g:=g) (τ:=f k) ?_ (sol k)
    intro v
    unfold SineEnds.sineMatrix
    rw [Bridge.ratio_even,Bridge.ratio_even,Bridge.opFull_even]
    exact open_lift_flip h k v
  · intro k i m p
    have hi : Twisted.Trig.Eigen t b (liftVector (spinBasis V k)) (f k) := by
      intro v
      rw [Twisted.Trig.basic]
      exact WithLp.ofLp_injective 2 (Bridge.lift_per (periodic_joint h) k v)
    have he := periodic_sine hi (sol k) i m p
    rw [grid_shift] at he
    exact he

theorem action_rational (h : Hom per (Energy.chain L) 0 1 b g V f q) :
    paperAction per id (fun _ => 1) 1 b g V q := by
  have sol := solves_basis h
  rw [Limit.s_zero,Limit.c_zero] at sol
  cases per
  · refine open_action fun k => open_rational (b:=b) (g:=g) (τ:=f k) ?_ (sol k)
    intro v
    have he := open_lift_flip h k v
    rw [Complex.ofReal_one,mul_one] at he
    exact he
  · intro k i m p
    have hi : Twisted.Linear.Eigen b (liftVector (spinBasis V k)) (f k) := by
      intro v
      rw [Twisted.Linear.basic]
      have he := Bridge.lift_per (periodic_joint h) k v
      rw [Complex.ofReal_one,mul_one] at he
      exact WithLp.ofLp_injective 2 he
    have he := periodic_rational hi (sol k) i m p
    simpa only [paperMatrix,ite_true,Bridge.ends,Complex.ofReal_one,one_mul] using he

#print axioms paper_zero
#print axioms action_hyperbolic
#print axioms action_sine
#print axioms action_rational
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end

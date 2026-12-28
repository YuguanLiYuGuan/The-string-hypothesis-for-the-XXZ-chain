import StringsIX.OppBulk
import StringsIX.OppFiniteLimit
import StringsIX.LinEntries
import AnnalsGibbs.DVIIIResult

/-!
The thermal mean d_D(ζ; b, z) for Δ ≥ 1 ((3.12), 04_inversion.tex:282-298).

For |Δ| < 1 the function d_D is `Opp.General.dLimit` (`StringsIX.OppStrictConvergence`), the limit of the thermal mean per
site of the derivative of the double transfer matrix in the difference of its two arguments, contracted with the scalar line
of the two auxiliary spaces.  This module contains the same definition for Δ > 1 and Δ = 1.

* `passR`, `traceR`, `closedR`, `finiteR`, `centreR`: a matrix-product operator with a displacement, its derivative closed by a
  line e and a dual line f, the mean per site at the length n, and the same mean in the infinite chain (a series of local terms).
* `localF`, `lineF`, `dualF`: the local matrices of the two passes at u + η + s/4 and u - s/4, the scalar line and its
  normalized trace dual, for a weight φ (sinh, sin or the identity) in place of sinh.
* `dSin`: d_D for Δ = cosh t > 1, with the hyperbolic weight at the real value η = t.  The arguments of the two transfer
  matrices are v = -(iζ + Dt)/2, so dv/dζ = -i/2, and the factor is -i.
* `dRat`: d_D for Δ = 1, with the rational weight and η = i, at u = (ζ - Di)/2.
* `finiteSin`, `finiteRat`: the means at the length L.  Their limits are `dSin`, `dRat` (`Bridge.AxisSplitLimit`).
-/

set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open Matrix Finset
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open AnnalsGibbs.Product (Physical join order)
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Gibbs.Centered
open StringsIX.Resonance (derivM)
open StringsIX.Resonance.Opp (chainK path transport diffF Aux)
open StringsIX.Resonance.Model (Letter blockMean)

/-! ### Matrix-product operators with a displacement -/

section Pass
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ)

/-- The ordered product of the local matrices H(·, s) along n sites, as an operator on the n sites. -/
def passR (n : ℕ) (r : Bool) (s : ℂ) (i j : ι) : Physical n := Matrix.of fun x y => chainK H (path r x y) s i j

/-- The derivative of the pass in the displacement at s = 0. -/
def derR (n : ℕ) (r : Bool) (i j : ι) : Physical n := derivM fun s => passR H n r s i j

/-- The derivative of the pass applied to the line e. -/
def colR (n : ℕ) (i : ι) : Physical n := ∑ j, e j • derR H n false i j

/-- The pass at s = 0 contracted with the dual line f on its left index. -/
def rowR (n : ℕ) (j : ι) : Physical n := ∑ i, f i • passR H n false 0 i j

/-- The derivative of the pass closed by e and f. -/
def traceR (n : ℕ) : Physical n := ∑ i, f i • colR H e n i

/-- The pass closed by e and f at the displacement s. -/
def closedR (n : ℕ) (s : ℂ) : Physical n := ∑ i, f i • ∑ j, e j • passR H n false s i j

/-- The derivative at the first site, followed by k sites of the pass. -/
def respR (k : ℕ) : Physical (k+1) :=
  transport (Nat.add_comm 1 k) (∑ i, join false (colR H e 1 i) (rowR H f k i))

/-- The thermal mean per site of the derivative of the closed pass, for n sites with free ends. -/
def finiteR (b z Δ : ℝ) (n : ℕ) : ℂ := mean (freeExponent b z Δ n) (traceR H e f n) / (n:ℂ)

/-- The same mean in the infinite chain, the sum of the means of the increments of `respR`. -/
def centreR (b z Δ : ℝ) : ℂ := blockMean (diffF (respR H e f)) b z Δ

end Pass

/-! ### The double pass for a general weight -/

section Weight
variable (φ : ℂ → ℂ) (M : ℕ) (η : ℂ)

/-- The L-operator of spin M/2 with the weight φ; it is `Spin.L` for φ = sinh and `Product.Rational.L` for the identity. -/
def locF (v : ℂ) : Matrix (State M) (State M) ℂ := Matrix.of fun q r =>
  (φ (v + ((M - depth q : ℕ):ℂ)*η) * if q = r then 1 else 0) + φ ((depth q : ℂ)*η) * if opposite q = r then 1 else 0

/-- Its blocks in the physical spin 1/2. -/
def blockF (v : ℂ) (a b : Bool) : EndSpace M := Matrix.of fun i j => locF φ M η v (i,a) (j,b)

/-- The scalar of the double pass at u. -/
def scalarF (u : ℂ) : ℂ := φ (u + ((M+1:ℕ):ℂ)*η) * φ u

/-- The local matrix of the double pass at u + η + s/4 and u - s/4, divided by its scalar at s = 0. -/
def localF (u : ℂ) (a : Letter) (s : ℂ) : Matrix (Aux M) (Aux M) ℂ :=
  (scalarF φ M η u)⁻¹ • ∑ c : Bool, Pass.pair (blockF φ M η (u+η+s/4) a.1 c) (blockF φ M η (u-s/4) c a.2)

/-- The coefficients of the scalar line. -/
def ampF (j : ℕ) : ℂ := ∏ l ∈ range j, -φ (((l+1:ℕ):ℂ)*η) / φ (((M-l:ℕ):ℂ)*η)

/-- The scalar line of the two auxiliary spaces. -/
def lineF (i : Aux M) : ℂ := if i.1.val + i.2.val = M then ampF φ M η i.1.val else 0

/-- Its trace dual, normalized by ∑ i, dualF i * lineF i = 1. -/
def dualF (i : Aux M) : ℂ := if i.1.val + i.2.val = M then (((M:ℂ)+1) * ampF φ M η i.1.val)⁻¹ else 0

theorem localF_sinh (u : ℂ) (a : Letter) (s : ℂ) :
    localF Complex.sinh M η u a s = StringsIX.Resonance.Opp.localK M η u (Spin.scalar M η u) a s := rfl

end Weight

/-! ### d_D for Δ > 1 and Δ = 1 -/

/-- The quantum integers sinh(jt) for t > 0 do not vanish. -/
theorem sine_interior {t : ℝ} (ht : 0 < t) (M : ℕ) : Product.ScalarQuotient.Interior (M+1) (t:ℂ) :=
  fun j hj hk => Product.Sine.reg (M+1) ht j hj (by omega)

variable {Δ : ℝ}

/-- The mean per site at the length L for Δ > 1. -/
def finiteSin (hΔ : 1 < Δ) (b z : ℝ) (D : ℕ) (ζ : ℂ) (L : ℕ) : ℂ :=
  -Complex.I * StringsIX.Resonance.Opp.finiteMean (sine_interior (Real.arcosh_pos hΔ) (D-2)) b z Δ L
    (Product.Sine.pt (D-2+1) (Real.arcosh Δ) ζ.re ζ.im)

/-- d_D(ζ; b, z) for Δ > 1. -/
def dSin (hΔ : 1 < Δ) (b z : ℝ) (D : ℕ) (ζ : ℂ) : ℂ :=
  -Complex.I * StringsIX.Resonance.Opp.centre (sine_interior (Real.arcosh_pos hΔ) (D-2))
    (Product.Sine.pt (D-2+1) (Real.arcosh Δ) ζ.re ζ.im) b Δ z

/-- The mean per site at the length L for Δ = 1. -/
def finiteRat (b z : ℝ) (D : ℕ) (ζ : ℂ) (L : ℕ) : ℂ :=
  finiteR (localF id (D-1) Complex.I ((ζ - D*Complex.I)/2)) (lineF id (D-1) Complex.I) (dualF id (D-1) Complex.I) b z 1 L

/-- d_D(ζ; b, z) for Δ = 1. -/
def dRat (b z : ℝ) (D : ℕ) (ζ : ℂ) : ℂ :=
  centreR (localF id (D-1) Complex.I ((ζ - D*Complex.I)/2)) (lineF id (D-1) Complex.I) (dualF id (D-1) Complex.I) b z 1

end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end

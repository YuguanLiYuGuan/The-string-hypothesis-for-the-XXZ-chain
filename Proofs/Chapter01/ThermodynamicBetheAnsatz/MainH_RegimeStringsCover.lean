import AnnalsGibbs.ClaudeTBAAsgA

/-!
Theorem A, 01_statement.tex, l. 122-156: the objects in its statement, written out for the three ranges of the anisotropy.

`Regime` is the table of l. 40-54; its three lines are `rational` (Δ = 1), `trigonometric` (Δ > 1) and `hyperbolic` (0 ≤ Δ < 1).
A chain has L = n + 2 sites, n = 0, 1, 2, …, and the boundary terms `Bdry`.  A sample ω of the law P_n is a joint eigenline, and
w_n(ω) are the roots of its projective Baxter polynomial, for open chains with both lifts.  The inputs from the finite chain are
Lemma 2.1, `ConjInv`, the number of the roots, `RootNumber` (proved for the sectors of the chain, `rootNumber_sector` in
`ClaudeTBAMainIb`), and (3.15), `Limit315A` and `Limit315B`, with the functions I_D of (3.16), `NormalData`; for rational α also
(5.23), `Limit523` in `ClaudeTBAMainH3`.  The conclusions are `RootsConverge` for (i) and `StringsCover` for (ii).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The table of 01_statement.tex, l. 40-54, and the ends of the chain -/

/-- A line of the table: the functions 𝗌(v) = φ(2v) and 𝖼 = 𝗌′, the number t with η = it, the period p of the rapidity w ∈ ℂ/pℤ,
the points E at infinity of ℂ/pℤ, the factor `atE e w` of Q(w) for a root at the end e, complex conjugation on E, the set X of the
real centres (for ℝ/2πℤ the representatives 0 < x ≤ 2π), and the set Xo of the centres of physical roots for open ends. -/
structure Regime where
  s : ℂ → ℂ
  c : ℂ → ℂ
  t : ℝ
  p : ℂ
  E : Type
  atE : E → ℂ → ℂ
  conjE : E → E
  X : Set ℝ
  Xo : Set ℝ

/-- Δ = 1: φ(w) = w/2, t = 1, w ∈ ℂ, 𝒳 = ℝ; a root at infinity contributes the factor 1. -/
def rational : Regime :=
  ⟨fun v => v, fun _ => 1, 1, 0, Unit, fun _ _ => 1, id, univ, Ioi 0⟩

/-- Δ > 1: φ(w) = sin(w/2), t = arcosh Δ, w ∈ ℂ/2πℤ, 𝒳 = ℝ/2πℤ; `true` is the end +i∞ with the factor e^{iw/2}, `false` is
the end -i∞ with the factor e^{-iw/2}. -/
def trigonometric (Δ : ℝ) : Regime :=
  ⟨Complex.sin, Complex.cos, Real.arcosh Δ, ((2 * π : ℝ) : ℂ), Bool,
    fun e w => Complex.exp (if e then Complex.I * w / 2 else -(Complex.I * w / 2)), (!·), Ioc 0 (2 * π), Ioo 0 π⟩

/-- 0 ≤ Δ < 1, Δ = cos πα: φ(w) = sinh(w/2), t = πα, w ∈ ℂ/2πiℤ, 𝒳 = ℝ; `true` is the end Re w = +∞ with the factor e^{-w/2},
`false` is the end Re w = -∞ with the factor e^{w/2}. -/
def hyperbolic (α : ℝ) : Regime :=
  ⟨Complex.sinh, Complex.cosh, π * α, ((2 * π : ℝ) : ℂ) * Complex.I, Bool,
    fun e w => Complex.exp (if e then -(w / 2) else w / 2), id, univ, Ioi 0⟩

/-- The boundary terms of (1.1) for all lengths L after the transformations of l. 30-37: a periodic chain with the twist angle
φ_L, or an open chain with g_± = h_±/J, where g_± is replaced by -g_± at the lengths L with `rev L = true`.  In (1.1) the angle
φ_L does not depend on L; the conjugation by ∏_{2∣j}σ_j^z changes it to φ + πL, and spin reversal changes the signs of φ_L and
g_±. -/
inductive Bdry where
  | periodic (φ : ℕ → ℝ)
  | opened (gm gp : ℝ) (rev : ℕ → Bool)

/-- r = 1 for periodic and r = 2 for open chains, 01_statement.tex, l. 65. -/
def Bdry.r : Bdry → ℕ
  | .periodic _ => 1
  | .opened _ _ _ => 2

/-- The number g with the sign changed if `b` is true. -/
def turn (b : Bool) (g : ℝ) : ℝ := if b then -g else g

/-! ### Baxter polynomials and the finite sums (2.8) -/

namespace Regime
variable (R : Regime)

/-- The projective Baxter polynomial Q(w) = ∏_i φ(w - w_i), φ(w) = 𝗌(w/2), with the factor `atE e w` for a root at the end e. -/
def Q {m : ℕ} (r : Fin m → ℂ ⊕ R.E) (w : ℂ) : ℂ :=
  ∏ i, Sum.elim (fun x => R.s ((w - x) / 2)) (fun e => R.atE e w) (r i)

/-- (2.2): B(v) = b_-(v)b_+(v), b_±(v) = 𝖼(v) - 2g_±𝗌(v)/[1], [1] = 𝗌(η), η = it. -/
def B (gm gp : ℝ) (v : ℂ) : ℂ :=
  (R.c v - 2 * gm * R.s v / R.s (R.t * Complex.I)) * (R.c v - 2 * gp * R.s v / R.s (R.t * Complex.I))

/-- (2.7) for periodic chains: h_j = 𝔱^{-j}𝗌(u_j)^L with 𝔱 = e^{-iφ} and u_j = w/2 + jη. -/
def hTwist (φ : ℝ) (L j : ℕ) (w : ℂ) : ℂ :=
  (Complex.exp (-(φ * Complex.I)) ^ j)⁻¹ * R.s (w/2 + j * (R.t * Complex.I)) ^ L

/-- (2.7) for open chains: h_j = r_j𝗌(2u_j)𝗌(u_j)^{2L}/B(-u_j) with r_j = ∏_{l<j} B(u_l)/B(-u_l) and u_j = w/2 + jη. -/
def hField (gm gp : ℝ) (L j : ℕ) (w : ℂ) : ℂ :=
  (∏ l ∈ Finset.range j, R.B gm gp (w/2 + l * (R.t * Complex.I)) / R.B gm gp (-(w/2 + l * (R.t * Complex.I)))) *
    (R.s (2 * (w/2 + j * (R.t * Complex.I))) * R.s (w/2 + j * (R.t * Complex.I)) ^ (2*L)) /
    R.B gm gp (-(w/2 + j * (R.t * Complex.I)))

/-- The edge factors h_j(w) at the length L. -/
def h (L j : ℕ) (w : ℂ) : Bdry → ℂ
  | .periodic φ => R.hTwist (φ L) L j w
  | .opened gm gp rev => R.hField (turn (rev L) gm) (turn (rev L) gp) L j w

/-- (2.8): F_{ij} = Q_iQ_j Σ_{l=i}^{j-1} h_l/(Q_lQ_{l+1}), Q_l = Q(2u_l - η) = Q(w + (2l-1)it). -/
def F (e : Bdry) (L : ℕ) (Q : ℂ → ℂ) (i j : ℕ) (w : ℂ) : ℂ :=
  Q (w + ((2 * i - 1) * R.t : ℝ) * Complex.I) * Q (w + ((2 * j - 1) * R.t : ℝ) * Complex.I) *
    ∑ l ∈ Finset.Ico i j, R.h L l w e /
      (Q (w + ((2 * l - 1) * R.t : ℝ) * Complex.I) * Q (w + ((2 * l + 1) * R.t : ℝ) * Complex.I))

/-- The argument of 04_inversion.tex, l. 12-15: w = ζ - Dη with ζ = x + i(φ_D + y) at the point q = (x, y). -/
def arg (D : ℕ) (φ : ℝ) (q : ℝ × ℝ) : ℂ := q.1 + ((φ + q.2 - D * R.t : ℝ) : ℂ) * Complex.I

end Regime

/-! ### The input (3.15) -/

/-- (3.16) for the strip |y| < c: I(x,y) is harmonic for |y| < c, zero for y = 0, and π⁻¹∂_yI(x,0) = X(x). -/
structure NormalData (c : ℝ) (X : ℝ → ℝ) (I : ℝ → ℝ → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < c}
  zero : ∀ x, I x 0 = 0
  normal : ∀ x, HasDerivAt (I x) (π * X x) 0

section Law
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- N_n⁻¹ log|A_n(x,y)| → g(x,y), in measure for the product of the law P_n and area on compact subsets of the strip |y| < c:
for every compact set K in the strip and every ε > 0 the mean area of the set of points (x,y) ∈ K with A_n(x,y) = 0 or
|N_n⁻¹ log|A_n(x,y)| - g(x,y)| ≥ ε tends to zero.  The lines excluded in 04_inversion.tex, l. 17-20, x = 0 and on the circle
x ∈ πℤ, have area zero, so excluding them gives the same notion. -/
def LogLimit (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ) (c : ℝ) (A : ∀ n, Ω n → ℝ × ℝ → ℂ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ q ∈ K, |q.2| < c) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => ∫⁻ ω, volume {q ∈ K | A n ω q = 0 ∨ ε ≤ |Real.log ‖A n ω q‖ / N n - g q|} ∂P n) atTop (𝓝 0)

namespace Regime
variable (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry) {m : ∀ n, Ω n → ℕ} (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E)

/-- The first limit in (3.15) for the dimension D with the phase φ_D and the strip |y| < c: for A = F_{0D},
(rL)⁻¹ log|A| → H_0 + I_D(x,y), where H_0 = log|𝗌(w/2)| and w = x + i(φ_D + y) - iDt. -/
def Limit315A (D : ℕ) (φ c : ℝ) (I : ℝ → ℝ → ℝ) : Prop :=
  LogLimit P (fun n => e.r * (n+2)) c (fun n ω q => R.F e (n+2) (R.Q (w n ω)) 0 D (R.arg D φ q))
    fun q => Real.log ‖R.s (R.arg D φ q / 2)‖ + I q.1 q.2

/-- The second limit in (3.15): for B = F_{1,D+1}, (rL)⁻¹ log|B| → H_D - I_D(x,y), where H_D = log|𝗌(w/2 + Dη)|. -/
def Limit315B (D : ℕ) (φ c : ℝ) (I : ℝ → ℝ → ℝ) : Prop :=
  LogLimit P (fun n => e.r * (n+2)) c (fun n ω q => R.F e (n+2) (R.Q (w n ω)) 1 (D+1) (R.arg D φ q))
    fun q => Real.log ‖R.s (R.arg D φ q / 2 + D * (R.t * Complex.I))‖ - I q.1 q.2

/-- Lemma 2.1, Q(w̄) = \overline{Q(w)}: the roots are invariant under complex conjugation on ℂ/pℤ and its ends, with
multiplicities. -/
def ConjInv : Prop := ∀ n ω, ∃ σ : Equiv.Perm (Fin (m n ω)), ∀ i,
  (∀ x, w n ω i = .inl x → ∃ k : ℤ, w n ω (σ i) = .inl (starRingEnd ℂ x + k * R.p)) ∧
    ∀ a, w n ω i = .inr a → w n ω (σ i) = .inr (R.conjE a)

/-- The number of roots divided by rL tends to ν in probability. -/
def RootNumber (P : ∀ n, Measure (Ω n)) (e : Bdry) (m : ∀ n, Ω n → ℕ) (ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ |(m n ω : ℝ) / (e.r * (n+2) : ℕ) - ν|}) atTop (𝓝 0)

/-! ### Theorem A(i) -/

/-- (1.3): the root measure μ_L = (rL)⁻¹ Σ_i δ_{w_i} on ℂ, N = rL.  The roots at infinity are counted in `RootsConverge.ends`. -/
def rootMeasure (N : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) : Measure ℂ :=
  (N : ℝ≥0)⁻¹ • ∑ i, Sum.elim (fun x : ℂ => Measure.dirac x) (fun _ => 0) (r i)

/-- (1.6): the measure Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j(x)dx), x ∈ 𝒳. -/
def target {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) : Measure ℂ :=
  Measure.sum fun j => ∑ k ∈ Finset.Icc 1 (u j),
    ((volume.restrict R.X).withDensity fun x => ENNReal.ofReal (ρ j x)).map fun x : ℝ => x + (θ j k : ℂ) * Complex.I

/-- **Theorem A(i), (1.6)**: μ_L ⟹ μ in probability on ℂ/pℤ, and no mass escapes to infinity. -/
structure RootsConverge (μ : Measure ℂ) : Prop where
  /-- For every bounded continuous function F on ℂ/pℤ, ∫F dμ_L → ∫F dμ in probability. -/
  weak : ∀ F : ℂ → ℝ, Continuous F → (∃ C, ∀ x, |F x| ≤ C) → (∀ x, F (x + R.p) = F x) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω | ε ≤ |∫ x, F x ∂(R.rootMeasure (e.r * (n+2)) (w n ω)) - ∫ x, F x ∂μ|}) atTop (𝓝 0)
  /-- The number of roots at infinity divided by rL tends to zero in probability. -/
  ends : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω | ε ≤ ({i | ∃ a, w n ω i = .inr a}.ncard : ℝ) / (e.r * (n+2) : ℕ)}) atTop (𝓝 0)

/-! ### Theorem A(ii) -/

/-- The centres of physical roots: all of 𝒳 for periodic chains, x > 0 (0 < x < π on the circle) for open chains. -/
def centres : Bdry → Set ℝ
  | .periodic _ => R.X
  | .opened _ _ _ => R.Xo

/-- The root x + iy has the real part of a physical root, 01_statement.tex, l. 67-69. -/
def Phys (e : Bdry) (x : ℂ) : Prop := ∃ k : ℤ, x.re + k * R.p.re ∈ R.centres e

end Regime
end Law

/-- A choice of disjoint strings among m roots: `num` strings, the s-th of the type `typ s` with the real centre `cen s` and the
u_{typ s} ≥ 1 members `mem s 0`, `mem s 1`, …; no root is used twice. -/
structure Choice {ι : Type*} (u : ι → ℕ) (m : ℕ) where
  num : ℕ
  typ : Fin num → ι
  cen : Fin num → ℝ
  mem : ∀ s, Fin (u (typ s)) → Fin m
  pos : ∀ s, 1 ≤ u (typ s)
  inj : Function.Injective fun q : Σ s, Fin (u (typ s)) => mem q.1 q.2

open Classical in
/-- **Theorem A(ii)** for the strings S_n(ω) with the lengths u_j, the angles θ_{j,k} and the densities ρ_j. -/
structure Regime.StringsCover (R : Regime) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (e : Bdry)
    {m : ∀ n, Ω n → ℕ} (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E) {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ)
    (S : ∀ n ω, Choice u (m n ω)) : Prop where
  /-- With probability tending to one all centres are centres of physical roots, and every member is a physical root at a distance
  ≤ ε, modulo the period p, from its ideal position c + iθ_{j,k}. -/
  dev : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ¬ ∀ s, (S n ω).cen s ∈ R.centres e ∧ ∀ k, ∃ x,
    w n ω ((S n ω).mem s k) = .inl x ∧ R.Phys e x ∧
      ∃ l : ℤ, ‖x - ((S n ω).cen s + (θ ((S n ω).typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ ε}) atTop (𝓝 0)
  /-- The number of roots outside the strings is o(L) in probability; for open chains, r = 2, the mirror images -w of the physical
  roots w are not counted. -/
  rest : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ ({i | (∀ s k, (S n ω).mem s k ≠ i) ∧
    ¬ ∃ x, w n ω i = .inl x ∧ e.r = 2 ∧ R.Phys e (-x)}.ncard : ℝ) / (n+2 : ℕ)}) atTop (𝓝 0)
  /-- For every type j the centre measure L⁻¹ Σ_s δ_{c_s} converges weakly in probability to ρ_j dx on 𝒳 for periodic chains,
  and to 2ρ_j dx on x > 0 (0 < x < π on the circle) for open chains. -/
  cen : ∀ j, 1 ≤ u j → ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) → (∀ x, g (x + R.p.re) = g x) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω | ε ≤ |(∑ s, if (S n ω).typ s = j then g ((S n ω).cen s) else 0) / (n+2 : ℕ) -
      e.r * ∫ x in R.centres e, g x * ρ j x|}) atTop (𝓝 0)

end XXZ.AnnalsGibbs.TBA.Main
end

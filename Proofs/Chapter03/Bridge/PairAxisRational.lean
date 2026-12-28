import Bridge.PairAxisLimit
import Bridge.AxisSplitRat

/-!
The extra pair at Δ = 1, weight s(u) = u, η = i: the leading eigenvalue is simple at zero displacement, and the derivatives in b
of the finite means that define d_D tend to the mixed derivatives of log Λ (05_column.tex:37-67, (3.19)).

The two general statements of `PairAxisLimit` are applied to the double pass at v = (ζ - Di)/2.  Its exponential decay without the
part on the scalar line is `AxPass.res_decay`, for Re ζ ≠ 0 and |Im ζ| < 1.  No premise on the infinite chain is used.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open Finset Matrix Filter
open scoped Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction Physical)
open AxisPair PairCol AxPass
variable {n k : ℕ} {ζ : ℂ}

theorem par_rational (M : ℕ) (ζ : ℂ) : AxisPair.par Q.rational (M+1) ζ = Product.Rational.pt (M+1) ζ.re ζ.im := by
  change (ζ - ((M+1+1:ℕ):ℂ)*Complex.I)/2 = ((ζ.re:ℂ) + ζ.im*Complex.I - (((M+1:ℕ):ℂ)+1)*Complex.I)/2
  rw [Complex.re_add_im]
  push_cast
  ring

/-- The pass at Δ = 1 without its part on the scalar line decays exponentially in the state at b = 0, for |Im ζ| < 1 and
Re ζ ≠ 0. -/
theorem rational_decays (M : ℕ) (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (z Δ : ℝ) :
    Decays (localF id (M+1) Complex.I (AxisPair.par Q.rational (M+1) ζ)) (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I)
      z Δ := by
  obtain ⟨W, g, -, hg, h⟩ := res_decay M hx hy 0 z Δ
  rw [par_rational]
  exact ⟨W, g, hg, fun n i j => (h.self_of_nhds n i j).fwd⟩

theorem rational_nodes (M j : ℕ) (hj : j < M+1) : Q.rational.s (((M+1-j:ℕ):ℂ)*Q.rational.η) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero

theorem rational_scalar (M : ℕ) (hx : ζ.re ≠ 0) :
    Q.rational.s (AxisPair.par Q.rational (M+1) ζ) *
      Q.rational.s (AxisPair.par Q.rational (M+1) ζ + ((M+1+1:ℕ):ℂ)*Q.rational.η) ≠ 0 := by
  have h1 : (AxisPair.par Q.rational (M+1) ζ).re = ζ.re/2 := by rw [par_rational, pt_re]
  have h2 : ((((M+1+1:ℕ):ℂ)*Complex.I)).re = 0 := by simp
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h3 : (AxisPair.par Q.rational (M+1) ζ).re = 0 := congrArg Complex.re h
    exact hx (by linarith)
  · have h3 : (AxisPair.par Q.rational (M+1) ζ + ((M+1+1:ℕ):ℂ)*Complex.I).re = 0 := congrArg Complex.re h
    rw [Complex.add_re, h2] at h3
    exact hx (by linarith)

/-- **The eigenvalue 2cosh(z/2) of the column (3.18) with an extra pair is simple at zero displacement at Δ = 1**
(05_column.tex:37-43), for every number n of temperature pairs, every dimension k + 1 ≥ 2 of the extra pair, all real z, and every
centre ζ with |Im ζ| < 1 and Re ζ ≠ 0. -/
theorem simple_isotropic (hk : 1 ≤ k) (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (z : ℝ) : SimplePair Q.rational k z ζ := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  exact simplePair_of_decay Physical.linear Complex.I_ne_zero (rational_nodes M) (rational_scalar M hx)
    (rational_decays M hy hx z 0)

/-- **The second line of (3.19) on the finite chain at Δ = 1** (05_column.tex:49-87): for every dimension k + 1 ≥ 2, all real z,
every centre ζ with |Im ζ| < 1 and Re ζ ≠ 0, and every n, the n-th derivatives in b at b = 0 of the finite means that define
d_{k+1}(ζ; b, z) tend, as L → ∞, to ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements, for any analytic continuation Λ of the leading
eigenvalue.  The displacements of the temperature pairs are 2iβ_i. -/
theorem limit_isotropic (hk : 1 ≤ k) (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (z : ℝ) (A : PairLine Q.rational n k z ζ) :
    Tendsto (fun L : ℕ => iteratedDeriv n (fun b : ℝ => finiteRat b z (k+1) ζ L) 0) atTop
      (𝓝 (Jets.mixed (shiftDir Q.rational n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  exact pair_limit Physical.linear Complex.I_ne_zero (Δ := 1) Complex.ofReal_one.symm (rational_nodes M) (rational_scalar M hx)
    (rational_decays M hy hx z 1) A

#print axioms rational_decays
#print axioms simple_isotropic
#print axioms limit_isotropic
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end

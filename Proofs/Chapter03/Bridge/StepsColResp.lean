import Bridge.PairAxisSine
import Bridge.RespLimit
import Bridge.Uncond
import Bridge.ExtraResp

/-!
The second line of (3.19) for Δ = cos t at every angle t (05_column.tex:27-87).

The column (3.18) has here the weight sinh, η = it, n temperature pairs of dimension 2 at 0, and one extra pair of dimension
D = M + 2 at u = x + i(φ + y), x ≠ 0.  The angle t is any real number, a rational multiple of π or not, for which D has a strict
phase φ ∈ {0, π}: -cos φ sinh(kη) sinh((D-k)η) > 0 for 0 < k < D, and sin(kt + y') ≠ 0 for 0 < k < D and |y'| ≤ |y|
(`PassNorm.Admissible`, (3.8)).  The field z is real.

* `simple_sinh`: at zero displacements the eigenvalue 2cosh(z/2) on the product of the scalar vectors is simple;
* `limit_sinh`: the n-th derivatives in b at b = 0 of the finite means that define d_D tend to ∂_{β_1}⋯∂_{β_n}∂_λ log Λ;
* `response_sinh`: b ↦ d_D(u; b, z) is real analytic, and ∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_D(u; b, z) at zero for every n;
* `response_rows`: the same for every row k of the table, 0 < α ≤ 1/2, t = πα, with its dimension D = D_k and its phase φ_{D_k}
  of (4.18), at u = x₀ + iφ_{D_k}, x₀ ≠ 0.

The pass of the extra pair without its part on the scalar line decays exponentially for every such t (Lemma 3.1,
`Opp.strict_caps`), so the statements for a general weight in `PairAxisLimit` apply as for Δ ≥ 1.  There is no premise on the
chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.Resonance
open Distinct.ColumnTrace (Physical Jets.mixed)
open Product (PassNorm.Admissible)
open Product.ScalarQuotient (Interior)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
open Inversion.Reorder.Fusion (Twisted.start)
open StringsIX.Resonance.Opp.General (dLimit)
open AxisPair (PairLine SimplePair shiftDir)
open AxPass (localF lineF dualF finiteR)
open PairAxis (Decays)

section column
variable {M n : ℕ} {t : ℝ} {phaseBit : Bool} {u : ℂ}

theorem eta_sinh (t : ℝ) : (Q.hyperbolic t).η = Line.anisotropy t := mul_comm _ _

/-- The spectral parameter v = (u - Dη)/2 of the extra pair is the one in the definition of d_D. -/
theorem par_sinh (M : ℕ) (t : ℝ) (u : ℂ) : AxisPair.par (Q.hyperbolic t) (M+1) u = Twisted.start M t u := by
  rw [AxisPair.par, eta_sinh, Twisted.start]
  push_cast
  ring

theorem point_sinh (M : ℕ) (t : ℝ) (phaseBit : Bool) (u : ℂ) :
    AxisPair.par (Q.hyperbolic t) (M+1) u = Line.point (M+1) phaseBit t u.re (u.im - Line.phase phaseBit) :=
  (par_sinh M t u).trans (Opp.General.start_eq M phaseBit t)

theorem eta_sinh_ne (hp : Interior (M+1) (Q.hyperbolic t).η) : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0 := by
  have h := hp 1 one_pos (by omega)
  rw [Step61.Site.Fusion.Spin.p, Nat.cast_one, one_mul] at h
  exact h

theorem nodes_sinh_ne (hp : Interior (M+1) (Q.hyperbolic t).η) (j : ℕ) (hj : j < M+1) :
    (Q.hyperbolic t).s (((M+1-j:ℕ):ℂ) * (Q.hyperbolic t).η) ≠ 0 := hp (M+1-j) (by omega) (by omega)

theorem scalar_sinh (t : ℝ) (phaseBit : Bool) (hu : u.re ≠ 0) : (Q.hyperbolic t).s (AxisPair.par (Q.hyperbolic t) (M+1) u) *
    (Q.hyperbolic t).s (AxisPair.par (Q.hyperbolic t) (M+1) u + ((M+1+1:ℕ):ℂ) * (Q.hyperbolic t).η) ≠ 0 := by
  rw [mul_comm]
  exact PairCol.scalar_ne (eta_sinh t) (point_sinh M t phaseBit u) hu

/-- The pass with the weight sinh at v = (u - Dη)/2 without its part on the scalar line decays exponentially in the state at
b = 0, for every real t. -/
theorem sinh_decays (hu : u.re ≠ 0) (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z Δ : ℝ) :
    Decays (localF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η (AxisPair.par (Q.hyperbolic t) (M+1) u))
      (lineF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η) (dualF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η) z Δ := by
  have hp := PairCol.interior_of (eta_sinh t) ha
  obtain ⟨B, δ, hδ, h⟩ := PairCol.resid_decay (eta_sinh t) (point_sinh M t phaseBit u) hp ha hu z Δ
  exact ⟨B, δ, hδ, fun k i j => (congrArg _ (PairAxis.resR_sinh hp _ k i j)).trans_le (h k i j)⟩

/-- **The eigenvalue 2cosh(z/2) of the column (3.18) with an extra pair is simple at zero displacement for Δ = cos t, t real**
(05_column.tex:37-43), for every number n of temperature pairs, every dimension D = M + 2 of the extra pair with a strict phase φ,
all real z, and every centre u = x + i(φ + y), x ≠ 0, in the strip of that phase. -/
theorem simple_sinh (hu : u.re ≠ 0) (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) :
    SimplePair (Q.hyperbolic t) (M+1) z u := by
  have hp := PairCol.interior_of (eta_sinh t) ha
  exact PairAxis.simplePair_of_decay (Physical.sinh t) (eta_sinh_ne hp) (nodes_sinh_ne hp) (scalar_sinh t phaseBit hu)
    (sinh_decays hu ha z 0)

/-- The leading eigenvalue continues to an analytic simple eigenline near zero displacements, for every n. -/
theorem line_sinh (hu : u.re ≠ 0) (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic t) n (M+1) z u) := by
  have hp := PairCol.interior_of (eta_sinh t) ha
  exact AxisPair.exists_pairLine (Physical.sinh t) (eta_sinh_ne hp) (nodes_sinh_ne hp) (scalar_sinh t phaseBit hu)
    (simple_sinh hu ha z) n

/-- **The second line of (3.19) on the finite chain for Δ = cos t, t real** (05_column.tex:49-87): the n-th derivatives in b at
b = 0 of the means of L⁻¹∂_λ of the pass of the extra pair in the open chain of L sites tend, as L → ∞, to
∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements, for any analytic continuation Λ of the leading eigenvalue.  The displacements of
the temperature pairs are 2 sinh(η)β_i. -/
theorem limit_sinh (hi : Interior (M+1) (Line.anisotropy t)) (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ)
    (A : PairLine (Q.hyperbolic t) n (M+1) z u) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => Opp.finiteMean hi b z (Real.cos t) L (Twisted.start M t u)) 0) atTop
      (𝓝 (Jets.mixed (shiftDir (Q.hyperbolic t) n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  have hp := PairCol.interior_of (eta_sinh t) ha
  have hc : (Q.hyperbolic t).c (Q.hyperbolic t).η = ((Real.cos t : ℝ) : ℂ) := by
    change Complex.cosh (Complex.I * (t:ℂ)) = _
    rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have h := PairAxis.pair_limit (Physical.sinh t) (eta_sinh_ne hp) hc (nodes_sinh_ne hp) (scalar_sinh t phaseBit hu)
    (sinh_decays hu ha z (Real.cos t)) A
  refine h.congr fun L => congrArg (fun g : ℝ → ℂ => iteratedDeriv n g 0) (funext fun b => ?_)
  have h1 : finiteR (localF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η (AxisPair.par (Q.hyperbolic t) (M+1) u))
      (lineF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η) (dualF (Q.hyperbolic t).s (M+1) (Q.hyperbolic t).η) b z (Real.cos t) L =
      Opp.finiteMean hp b z (Real.cos t) L (AxisPair.par (Q.hyperbolic t) (M+1) u) := by
    rw [finiteR, Opp.finiteMean]
    exact congrArg (fun X => Gibbs.Centered.mean _ X / (L:ℂ)) (PairAxis.traceR_sinh hp _ L)
  rw [h1, par_sinh]
  exact PairCol.finiteMean_eta (eta_sinh t) hp hi b z _ L _

/-- **The second line of (3.19) for Δ = cos t, t real** (05_column.tex:49-87), D = M + 2: b ↦ d_D(u; b, z) is real analytic, and
∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_D(u; b, z) at zero for every n and any analytic continuation Λ of the leading eigenvalue. -/
theorem response_sinh (hi : Interior (M+1) (Line.anisotropy t)) (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) :
    AnalyticOnNhd ℝ (fun b : ℝ => dLimit M hi b z u) univ ∧ ∀ (n : ℕ) (A : PairLine (Q.hyperbolic t) n (M+1) z u),
      iteratedDeriv n (fun b : ℝ => dLimit M hi b z u) 0 =
        Jets.mixed (shiftDir (Q.hyperbolic t) n) Finset.univ (fun l => Complex.log (A.value l)) 0 :=
  ⟨dLimit_analytic hi hu ha z (temperatures z _), fun n A =>
    tendsto_nhds_unique (response_derivative_zero hi hu ha z n) (limit_sinh hi hu ha z A)⟩

end column

/-- **The second line of (3.19) for the rows of the table at every angle** (05_column.tex:49-87, 08_easyplane.tex:246): Δ = cos πα
with 0 < α ≤ 1/2, α rational or irrational, k ≥ 1 a row of the table, D_k its dimension, φ_{D_k} ∈ {0, π}, x₀ ≠ 0 and z real.  The
eigenvalue 2cosh(z/2) of the column with the extra pair of dimension D_k at x₀ + iφ_{D_k} is simple at zero displacements,
b ↦ d_{D_k}(x₀ + iφ_{D_k}; b, z) is real analytic, and for every n the leading eigenvalue has an analytic continuation Λ, and
∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_{D_k}(x₀ + iφ_{D_k}; b, z) at zero for every such Λ. -/
theorem response_rows {α x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x₀ ≠ 0)
    (z : ℝ) :
    SimplePair (Q.hyperbolic (π*α)) (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I) ∧
    AnalyticOnNhd ℝ (fun b : ℝ => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) univ ∧ ∀ n : ℕ,
      Nonempty (PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) ∧
      ∀ A : PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I),
        iteratedDeriv n (fun b : ℝ => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) 0 =
          Jets.mixed (shiftDir (Q.hyperbolic (π*α)) n) Finset.univ (fun l => Complex.log (A.value l)) 0 := by
  obtain ⟨M, hM, hpos, -⟩ := row_conditions h0 h1 hk hk2
  have hi : Interior (M+1) (Line.anisotropy (π*α)) := StringsIX.SplitIX.interior_of_strip hpos
  have hA := (Plane.isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : Plane.phD α k = Line.phase (parityD α k) + 2 * π * j := by rw [(Inv.centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  have hu : ((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I).re ≠ 0 := by simpa using hx
  have ha : PassNorm.Admissible (M+1) (parityD α k) (π*α)
      (((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I).im - Line.phase (parityD α k)) := by simpa using h2
  obtain ⟨h3, h4⟩ := response_sinh hi hu ha z
  have e : (fun b : ℝ => dMean M (π*α) (parityD α k) b z x₀) =
      fun b => dLimit M hi b z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I) :=
    funext fun b => ExtraPair.dMean_eq rfl hi _ b z x₀
  rw [hM, show M + 2 - 1 = M + 1 from rfl, show M + 2 - 2 = M from rfl, e]
  exact ⟨simple_sinh hu ha z, h3, fun n => ⟨line_sinh hu ha z n, h4 n⟩⟩

#print axioms simple_sinh
#print axioms limit_sinh
#print axioms response_sinh
#print axioms response_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

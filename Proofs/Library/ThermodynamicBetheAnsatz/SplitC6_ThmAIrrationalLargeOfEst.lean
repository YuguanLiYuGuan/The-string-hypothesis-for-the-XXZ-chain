import AnnalsGibbs.ClaudeTBASplitC2
import AnnalsGibbs.ClaudeTBASplitC3
import AnnalsGibbs.ClaudeTBAAsgA

/-!
The fused eigenvalues as holomorphic functions, from (eq:TQ), and further forms of Theorem A from the estimates of Section 3.2.

`fusedT` is the function F_ij given by the recursion of 02_spectrum.tex, 300-301, from the eigenvalue τ(u) of the transfer matrix.
If τ is entire and satisfies (eq:TQ) with the Baxter polynomial Q, then these functions are holomorphic off the excluded lines and
equal to the sums (2.8) wherever Q does not vanish at the vertices (`holExt_of_TQ`).  So the premise `HolExt` of the theorems in
this series follows from (eq:TQ).

`thmAii_*_of_est` give Theorem A(ii), and `thmA_irrational_large_of_est`, `thmA_rational_large_of_est` give Theorem A for the
angles 1/2 < α < 1, with (P1), (P2), (P3) in place of (3.15).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang
open scoped LogQuad

/-! ### The recursion -/

section Rec
variable {h a d τ : ℕ → ℂ}

/-- For numbers the recursion of 02_spectrum.tex, 300-301, gives the sums F_ij of (2.8). -/
theorem fusedOp_num {Q : ℕ → ℂ} (hQ : ∀ l, Q l ≠ 0) (hd : ∀ l, d l ≠ 0) (hh : ∀ l, h (l+1) * d l = h l * a l)
    (TQ : ∀ l, τ l * Q (l+1) = a l * Q l + d l * Q (l+2)) (i : ℕ) :
    ∀ n, fusedOp (A := ℂ) h a d τ i n = Fu h Q i (i+n) ∧ fusedOp (A := ℂ) h a d τ i (n+1) = Fu h Q i (i+n+1)
  | 0 => ⟨(Fu_self i).symm, (Fu_succ hQ i).symm⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := fusedOp_num hQ hd hh TQ i n
    refine ⟨h2, ?_⟩
    change (d (i+n))⁻¹ * (τ (i+n) * fusedOp (A := ℂ) h a d τ i (n+1) - a (i+n) * fusedOp (A := ℂ) h a d τ i n) = _
    rw [h1, h2, show i + (n+1) + 1 = i + n + 2 by ring, inv_mul_eq_iff_eq_mul₀ (hd _), Fu_rec hQ hh TQ (Nat.le_add_right i n)]

/-- The recursion keeps holomorphy where the coefficients are holomorphic and d has no zeros. -/
theorem fusedOp_hol {U : Set ℂ} {h a d τ : ℕ → ℂ → ℂ} (hh : ∀ l, DifferentiableOn ℂ (h l) U)
    (ha : ∀ l, DifferentiableOn ℂ (a l) U) (hd : ∀ l, DifferentiableOn ℂ (d l) U) (hτ : ∀ l, DifferentiableOn ℂ (τ l) U)
    (h0 : ∀ l, ∀ w ∈ U, d l w ≠ 0) (i : ℕ) : ∀ n,
    DifferentiableOn ℂ (fun w => fusedOp (A := ℂ) (h · w) (a · w) (d · w) (τ · w) i n) U ∧
      DifferentiableOn ℂ (fun w => fusedOp (A := ℂ) (h · w) (a · w) (d · w) (τ · w) i (n+1)) U
  | 0 => ⟨differentiableOn_const 0, hh i⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := fusedOp_hol hh ha hd hτ h0 i n
    exact ⟨h2, ((hd (i+n)).inv (h0 (i+n))).mul (((hτ (i+n)).mul h2).sub ((ha (i+n)).mul h1))⟩
end Rec

/-! ### (eq:TQ) gives the holomorphic functions F_ij -/

/-- The fused eigenvalues F_ij as functions of w, from the eigenvalue τ(u) of the transfer matrix by the recursion of
02_spectrum.tex, 300-301: F_ii = 0, F_{i,i+1} = h_i and d(u_{j-1})F_{i,j+1} = τ(u_{j-1})F_ij - a(u_{j-1})F_{i,j-1},
u_l = w/2 + lη, η = it. -/
def fusedT (e : Ends) (s c : ℂ → ℂ) (t : ℝ) (L : ℕ) (τ : ℂ → ℂ) (i j : ℕ) (w : ℂ) : ℂ :=
  fusedOp (A := ℂ) (fun l => e.h s c (t * Complex.I) L l w) (fun l => e.a s c (t * Complex.I) L (w/2 + l*(t * Complex.I)))
    (fun l => e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I))) (fun l => τ (w/2 + l*(t * Complex.I))) i (j - i)

section TQ
variable {s c : ℂ → ℂ} {t : ℝ} {E : Set ℝ} {Q τ : ℂ → ℂ}

/-- The coefficients a, d of (eq:TQ) at u_l = w/2 + lη are holomorphic off the excluded lines, and d has no zeros there. -/
theorem ad_good (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s (t * Complex.I)).re = 0)
    (hreg : ∀ w : ℂ, w.re ∉ E → EdgeReg s c (t * Complex.I) w) (hz : ∀ v : ℂ, v.re ∉ E → s v ≠ 0) (L l : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ => e.a s c (t * Complex.I) L (w/2 + l*(t * Complex.I))) {w | w.re ∉ E} ∧
    DifferentiableOn ℂ (fun w : ℂ => e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I))) {w | w.re ∉ E} ∧
    ∀ w : ℂ, w.re ∉ E → e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) ≠ 0 := by
  have hm : ∀ w : ℂ, w.re ∉ E → s (2*(w/2 + l*(t * Complex.I)) + t * Complex.I) ≠ 0 := fun w hw => hz _ (by
    have h1 : (2*(w/2 + l*(t * Complex.I)) + t * Complex.I).re = w.re := by
      rw [show 2*(w/2 + l*(t * Complex.I)) + t * Complex.I = w + ((2*l+1)*t : ℝ) * Complex.I by push_cast; ring]
      simp
    rw [h1]; exact hw)
  cases e with
  | per tw ht =>
    have d1 : Differentiable ℂ fun w : ℂ => s (w/2 + l*(t * Complex.I) + t * Complex.I) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I) + t * Complex.I)
    have d2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*(t * Complex.I)) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I))
    exact ⟨(d1.pow L).differentiableOn, ((d2.pow L).const_mul tw).differentiableOn, fun w hw =>
      mul_ne_zero ht (pow_ne_zero _ ((hreg w hw).s_ne l))⟩
  | op gm gp =>
    have d0 := BEnd_diff (t * Complex.I) gm gp hs hc
    have d1 : Differentiable ℂ fun w : ℂ => s (2*(w/2 + l*(t * Complex.I)) + t * Complex.I) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => 2*(w/2 + l*(t * Complex.I)) + t * Complex.I)
    have d2 : Differentiable ℂ fun w : ℂ => s (2*(w/2 + l*(t * Complex.I)) + 2*(t * Complex.I)) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => 2*(w/2 + l*(t * Complex.I)) + 2*(t * Complex.I))
    have d3 : Differentiable ℂ fun w : ℂ => BEnd s c (t * Complex.I) gm gp (w/2 + l*(t * Complex.I)) :=
      d0.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I))
    have d4 : Differentiable ℂ fun w : ℂ => s (w/2 + l*(t * Complex.I) + t * Complex.I) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I) + t * Complex.I)
    have d5 : Differentiable ℂ fun w : ℂ => s (2*(w/2 + l*(t * Complex.I))) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => 2*(w/2 + l*(t * Complex.I)))
    have d6 : Differentiable ℂ fun w : ℂ => BEnd s c (t * Complex.I) gm gp (-(w/2 + l*(t * Complex.I)) - t * Complex.I) :=
      d0.comp (by fun_prop : Differentiable ℂ fun w : ℂ => -(w/2 + l*(t * Complex.I)) - t * Complex.I)
    have d7 : Differentiable ℂ fun w : ℂ => s (w/2 + l*(t * Complex.I)) :=
      hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I))
    refine ⟨((d2.mul d3).mul (d4.pow (2*L))).differentiableOn.div d1.differentiableOn hm,
      ((d5.mul d6).mul (d7.pow (2*L))).differentiableOn.div d1.differentiableOn hm, fun w hw => ?_⟩
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (hreg w hw l).2.2 ?_) (pow_ne_zero _ ((hreg w hw).s_ne l))) (hm w hw)
    have h1 := (hreg w hw (l+1)).2.1
    have h2 : -(w/2 + l*(t * Complex.I)) - t * Complex.I = -(w/2 + ((l+1 : ℕ) : ℂ)*(t * Complex.I)) := by push_cast; ring
    change BEnd s c (t * Complex.I) gm gp (-(w/2 + l*(t * Complex.I)) - t * Complex.I) ≠ 0
    rw [h2]
    exact mul_ne_zero (bEnd_ne hη _ h1) (bEnd_ne hη _ h1)

/-- **The functions F_ij from (eq:TQ)** (02_spectrum.tex, 285-303).  Let the eigenvalue τ(u) of the transfer matrix be entire and
let τ(u)Q(2u+η) = a(u)Q(2u-η) + d(u)Q(2u+3η).  Then the functions of the recursion are holomorphic off the excluded lines, and
there F_ij = Q_iQ_j Σ_l h_l/(Q_lQ_{l+1}) wherever Q does not vanish at the vertices. -/
theorem holExt_of_TQ (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s (t * Complex.I)).re = 0)
    (hreg : ∀ w : ℂ, w.re ∉ E → EdgeReg s c (t * Complex.I) w) (hz : ∀ v : ℂ, v.re ∉ E → s v ≠ 0) (L : ℕ)
    (hτ : Differentiable ℂ τ) (TQ : ∀ u, e.d s c (t * Complex.I) L u ≠ 0 → τ u * Q (2*u + t * Complex.I) =
      e.a s c (t * Complex.I) L u * Q (2*u - t * Complex.I) + e.d s c (t * Complex.I) L u * Q (2*u + 3*(t * Complex.I))) :
    HolExt (e.h s c (t * Complex.I) L) Q t E (fusedT e s c t L τ) := by
  have hg := ad_good e hs hc hη hreg hz L
  have hh : ∀ l, DifferentiableOn ℂ (e.h s c (t * Complex.I) L l) {w | w.re ∉ E} := fun l => by
    have h1 := (c₀_good e hs hc hη (U := {w | w.re ∉ E}) (fun w hw => hreg w hw) l).2
    have h2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*(t * Complex.I)) ^ (e.r * L) :=
      (hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I))).pow _
    exact (h1.mul h2.differentiableOn).congr fun w _ => e.h_eq s c _ L l w
  refine ⟨fun i j _ => (fusedOp_hol hh (fun l => (hg l).1) (fun l => (hg l).2.1)
    (fun l => (hτ.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(t * Complex.I))).differentiableOn)
    (fun l => (hg l).2.2) i (j - i)).1, fun i j hij w hw hQ => ?_⟩
  have h1 := (fusedOp_num (h := fun l => e.h s c (t * Complex.I) L l w) (τ := fun l => τ (w/2 + l*(t * Complex.I))) hQ
    (fun l => (hg l).2.2 w hw) (fun l => e.h_succ s c _ L ((hg l).2.2 w hw)) (TQ_seq e (fun l => (hg l).2.2 w hw) TQ) i (j - i)).1
  rw [show i + (j - i) = j by omega] at h1
  exact h1

/-- `holExt_of_TQ` at Δ = 1: η = i, excluded line x = 0. -/
theorem holExt_isotropic (e : Ends) {n : ℕ} (r : Fin n → OnePoint ℂ) (L : ℕ) (hτ : Differentiable ℂ τ)
    (TQ : ∀ u, e.d id (fun _ => 1) Complex.I L u ≠ 0 → τ u * Qline r (2*u + Complex.I) =
      e.a id (fun _ => 1) Complex.I L u * Qline r (2*u - Complex.I) +
        e.d id (fun _ => 1) Complex.I L u * Qline r (2*u + 3*Complex.I)) :
    HolExt (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 {0} (fusedT e id (fun _ => 1) 1 L τ) := by
  have h1 := holExt_of_TQ (t := 1) (E := {0}) (Q := Qline r) (τ := τ) e differentiable_id (differentiable_const (1:ℂ))
    (by simp) (fun w hw => by rw [Complex.ofReal_one, one_mul]; exact reg_line hw)
    (fun v hv h0 => hv (by rw [show v = 0 from h0]; rfl)) L hτ (by simpa only [Complex.ofReal_one, one_mul] using TQ)
  simpa only [Complex.ofReal_one, one_mul] using h1

/-- `holExt_of_TQ` for Δ > 1: η = it, t = arcosh Δ, excluded lines x ∈ πℤ. -/
theorem holExt_easyAxis (t : ℝ) (e : Ends) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (L : ℕ) (hτ : Differentiable ℂ τ)
    (TQ : ∀ u, e.d Complex.sin Complex.cos (t * Complex.I) L u ≠ 0 → τ u * Qcirc r (2*u + t * Complex.I) =
      e.a Complex.sin Complex.cos (t * Complex.I) L u * Qcirc r (2*u - t * Complex.I) +
        e.d Complex.sin Complex.cos (t * Complex.I) L u * Qcirc r (2*u + 3*(t * Complex.I))) :
    HolExt (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t {x | Real.sin x = 0}
      (fusedT e Complex.sin Complex.cos t L τ) :=
  holExt_of_TQ e Complex.differentiable_sin Complex.differentiable_cos (sym_circ.s_im (by simp)) (fun _ hw => reg_circ hw)
    (fun v hv h0 => hv (by
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
      change Real.sin v.re = 0
      rw [hk, show ((k:ℂ) * π).re = k * π by simp]
      exact Real.sin_int_mul_pi k)) L hτ TQ

/-- `holExt_of_TQ` for 0 ≤ Δ < 1: η = iπα, excluded line x = 0. -/
theorem holExt_easyPlane (t : ℝ) (e : Ends) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (L : ℕ) (hτ : Differentiable ℂ τ)
    (TQ : ∀ u, e.d Complex.sinh Complex.cosh (t * Complex.I) L u ≠ 0 → τ u * Qplane r (2*u + t * Complex.I) =
      e.a Complex.sinh Complex.cosh (t * Complex.I) L u * Qplane r (2*u - t * Complex.I) +
        e.d Complex.sinh Complex.cosh (t * Complex.I) L u * Qplane r (2*u + 3*(t * Complex.I))) :
    HolExt (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t {0} (fusedT e Complex.sinh Complex.cosh t L τ) :=
  holExt_of_TQ e Complex.differentiable_sinh Complex.differentiable_cosh (by
      rw [Complex.sinh_mul_I]; simp [← Complex.ofReal_sin]) (fun _ hw => reg_plane hw)
    (fun v hv h0 => hv (by
      have h1 : Complex.sin (v * Complex.I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
      have h2 := congrArg Complex.im hk
      rw [Complex.mul_I_im, show ((k:ℂ) * π).im = 0 by simp] at h2
      exact h2)) L hτ TQ
end TQ

/-! ### Theorem A(ii) -/

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {α : ℝ} {J : ℕ}

/-- **Theorem A(ii) at Δ = 1, from the estimates of Section 3.2.**  The hypotheses are those of `thmA_isotropic_of_est`.  In
probability, disjoint strings contain all but o(L) physical roots, the largest deviation from the ideal positions c + i(2k-j-1)
tends to zero, and the centre measures per site of the j-strings converge weakly to ρ_j dx on ℝ, or to 2ρ_j dx on x > 0 for open
ends. -/
theorem thmAii_isotropic_of_est {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D)) :
    Asg.Assigned P e.r volume (fun j : ℕ => j) (Asg.axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfR e)
      fun L ω i => Asg.posR (r L ω i) := by
  have hM := lineHeights.IM_momentum fun n => (line_holes (hl z b) (hT z b) n).2
  exact Asg.thmAii_isotropic hl hT hz hd hM e P r hr hν
    (limitAB_isotropic P e he r hr hF h34 ((dataLine_iff fun n => (line_holes (hl z b) (hT z b) n).2).2 hM))

/-- **Theorem A(ii) for Δ > 1, from the estimates of Section 3.2.**  The hypotheses are those of `thmA_easyAxis_of_est`;
t = arcosh Δ.  As `thmAii_isotropic_of_est`, with the ideal positions c + i(2k-j-1)t, centres c ∈ ℝ/2πℤ, and 0 < x < π for open
ends. -/
theorem thmAii_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D)) :
    Asg.Assigned P e.r volume (fun j : ℕ => j) (Asg.axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfC e) fun L ω i => Asg.posC (r L ω i) := by
  have hH := circ_holes hΔ (hl z b) (hT z b)
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  exact Asg.thmAii_easyAxis hΔ hl hT hz hd hM e P r hr hν (limitAB_easyAxis P hΔ e he r hr hF h34 ((dataCirc_iff hΔ hH).2 hM))

/-- **Theorem A(ii) at irrational angles, from the estimates of Section 3.2.**  The hypotheses are those of
`thmA_irrational_of_est`.  In probability, disjoint strings of the types of Definition 1.1 contain all but o(L) physical roots,
the largest deviation from the ideal positions c + iθ_{j,k} tends to zero, and the centre measures per site of every type converge
weakly to ρ_j dx on ℝ, or to 2ρ_j dx on x > 0 for open ends. -/
theorem thmAii_irrational_of_est (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) :
    Asg.Assigned P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) := by
  have hL := inf_of_irrational h0 h hi
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) => exists_I hL b z h1 le_top
  exact Asg.thmAii_irrational P h0 h hi hz hd (fun j h1 => (hI j h1).1) (fun j h1 => (hI j h1).2.1) (fun j h1 => (hI j h1).2.2)
    e r hr hν (limitABp_of_est P hL b z e he r hr hF (fun j h1 _ => h34 j h1) fun j h1 _ =>
      ⟨(hI j h1).1, (hI j h1).2.1, (hI j h1).2.2⟩)

/-- For the rows 1 ≤ j ≤ J there are functions I_{D_j} with the data (3.16), (4.28); that of the last row may be prescribed. -/
theorem exists_rows (hL : IsLen α J) (b z : ℝ) {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    ∃ I : ℕ → ℝ → ℝ → ℝ, I J = Is ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := by
  refine ⟨fun j => if j = J then Is else JD α (hE (J:ℕ∞) α b z) j, ite_eq_left rfl, fun j h1 h2 => ?_⟩
  beta_reduce
  by_cases hj : j = J
  · subst hj
    rw [ite_eq_left rfl]; exact hIs
  · have h3 := exists_I hL b z h1 h2
    rw [ite_eq_right hj]
    exact ⟨h3.1, h3.2.1, h3.2.2⟩

/-- **Theorem A(ii) at rational angles, from the estimates of Section 3.2 and (5.23).**  The hypotheses are those of
`thmA_rational_of_est`.  As `thmAii_irrational_of_est`, both species of the terminal row included. -/
theorem thmAii_rational_of_est (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    Asg.Assigned P e.r volume (fun i : Sp J => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) := by
  have hL := hJ.isLen
  obtain ⟨I, IJ, hI⟩ := exists_rows hL b z hIs
  exact Asg.thmAii_rational P hJ hd (fun j h1 h2 => (hI j h1 h2).harm) (fun j h1 h2 => (hI j h1 h2).zero)
    (fun j h1 h2 => (hI j h1 h2).normal) e r hr hν
    (limitABp_of_est P hL b z e he r hr hF (fun j h1 h2 => h34 j h1 (by exact_mod_cast h2)) hI) (by rw [IJ]; exact h523)

/-! ### The angles 1/2 < α < 1 -/

/-- **Theorem A at irrational angles 1/2 < α < 1, from the estimates of Section 3.2**: under the hypotheses of
`thmA_irrational_of_est` for the roots w at the transformed parameters (1-α, -b, z), the string measure (1.6) at (α, b, z) has the
mass ν, the normalized counting measures of the points w + iπ converge to it weakly in probability on the cylinder with its two
ends, and these points form strings with the lengths, angles and densities of Definition 1.1 at (α, b, z). -/
theorem thmA_irrational_large_of_est (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR (1-α) j)
      (fDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j) (d j)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) := by
  have hL := inf_of_irrational (α := 1-α) (by linarith) (by linarith) (by simpa using hi.natCast_sub 1)
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) => exists_I hL (-b) z h1 le_top
  exact thmA_irrational_large P h h1 hi hz hd (fun j h1 => (hI j h1).1) (fun j h1 => (hI j h1).2.1) (fun j h1 => (hI j h1).2.2)
    e r hr hν (limitABp_of_est P hL (-b) z e he r hr hF (fun j h1 _ => h34 j h1) fun j h1 _ =>
      ⟨(hI j h1).1, (hI j h1).2.1, (hI j h1).2.2⟩)

/-- **Theorem A at rational angles 1/2 < α < 1, from the estimates of Section 3.2 and (5.23)**: under the hypotheses of
`thmA_rational_of_est` for the roots w at the transformed parameters (1-α, -b, z) the conclusions of
`thmA_irrational_large_of_est` hold, both terminal species included. -/
theorem thmA_rational_large_of_est (h : 1/2 < α) (h1 : α < 1) (hJ : Complete (1-α) J) {b z ν : ℝ}
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR (1-α) j)
      (fDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j) (d j))
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow (1-α) (-b) z J Is)
    (h523 : LimitDp (1-α) (π * (row (1-α) J).c) (calP ((row (1-α) J).u + (row (1-α) J).v : ℕ) Is fun x =>
      TE (1-α) (-b) z J x - rhoE J (1-α) (-b) z J x - tauE J (1-α) (-b) z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) := by
  have hL := hJ.isLen
  obtain ⟨I, IJ, hI⟩ := exists_rows hL (-b) z hIs
  exact thmA_rational_large P h h1 hJ hd (fun j h1 h2 => (hI j h1 h2).harm) (fun j h1 h2 => (hI j h1 h2).zero)
    (fun j h1 h2 => (hI j h1 h2).normal) e r hr hν
    (limitABp_of_est P hL (-b) z e he r hr hF (fun j h1 h2 => h34 j h1 (by exact_mod_cast h2)) hI) (by rw [IJ]; exact h523)

#print axioms holExt_of_TQ
#print axioms holExt_isotropic
#print axioms holExt_easyAxis
#print axioms holExt_easyPlane
#print axioms thmAii_isotropic_of_est
#print axioms thmAii_easyAxis_of_est
#print axioms thmAii_irrational_of_est
#print axioms thmAii_rational_of_est
#print axioms thmA_irrational_large_of_est
#print axioms thmA_rational_large_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end

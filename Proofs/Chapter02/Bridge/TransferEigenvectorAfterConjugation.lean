import Bridge.LinesLaw
import Bridge.EndsAxis
import AnnalsGibbs.ClaudeTBAMainHf

/-!
The lines of the finite chain in the statement files and in StringsIX, |Δ| ≥ 1.

`Bridge.Lines` treats the weight 𝗌 = sinh, |Δ| < 1.  Here the weight is 𝗌(u) = z⁻¹ sinh zu with η = it: z = i, 𝗌 = sin,
t = arcosh Δ for Δ > 1, and z = 0, 𝗌(u) = u, t = 1 for Δ = 1.  A chain with Δ ≤ -1 is described in the transformed convention of
01_statement.tex, l. 30-39.

- `tauZ` is the transfer matrix (eq:tau) in the basis of the spin configurations.  In the sector with k down spins it is
  `transferZ` of `Bridge.EndsAxis`, for open chains at -u-η by crossing (`op_crossZ`, `joint_of_tau`, `tau_of_joint`).
- `RootsZ z R B r`: `r i` are the roots of the projective Baxter polynomials of the vectors ψ_i of `Main.JointBasis`, for the
  transfer matrices (eq:tau) in the transformed convention.  There is no rule for resonances at |Δ| ≥ 1.
- The reductions of l. 30-38: `tau_rvsZ` for the spin reversal, `tau_altZ` for (eq:negtau), `tau_turnedZ` for both.  For Δ < -1
  the transfer matrices of the chain itself have η' = π - it with 𝗌 = sin; at Δ = -1 they are defined by the conjugation.
- Lemma 2.1 gives the roots of every joint eigenvector (`line_existsZ`, `roots_existZ`), and for every length L ≥ 2, both signs of
  Δ and all boundary terms there is a joint eigenbasis with roots (`exists_basisZ`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter
open scoped Topology Real ComplexConjugate Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
open Main Q.Generic Gibbs.Bond.FlipIX Lines
open Q.Generic.ABA.Limit (perFull opFull row diag s c s_ne s_zero c_zero s_I c_I s_analytic b_analytic row_analytic per_restrict
  op_restrict ratio)
open Q.Generic.ABA.Limit.Negative (down coefficient Period reverse_periodic reverse_open_fields)
open Q.Generic.ABA.Energy (op_full_scale)
open Complex (I)

/-! ### Crossing for every weight -/

section Cross
variable {L : ℕ}

theorem s_odd (z u : ℂ) : s z (-u) = -s z u := by
  by_cases h : z = 0
  · rw [h, s_zero]; rfl
  · rw [s_ne h, s_ne h, mul_neg, Complex.sinh_neg, mul_neg]

/-- The open transfer matrix is analytic in the scale z of the weight. -/
theorem opFull_z (l : List (Fin L)) (η p q u x : ℂ) (v w : Finset (Fin L)) :
    AnalyticAt ℂ (fun y => opFull l y η p q u v w) x := by
  have hr : ∀ (l : List (Fin L)) (a d : Bool) (v w : Finset (Fin L)), AnalyticAt ℂ (fun y => row l y η u a d v w) x :=
    row_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _) (s_analytic _ _)
  have hp : ∀ a d, AnalyticAt ℂ (fun y => (row l y η u a d * row l.reverse y η u d a) v w) x := fun a d => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hr l a d v k).mul (hr l.reverse d a k w)
  have hd : ∀ a, AnalyticAt ℂ (fun y => diag l y η q u a v w) x := fun a =>
    ((b_analytic _ _ _).mul (hp a false)).add ((b_analytic _ _ _).mul (hp a true))
  exact ((b_analytic _ _ _).mul (hd false)).add ((b_analytic _ _ _).mul (hd true))

/-- **Crossing of the open transfer matrix** for the weight z⁻¹ sinh zu and every z: u → -u-η exchanges the order of the sites
and the two boundary factors. -/
theorem op_crossZ {l : List (Fin L)} (hl : l.Nodup) (z η p q u : ℂ) :
    opFull l z η p q (-u-η) = opFull l.reverse z η q p u := by
  have key : ∀ y : ℂ, y ≠ 0 → opFull l y η p q (-u-η) = opFull l.reverse y η q p u := fun y hy => by
    have h1 := op_cross hl (y*η) (p*y⁻¹) (q*y⁻¹) (y*u)
    rw [op_full_scale one_ne_zero, op_full_scale one_ne_zero] at h1
    simp only [inv_one, one_pow, one_smul, one_mul, mul_one] at h1
    rw [op_full_scale hy, op_full_scale hy, List.length_reverse, show y*(-u-η) = -(y*u) - y*η by ring, h1]
  by_cases hz : z = 0
  · subst hz
    ext v w
    have h1 := (opFull_z l η p q (-u-η) 0 v w).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    have h2 := (opFull_z l.reverse η q p u 0 v w).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [key y hy]
  · exact key z hz
end Cross

/-! ### The transfer matrices -/

/-- The transfer matrices (eq:tau) for the weight 𝗌(u) = z⁻¹ sinh zu, with z = i, 𝗌 = sin for Δ > 1 and z = 0, 𝗌(u) = u for
Δ = 1, in the basis of the spin configurations: τ^per(u) = tr_a(diag(1,e^{-iφ})U^→(u)) and τ^op(u) = tr_a(K⁺(u)U^→(u)K⁻(u)U^←(u)),
U^→ = R_{aL}⋯R_{a1}, with g_- at the site 1 and g_+ at the site L. -/
def tauZ (z η : ℂ) (L : ℕ) (u : ℂ) : Boundary → Matrix (Spins L) (Spins L) ℂ
  | .twisted φ => spinMatrix (perFull (down L) z η (Q.twist φ) u)
  | .fields gm gp => spinMatrix (opFull (down L) z η (coefficient z η gp) (coefficient z η gm) u)

/-- The equation (eq:TQ) for polynomials of degree at most k. -/
def tqZ (z η : ℂ) (L k : ℕ) (f : ℂ → ℂ) : Boundary → Q.Equation (Fin (k+1))
  | .twisted φ => Q.periodic L k (s z) (c z) f η (Q.twist φ)
  | .fields gm gp => Q.openEnds L k (s z) (c z) f η gm gp

/-- For z = 1 these are the matrices of `Bridge.Lines`. -/
theorem tau_eq (L : ℕ) (t : ℝ) (u : ℂ) (d : Boundary) : tau L t u d = tauZ 1 (I*t) L u d := by cases d <;> rfl

section Sel
variable {L k : ℕ} {z : ℂ} {t : ℝ}

/-- A joint eigenvector v of the transfer matrices (eq:tau) with the eigenvalues f(u) is, in the sector with k down spins, an
eigenvector of the transfer matrices of `Bridge.EndsAxis` with the eigenvalues f(u) for periodic and f(-u-η) for open chains. -/
theorem joint_of_tau {d : Boundary} {v : Spins L → ℂ} {f : ℂ → ℂ} (h : ∀ u, tauZ z (I*t) L u d *ᵥ v = f u • v) (u : ℂ) :
    transferZ d.per L k z t d.fst d.snd u *ᵥ (restr k v).ofLp = flipU d t f u • (restr k v).ofLp := by
  cases d with
  | twisted φ => exact restr_eigen (fun w s => per_restrict _ _ _ _ _ w s) (h u)
  | fields gm gp =>
    refine restr_eigen (A := opFull (List.finRange L) z (I*t) (coefficient z (I*t) gm) (coefficient z (I*t) gp) u)
      (fun w s => op_restrict _ _ _ _ _ _ w s) ?_
    have h2 := op_crossZ (List.nodup_finRange L) z (I*t) (coefficient z (I*t) gm) (coefficient z (I*t) gp) (-u - I*t)
    rw [show -(-u - I*t) - I*t = u by ring] at h2
    rw [h2]
    exact h (-u - I*t)

/-- The converse of `joint_of_tau`. -/
theorem tau_of_joint {d : Boundary} {v : Spins L → ℂ} (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) {f : ℂ → ℂ}
    (h : ∀ u, transferZ d.per L k z t d.fst d.snd u *ᵥ (restr k v).ofLp = f u • (restr k v).ofLp) (u : ℂ) :
    tauZ z (I*t) L u d *ᵥ v = flipU d t f u • v := by
  cases d with
  | twisted φ =>
    have h3 := lift_eigenvalue (perFull (down L) z (I*t) (Q.twist φ) u) (fun N => Q.Generic.ABA.Limit.per N (down L) z (I*t)
      (Q.twist φ) u) (fun N => per_restrict _ _ _ _ _) (h u)
    rw [lift_restr hs] at h3
    exact h3
  | fields gm gp =>
    have h3 := lift_eigenvalue (opFull (List.finRange L) z (I*t) (coefficient z (I*t) gm) (coefficient z (I*t) gp) (-u - I*t))
      (fun N => Q.Generic.ABA.Limit.op N (List.finRange L) z (I*t) (coefficient z (I*t) gm) (coefficient z (I*t) gp) (-u - I*t))
      (fun N => op_restrict _ _ _ _ _ _) (h (-u - I*t))
    rw [lift_restr hs, op_crossZ (List.nodup_finRange L)] at h3
    exact h3
end Sel

section TQ
variable {L k : ℕ} {t : ℝ}

/-- (eq:TQ) for open ends is invariant under u → -u-η, because 𝗌 is odd and Q is even. -/
theorem open_flipZ {s c : ℂ → ℂ} (hs : ∀ u, s (-u) = -s u) {η : ℂ} {f : ℂ → ℂ} {gm gp : ℝ} {q : Fin (k+1) → ℂ}
    (h : (Q.openEnds L k s c f η gm gp).RealSolution q) :
    (Q.openEnds L k s c (fun u => f (-u-η)) η gm gp).RealSolution q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun u => ?_, h3⟩
  have ev : ∀ w, (Q.openEnds L k s c f η gm gp).eval q (-w) = (Q.openEnds L k s c f η gm gp).eval q w := fun w => by
    simp only [Q.Equation.eval, Q.openEnds, neg_div, hs, neg_sq]
  have h4 := h2 (-u-η)
  change s (2*(-u-η)+η) * f (-u-η) * (Q.openEnds L k s c f η gm gp).eval q (2*(-u-η)+η) =
    s (2*(-u-η)+2*η) * Q.ends s c η gm gp (-u-η) * s (-u-η+η)^(2*L) * (Q.openEnds L k s c f η gm gp).eval q (2*(-u-η)-η) +
      s (2*(-u-η)) * Q.ends s c η gm gp (-(-u-η)-η) * s (-u-η)^(2*L) *
        (Q.openEnds L k s c f η gm gp).eval q (2*(-u-η)+3*η) at h4
  rw [show 2*(-u-η)+η = -(2*u+η) by ring, show 2*(-u-η)-η = -(2*u+3*η) by ring, show 2*(-u-η)+3*η = -(2*u-η) by ring,
    show 2*(-u-η)+2*η = -(2*u) by ring, show 2*(-u-η) = -(2*u+2*η) by ring, ev, ev, ev, hs, hs, hs,
    show -u-η+η = -u by ring, show -(-u-η)-η = u by ring, hs, show -u-η = -(u+η) by ring, hs, (even_two_mul L).neg_pow,
    (even_two_mul L).neg_pow, ← show -u-η = -(u+η) by ring] at h4
  change s (2*u+η) * f (-u-η) * (Q.openEnds L k s c f η gm gp).eval q (2*u+η) =
    s (2*u+2*η) * Q.ends s c η gm gp u * s (u+η)^(2*L) * (Q.openEnds L k s c f η gm gp).eval q (2*u-η) +
      s (2*u) * Q.ends s c η gm gp (-u-η) * s u^(2*L) * (Q.openEnds L k s c f η gm gp).eval q (2*u+3*η)
  linear_combination -h4

theorem flip_flip (d : Boundary) (t : ℝ) (f : ℂ → ℂ) : flipU d t (flipU d t f) = f := by
  cases d with
  | twisted φ => rfl
  | fields gm gp =>
    funext u
    change f (-(-u - I*t) - I*t) = f u
    congr 1; ring

/-- (eq:TQ) for the eigenvalues of `tauZ` and for those of the matrices of `Bridge.EndsAxis`. -/
theorem equation_of_tq {z : ℂ} {d : Boundary} {f : ℂ → ℂ} {q : Fin (k+1) → ℂ} (h : (tqZ z (I*t) L k f d).RealSolution q) :
    (equationZ d.per L k z t d.fst d.snd (flipU d t f)).RealSolution q := by
  cases d with
  | twisted φ => exact h
  | fields gm gp => exact open_flipZ (s_odd z) h

theorem tq_of_equation {z : ℂ} {d : Boundary} {f : ℂ → ℂ} {q : Fin (k+1) → ℂ}
    (h : (equationZ d.per L k z t d.fst d.snd f).RealSolution q) : (tqZ z (I*t) L k (flipU d t f) d).RealSolution q := by
  cases d with
  | twisted φ => exact h
  | fields gm gp => exact open_flipZ (s_odd z) h

/-- The polynomial does not depend on the function f. -/
theorem eval_eqZ (z η : ℂ) (d : Boundary) (f : ℂ → ℂ) (q : Fin (k+1) → ℂ) (x : ℂ) :
    (tqZ z η L k f d).eval q x = Bax.poly (s z) (c z) q (ends d.per d.fst d.snd) x := by
  cases d <;> rfl
end TQ

/-! ### The regimes and the roots -/

/-- **The roots of a line.**  For the chain of L sites, the regime R with the weight 𝗌(u) = z⁻¹ sinh zu, η = it, and the boundary
parameters d: v is an eigenvector of all transfer matrices (eq:tau), and r are the roots of a projective Baxter polynomial Q of
degree k that solves (eq:TQ) for the eigenvalues of v and is real, Q(w̄) = conj Q(w), as in Lemma 2.1; for open chains both lifts
are listed. -/
def IsLineZ (z : ℂ) (R : Regime) (L k : ℕ) (d : Boundary) (v : Spins L → ℂ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) : Prop :=
  ∃ (f : ℂ → ℂ) (q : Fin (k+1) → ℂ) (C : ℂ), (∀ u, tauZ z (I*R.t) L u d *ᵥ v = f u • v) ∧
    (tqZ z (I*R.t) L k f d).RealSolution q ∧ C ≠ 0 ∧ ∀ x, (tqZ z (I*R.t) L k f d).eval q x = C * R.Q r x

/-- **The roots `r i` of the joint eigenvectors ψ_i in the transformed convention**, 01_statement.tex, l. 30-39 and 56-65: with
M = M_i, k = min(M, L-M), the vector `turned` and the boundary parameters `Boundary.conv` of the statement files.  The anisotropy
of the chain is Δ for neg = false and -Δ for neg = true, Δ ≥ 1; the regime is `rational` with z = 0 for Δ = 1 and
`trigonometric Δ` with z = i for Δ > 1. -/
def RootsZ (z : ℂ) (R : Regime) {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (B : JointBasis J h' (turn neg Δ) e n)
    (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E) : Prop :=
  ∀ i, IsLineZ z R (n+2) (B.minority i) ((e.conv J neg fun _ => B.M i).at (n+2))
    (turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i)) (r i)

/-- The regime R with the weight 𝗌(u) = z⁻¹ sinh zu belongs to the anisotropy Δ ≥ 0 (table in 01_statement.tex, l. 45-52).  These
facts hold in all regimes: `model_rational`, `model_trigonometric`. -/
structure Model (z : ℂ) (R : Regime) (Δ : ℝ) : Prop where
  real : conj z = z ∨ conj z = -z
  one : z = 0 → R.t = 1
  ne : s z (I*R.t) ≠ 0
  aniso : c z (I*R.t) = Δ
  s_eq : s z = R.s
  c_eq : c z = R.c
  /-- Every projective Baxter polynomial has a list of rk roots. -/
  list : ∀ (e : Lim.Ends) {k : ℕ} {q : Fin (k+1) → ℂ}, Bax.poly R.s R.c q e ≠ 0 →
    ∃ (r : Fin (e.r * k) → ℂ ⊕ R.E) (C : ℂ), C ≠ 0 ∧ ∀ x, Bax.poly R.s R.c q e x = C * R.Q r x

/-- Δ = 1. -/
theorem model_rational : Model 0 rational 1 where
  real := Or.inl (map_zero _)
  one _ := rfl
  ne := by
    rw [s_zero]
    change I * ((1:ℝ):ℂ) ≠ 0
    simp
  aniso := by rw [c_zero]; simp
  s_eq := by rw [s_zero]; rfl
  c_eq := by rw [c_zero]; rfl
  list e k q hq := by
    obtain ⟨r, C, hC, h⟩ := Bax.roots_line e hq
    let r' : Fin (e.r * k) → ℂ ⊕ Unit := fun i => (r i).elim (.inr ()) .inl
    have e1 : r = fun i => Regime.toSph (r' i) := funext fun i => by
      change r i = Regime.toSph ((r i).elim (.inr ()) .inl)
      induction r i using OnePoint.rec <;> rfl
    have e2 : Lim.Qline r = rational.Q r' := (congrArg Lim.Qline e1).trans (Main.Qline_eq r')
    exact ⟨r', C, hC, fun x => (h x).trans (congrArg (C * ·) (congrFun e2 x))⟩

/-- Δ > 1. -/
theorem model_trigonometric {Δ : ℝ} (hΔ : 1 < Δ) : Model I (trigonometric Δ) Δ where
  real := Or.inr Complex.conj_I
  one h := (Complex.I_ne_zero h).elim
  ne := (Q.Generic.ABA.Limit.trig_denominator _).mpr (Real.arcosh_pos hΔ).ne'
  aniso := by
    change c I (I * Real.arcosh Δ) = Δ
    rw [c_I, mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh hΔ.le]
  s_eq := s_I
  c_eq := c_I
  list e k q hq := by
    obtain ⟨r, C, hC, h⟩ := Bax.roots_circ e hq
    exact ⟨r, C, hC, fun x => (h x).trans (by rw [Main.Qcirc_eq (Δ := Δ)])⟩

/-! ### The transformed convention -/

section Turn
variable {L M k : ℕ} {ψ v : Spins L → ℂ} {f : ℂ → ℂ} {z η : ℂ}

/-- Spin reversal maps the joint eigenvectors of the transfer matrices with φ, g_± to those with -φ, -g_±. -/
theorem tau_rvsZ {d : Boundary} (h : ∀ u, tauZ z η L u d *ᵥ ψ = f u • ψ) (u : ℂ) :
    tauZ z η L u d.rvs *ᵥ (F L *ᵥ ψ) = ((if d.per then Q.twist (-d.ang) else 1) * f u) • (F L *ᵥ ψ) := by
  have h2 := rotate_eigen (F_sq L) (h u)
  cases d with
  | twisted φ =>
    change spinMatrix (perFull (down L) z η (Q.twist (-φ)) u) *ᵥ (F L *ᵥ ψ) = (Q.twist (-φ) * f u) • (F L *ᵥ ψ)
    rw [reverse_periodic, reversal_apply, Matrix.smul_mulVec, ← smul_smul]
    exact congrArg _ h2
  | fields gm gp =>
    change spinMatrix (opFull (down L) z η (coefficient z η (-gp)) (coefficient z η (-gm)) u) *ᵥ (F L *ᵥ ψ) =
      (1 * f u) • (F L *ᵥ ψ)
    rw [reverse_open_fields, reversal_apply, one_mul]
    exact h2

/-- (eq:negtau) for the weights sinh (Ω = iπ) and sin (Ω = π): the staggered conjugation maps the joint eigenvectors of the
transfer matrices with η to those with Ω-η and the parameters φ+πL, -g_±. -/
theorem tau_altZ {Ω : ℂ} (hp : Period z Ω) {d : Boundary} (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M)
    (h : ∀ u, tauZ z (Ω-η) L u d *ᵥ ψ = f u • ψ) (u : ℂ) :
    tauZ z η L u (d.alt L) *ᵥ (V L *ᵥ ψ) = ((if d.per then (-1)^M else -1) * f (-u)) • (V L *ᵥ ψ) := by
  cases d with
  | twisted φ =>
    have h1 := hp.periodic_physical (Ω-η) (-u) φ L M
    rw [sub_sub_cancel, neg_neg] at h1
    have h2 := rotate_eigen (V_sq L) (h (-u))
    change spinMatrix (perFull (down L) z η (Q.twist (φ + π * L)) u) *ᵥ (V L *ᵥ ψ) = ((-1)^M * f (-u)) • (V L *ᵥ ψ)
    change (V L * spinMatrix (perFull (down L) z (Ω-η) (Q.twist φ) (-u)) * V L) *ᵥ (V L *ᵥ ψ) = _ at h2
    have h3 : Gibbs.sector L M *ᵥ (V L *ᵥ ψ) = V L *ᵥ ψ := sector_fix (V_supp hs)
    conv_lhs => rw [← h3]
    rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h3, h2, smul_smul]
  | fields gm gp =>
    have h1 := hp.open_fields (Ω-η) (-u) gp gm (Or.inl rfl : down L = down L ∨ _)
    rw [sub_sub_cancel, neg_neg] at h1
    have h2 := rotate_eigen (V_sq L) (h (-u))
    change spinMatrix (opFull (down L) z η (coefficient z η (-gp)) (coefficient z η (-gm)) u) *ᵥ (V L *ᵥ ψ) =
      (-1 * f (-u)) • (V L *ᵥ ψ)
    change (V L * spinMatrix (opFull (down L) z (Ω-η) (coefficient z (Ω-η) gp) (coefficient z (Ω-η) gm) (-u)) * V L) *ᵥ
      (V L *ᵥ ψ) = _ at h2
    rw [h1, Matrix.neg_mulVec, h2, neg_one_mul, neg_smul]

/-- **The reduction for the transfer matrices**, 01_statement.tex, l. 30-39, and (eq:negtau): if ψ is a joint eigenvector of N and
of the transfer matrices of the chain itself, with η for neg = false and Ω-η for neg = true, then the transformed vector is a
joint eigenvector of the transfer matrices with η and the parameters `Boundary.conv`.  For Δ < -1 this is the case z = i, Ω = π,
η = i arcosh|Δ|. -/
theorem tau_turnedZ {Ω : ℂ} (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) (J : ℝ) (neg : Bool) (hp : neg = true → Period z Ω)
    (e : Boundary) {N : ℕ → ℕ} (hN : N (L-2) = M) (h : ∀ u, tauZ z (if neg then Ω-η else η) L u (e.unit J) *ᵥ ψ = f u • ψ) :
    ∃ f' : ℂ → ℂ, ∀ u, tauZ z η L u ((e.conv J neg N).at L) *ᵥ turned neg (decide (L < 2*M)) ψ =
      f' u • turned neg (decide (L < 2*M)) ψ := by
  have h2 : ∃ f1 : ℂ → ℂ, ∀ u, tauZ z η L u (if neg then (e.unit J).alt L else e.unit J) *ᵥ ((if neg then V L else 1) *ᵥ ψ) =
      f1 u • ((if neg then V L else 1) *ᵥ ψ) := by
    cases neg
    · exact ⟨f, fun u => by simpa using h u⟩
    · have h3 : ∀ u, tauZ z (Ω-η) L u (e.unit J) *ᵥ ψ = f u • ψ := h
      exact ⟨_, tau_altZ (hp rfl) hs h3⟩
  obtain ⟨f1, h2⟩ := h2
  rw [conv_at, turned_eq, hN]
  dsimp only
  by_cases hr : L < 2*M
  · simp only [hr, decide_true, ite_true]
    exact ⟨_, tau_rvsZ h2⟩
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec]
    exact ⟨f1, h2⟩
end Turn

/-! ### Lemma 2.1 -/

section Line
variable {z : ℂ} {R : Regime} {Δ : ℝ} (W : Model z R Δ)
include W

/-- **Lemma 2.1** for the transfer matrices (eq:tau): every joint eigenvector with k down spins has roots. -/
theorem line_existsZ {L k : ℕ} {d : Boundary} {v : Spins L → ℂ} {f : ℂ → ℂ} (hv : v ≠ 0)
    (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) (h : ∀ u, tauZ z (I*R.t) L u d *ᵥ v = f u • v) :
    ∃ r : Fin (d.r * k) → ℂ ⊕ R.E, IsLineZ z R L k d v r := by
  have h1 := joint_of_tau (k := k) h
  have h2 := restr_ne hv hs
  have h3 : ∃ q : Fin (k+1) → ℂ, (equationZ d.per L k z R.t d.fst d.snd (flipU d R.t f)).RealSolution q := by
    cases d with
    | twisted φ =>
      obtain ⟨q, -, -, hq⟩ := Q.Generic.ABA.Limit.periodic_Q (List.nodup_reverse.mpr (List.nodup_finRange L)) (l := down L)
        (by simp [down]) W.real R.t φ h2 h1
      exact ⟨q, hq⟩
    | fields gm gp =>
      exact Q.Generic.ABA.Limit.open_Q (List.nodup_finRange L) (fun j => List.mem_finRange j) W.real R.t gm gp h2 h1
  obtain ⟨q, hq⟩ := h3
  have hq2 := tq_of_equation hq
  rw [flip_flip] at hq2
  have h4 : Bax.poly R.s R.c q (ends d.per d.fst d.snd) ≠ 0 := by
    rw [← W.s_eq, ← W.c_eq]
    intro h0
    exact hq2.1 (funext fun x => (eval_eqZ z _ d f q x).trans (congrFun h0 x))
  have h5 := W.list (ends d.per d.fst d.snd) h4
  have h6 : (ends d.per d.fst d.snd).r = d.r := by cases d <;> rfl
  rw [h6] at h5
  obtain ⟨r, C, hC, hr⟩ := h5
  exact ⟨r, f, q, C, h, hq2, hC, fun x => by rw [eval_eqZ, W.s_eq, W.c_eq, hr]⟩

/-- **Lemma 2.1 and the reductions**: if ψ_i are joint eigenvectors of 𝐇, N and, in the transformed convention, of the transfer
matrices (eq:tau), there are roots in the sense of `RootsZ`. -/
theorem roots_existZ {J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (B : JointBasis J h' (turn neg Δ) e n)
    (h : ∀ i, ∃ f : ℂ → ℂ, ∀ u, tauZ z (I*R.t) (n+2) u ((e.conv J neg fun _ => B.M i).at (n+2)) *ᵥ
      turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i) = f u • turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i)) :
    ∃ r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E, RootsZ z R B r := by
  have key : ∀ i, ∃ r : Fin (e.r * B.minority i) → ℂ ⊕ R.E, IsLineZ z R (n+2) (B.minority i)
      ((e.conv J neg fun _ => B.M i).at (n+2)) (turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i)) r := by
    intro i
    obtain ⟨f, hf⟩ := h i
    have h1 := line_existsZ W (k := B.minority i) (turned_ne (basis_ne B i)) (turned_supp (basis_supp B i) (B.M_le i) neg) hf
    rwa [conv_at_r] at h1
  choose r hr using key
  exact ⟨r, hr⟩
end Line

/-! ### Existence -/

section Exist
variable {z : ℂ} {R : Regime} {Δ : ℝ} (W : Model z R Δ)
include W

/-- **The energy**: a joint eigenvector of the transfer matrices (eq:tau) is an eigenvector of 𝐇 for every length L ≥ 2. -/
theorem energyZ {n : ℕ} {d : Boundary} {v : EuclideanSpace ℂ (Spins (n+2))} (hv : ‖v‖ = 1) {f : ℂ → ℂ}
    (h : ∀ u, tauZ z (I*R.t) (n+2) u d *ᵥ v.ofLp = f u • v.ofLp) :
    ∃ E : ℝ, boldH 1 0 Δ d n *ᵥ v.ofLp = (E:ℂ) • v.ofLp := by
  rw [boldH_sel one_ne_zero, unit_one]
  cases d with
  | twisted φ =>
    exact Q.Generic.ABA.Energy.periodic_family (Nat.le_add_left 2 n) W.one W.ne W.aniso hv fun u => ⟨f u, h u⟩
  | fields gm gp =>
    exact Q.Generic.ABA.Energy.open_family (Nat.le_add_left 2 n) W.one W.ne W.aniso hv fun u => ⟨f u, h u⟩

/-- **Existence.**  For every length, both signs of the anisotropy and all boundary terms there is an orthonormal basis of joint
eigenvectors of 𝐇, N and, in the transformed convention, of the transfer matrices (eq:tau), and it has roots. -/
theorem exists_basisZ {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (n : ℕ) :
    ∃ (B : JointBasis J h' (turn neg Δ) e n) (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E), RootsZ z R B r := by
  let d : Boundary := (e.conv J neg fun _ => 0).at (n+2)
  have hd : d = if neg then (e.unit J).alt (n+2) else e.unit J := by
    have h1 := conv_at J neg (fun _ => 0) e (n+2)
    simpa using h1
  choose U f hU using fun M => exists_jointZ W.real d.per (n+2) M R.t d.fst d.snd
  let x : Spins (n+2) → Σ M, Sector (n+2) M := fun i => ⟨_, ⟨(Step33.WallCount.bits (n+2)).symm i, rfl⟩⟩
  have hx : Function.Injective x := fun i j h => by
    have h1 : ((x i).2).val = ((x j).2).val := by rw [h]
    exact (Step33.WallCount.bits (n+2)).symm.injective h1
  have ht : ∀ i u, tauZ z (I*R.t) (n+2) u d *ᵥ st U (x i) = flipU d R.t (f (x i).1 (x i).2) u • st U (x i) := fun i =>
    tau_of_joint (st_supp U (x i)) fun u => by
      rw [restr_st]
      exact hU (x i).1 (x i).2 u
  choose E hE using fun i => energyZ W (Gibbs.Bond.lift_unit (spinBasis (U (x i).1)) (x i).2) (ht i)
  let ψ : Spins (n+2) → Spins (n+2) → ℂ := fun i => back neg false (st U (x i))
  have hψ : ∀ i, (if neg then V (n+2) else 1) *ᵥ ψ i = st U (x i) := fun i => by
    have h1 := turned_back neg false (st U (x i))
    rw [turned_eq] at h1
    simpa only [Bool.false_eq_true, ite_false, Matrix.one_mulVec] using h1
  have hs : ∀ i σ, ψ i σ ≠ 0 → Bethe.numberDown σ = (x i).1 := fun i σ h => by
    have h1 : ψ i = (if neg then V (n+2) else 1) *ᵥ st U (x i) := by
      change (if neg then V (n+2) else 1) *ᵥ ((if false = true then F (n+2) else 1) *ᵥ st U (x i)) = _
      rw [ite_eq_right Bool.false_ne_true, Matrix.one_mulVec]
    rw [h1] at h
    cases neg
    · rw [ite_eq_right Bool.false_ne_true, Matrix.one_mulVec] at h
      exact st_supp U (x i) σ h
    · exact V_supp (st_supp U (x i)) σ h
  let B : JointBasis J h' (turn neg Δ) e n := ⟨ψ, fun i => turn neg (E i), fun i => (x i).1, fun i j => by
      rw [← turned_inner neg false, turned_back, turned_back, st_orth]
      exact if_congr hx.eq_iff rfl rfl,
    fun i => by
      have h1 := boldH_back (neg := neg) (h' := h') hJ (M := fun _ => 0) (hE i)
      simp only [mul_zero, Nat.not_lt_zero, decide_false] at h1
      exact h1,
    fun i => numN_action (hs i)⟩
  refine ⟨B, roots_existZ W B fun i => ?_⟩
  have h2 : ∀ u, tauZ z (I*R.t) (n+2) u (if neg then (e.unit J).alt (n+2) else e.unit J) *ᵥ st U (x i) =
      flipU d R.t (f (x i).1 (x i).2) u • st U (x i) := by rw [← hd]; exact ht i
  rw [conv_at, turned_eq]
  change ∃ f : ℂ → ℂ, ∀ u, tauZ z (I*R.t) (n+2) u _ *ᵥ (_ *ᵥ ((if neg then V (n+2) else 1) *ᵥ ψ i)) = f u • _ *ᵥ
    ((if neg then V (n+2) else 1) *ᵥ ψ i)
  rw [hψ]
  dsimp only
  by_cases hr : n+2 < 2 * B.M i
  · simp only [hr, decide_true, ite_true]
    exact ⟨_, tau_rvsZ h2⟩
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec]
    exact ⟨_, h2⟩
end Exist

#print axioms op_crossZ
#print axioms joint_of_tau
#print axioms tau_of_joint
#print axioms equation_of_tq
#print axioms model_rational
#print axioms model_trigonometric
#print axioms tau_altZ
#print axioms tau_turnedZ
#print axioms line_existsZ
#print axioms roots_existZ
#print axioms energyZ
#print axioms exists_basisZ
end XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
end

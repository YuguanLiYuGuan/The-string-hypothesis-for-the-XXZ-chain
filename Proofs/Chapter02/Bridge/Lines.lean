import Bridge.ThmA
import Bridge.Press
import StringsIX.FlipIXFinal
import AnnalsGibbs.ClaudeTBAMainI3

/-!
The lines of the finite chain in the statement files and in StringsIX, |Δ| < 1.

`tau` is the transfer matrix (eq:tau) in the basis of the spin configurations, `Roots B r` says that `r i` are the roots of the
projective Baxter polynomials of the vectors ψ_i of `Main.JointBasis` in the transformed convention of 01_statement.tex, l. 30-39.
The conventions of the statement files are compared with the actual matrices:

- `true` is a down spin in `Main.Spins`, in the Hamiltonian of StringsIX and in the sectors `Sector L k`; the all-up vector is the
  vacuum of the algebraic Bethe ansatz.
- `Selection.transfer true` is τ^per(u) of (eq:tau).  `Selection.transfer false` has the sites in the opposite order, g_- in the
  outer, g_+ in the inner boundary factor; it is τ^op(-u-η) (`op_cross`, `sel_of_tau`).
- Conjugation by V = ∏_{2∣j}σ_j^z and the reversal F of all spins change 𝐇 and the transfer matrices as in l. 30-35 and
  (eq:negtau), and the parameters after both transformations are those of `Main.Boundary.conv` (`conv_at`, `boldH_alt`,
  `boldH_rvs`, `boldH_turned`, `tau_alt`, `tau_rvs`, `tau_turned`).
- Lemma 2.1 gives the polynomials and their roots for every joint eigenbasis (`line_exists`, `roots_exist`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter
open scoped Topology Real ComplexConjugate Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Q.Generic Gibbs.Bond.FlipIX
open Q.Generic.ABA.Limit (perFull opFull row site diag)
open Q.Generic.ABA.Limit.Negative (down coefficient Period)
open Complex (I)

/-! ### Crossing -/

/-- The sign ε_aε_d of the two auxiliary spins a, d. -/
def eps (a d : Bool) : ℂ := if a = d then 1 else -1

section Cross
variable {L : ℕ}

theorem site_cross (i : Fin L) (η u : ℂ) (a d : Bool) :
    site i 1 η (-u-η) a d = -eps a d • site i 1 η u (!d) (!a) := by
  have hs := Q.Generic.ABA.Limit.Negative.hyperbolic
  have e1 : Q.Generic.ABA.Limit.s 1 (-u-η) = -Q.Generic.ABA.Limit.s 1 (u+η) := by
    rw [show -u-η = -(u+η) by ring, hs.odd_s]
  have e2 : Q.Generic.ABA.Limit.s 1 (-u-η+η) = -Q.Generic.ABA.Limit.s 1 u := by
    rw [show -u-η+η = -u by ring, hs.odd_s]
  ext r t
  cases a <;> cases d <;>
    simp only [site, Block.full, Matrix.of_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, e1, e2, eps, reduceCtorEq, neg_neg, one_mul, neg_mul]
  all_goals split_ifs <;> simp

theorem site_comm {i j : Fin L} (h : i ≠ j) (η u v : ℂ) (a b c d : Bool) :
    Commute (site i 1 η u a b) (site j 1 η v c d) := by
  rw [Q.Generic.ABA.Limit.site_scale one_ne_zero, Q.Generic.ABA.Limit.site_scale one_ne_zero]
  simp only [Matrix.smul_apply, inv_one, one_smul]
  exact Q.Generic.ABA.distant h _ _ _ _ _ _ _

theorem row_cons (i : Fin L) (l : List (Fin L)) (η u : ℂ) (a d : Bool) :
    row (i :: l) 1 η u a d = site i 1 η u a false * row l 1 η u false d + site i 1 η u a true * row l 1 η u true d := by
  have h : row (i :: l) 1 η u = site i 1 η u * row l 1 η u := by simp [row]
  rw [h, Matrix.mul_apply, Fintype.sum_bool, add_comm]

theorem row_concat (i : Fin L) (l : List (Fin L)) (η u : ℂ) (a d : Bool) :
    row (l ++ [i]) 1 η u a d = row l 1 η u a false * site i 1 η u false d + row l 1 η u a true * site i 1 η u true d := by
  have h : row (l ++ [i]) 1 η u = row l 1 η u * site i 1 η u := by simp [row]
  rw [h, Matrix.mul_apply, Fintype.sum_bool, add_comm]

theorem site_row_comm {i : Fin L} : ∀ {l : List (Fin L)}, i ∉ l → ∀ (η u v : ℂ) (a b c d : Bool),
    Commute (site i 1 η u a b) (row l 1 η v c d)
  | [], _, η, u, v, a, b, c, d => by
    have h : row ([] : List (Fin L)) 1 η v c d = if c = d then 1 else 0 := by
      simp only [row, List.map_nil, List.prod_nil, Matrix.one_apply]
    rw [h]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | j :: l, h, η, u, v, a, b, c, d => by
    rw [List.mem_cons, not_or] at h
    rw [row_cons]
    exact ((site_comm h.1 _ _ _ _ _ _ _).mul_right (site_row_comm h.2 _ _ _ _ _ _ _)).add_right
      ((site_comm h.1 _ _ _ _ _ _ _).mul_right (site_row_comm h.2 _ _ _ _ _ _ _))

/-- Crossing for the monodromy matrix: T_{ad}(-u-η) = (-1)^{|l|}ε_aε_d T'_{d̄ā}(u), T' with the sites in the opposite order. -/
theorem row_cross (η u : ℂ) : ∀ {l : List (Fin L)}, l.Nodup → ∀ a d : Bool,
    row l 1 η (-u-η) a d = ((-1)^l.length * eps a d) • row l.reverse 1 η u (!d) (!a)
  | [], _, a, d => by
    simp only [row, List.reverse_nil, List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero, one_mul]
    cases a <;> cases d <;> simp [eps]
  | i :: l, h, a, d => by
    rw [List.nodup_cons] at h
    have h2 : i ∉ l.reverse := by simpa using h.1
    rw [row_cons, List.reverse_cons, row_concat, site_cross, site_cross, row_cross η u h.2, row_cross η u h.2,
      ← (site_row_comm h2 η u u _ _ _ _).eq, ← (site_row_comm h2 η u u _ _ _ _).eq, List.length_cons, pow_succ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, Bool.not_false, Bool.not_true]
    rw [add_comm]
    congr 2 <;> cases a <;> cases d <;> simp [eps]

theorem pair_cross (η u : ℂ) {l : List (Fin L)} (hl : l.Nodup) (a d : Bool) :
    row l 1 η (-u-η) a d * row l.reverse 1 η (-u-η) d a = row l.reverse 1 η u (!d) (!a) * row l 1 η u (!a) (!d) := by
  rw [row_cross η u hl, row_cross η u (List.nodup_reverse.2 hl), List.reverse_reverse, smul_mul_assoc, mul_smul_comm, smul_smul,
    List.length_reverse]
  have h : ((-1:ℂ))^l.length * (-1)^l.length = 1 := by rw [← mul_pow]; simp
  have h2 : (-1 : ℂ) ^ l.length * eps a d * ((-1) ^ l.length * eps d a) = 1 := by
    rw [mul_mul_mul_comm, h]; cases a <;> cases d <;> simp [eps]
  rw [h2, one_smul]

/-- **Crossing of the open transfer matrix**: u → -u-η exchanges the order of the sites and the two boundary factors. -/
theorem op_cross {l : List (Fin L)} (hl : l.Nodup) (η p q u : ℂ) :
    opFull l 1 η p q (-u-η) = opFull l.reverse 1 η q p u := by
  simp only [opFull, diag, List.reverse_reverse, pair_cross η u hl, Bool.not_false, Bool.not_true]
  rw [show -u-η+η = -u by ring, show -(-u-η)-η = u by ring, show -(-u-η) = u+η by ring]
  simp only [smul_add, smul_smul]
  rw [mul_comm (Q.Generic.ABA.Limit.b 1 p (-u)), mul_comm (Q.Generic.ABA.Limit.b 1 p (-u)),
    mul_comm (Q.Generic.ABA.Limit.b 1 p u), mul_comm (Q.Generic.ABA.Limit.b 1 p u)]
  abel
end Cross

/-! ### The transfer matrices of the paper -/

/-- The transfer matrices (eq:tau), η = it, in the basis of the spin configurations: τ^per(u) = tr_a(diag(1,e^{-iφ})U^→(u)) and
τ^op(u) = tr_a(K⁺(u)U^→(u)K⁻(u)U^←(u)), U^→ = R_{aL}⋯R_{a1}, with g_- at the site 1 and g_+ at the site L.  The parameters of
`Boundary` are φ, and g_-, g_+ (in units of J). -/
def tau (L : ℕ) (t : ℝ) (u : ℂ) : Boundary → Matrix (Spins L) (Spins L) ℂ
  | .twisted φ => spinMatrix (perFull (down L) 1 (I*t) (Q.twist φ) u)
  | .fields gm gp => spinMatrix (opFull (down L) 1 (I*t) (coefficient 1 (I*t) gp) (coefficient 1 (I*t) gm) u)

/-- The equation (eq:TQ) for polynomials of degree at most k. -/
def tq (L k : ℕ) (t : ℝ) (f : ℂ → ℂ) : Boundary → Q.Equation (Fin (k+1))
  | .twisted φ => Q.periodic L k Complex.sinh Complex.cosh f (I*t) (Q.twist φ)
  | .fields gm gp => Q.openEnds L k Complex.sinh Complex.cosh f (I*t) gm gp

/-- The parameters of the boundary in the order of `Selection.transfer`: φ, or g_- at the site 1. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Boundary.fst : Boundary → ℝ
  | .twisted φ => φ
  | .fields gm _ => gm

/-- 0, or g_+ at the site L. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Boundary.snd : Boundary → ℝ
  | .twisted _ => 0
  | .fields _ gp => gp

/-- The components of a vector with k down spins, as a vector of the sector. -/
def restr {L : ℕ} (k : ℕ) (v : Spins L → ℂ) : EuclideanSpace ℂ (Sector L k) :=
  WithLp.toLp 2 fun s => v (Step33.WallCount.bits L s.val)

/-- The eigenvalue as a function of the spectral parameter of `Selection.transfer`. -/
def flipU (d : Boundary) (t : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := if d.per then f else fun u => f (-u - I*t)

section Sel
open Inversion.Reorder.Fusion
variable {L k : ℕ} {t : ℝ}

theorem coeff_ratio (g : ℝ) : coefficient 1 (I*t) g = Q.Generic.ABA.Open.ratio t g := by
  unfold coefficient Q.Generic.ABA.Open.ratio
  rw [Q.Generic.ABA.Limit.s_ne one_ne_zero]; simp

theorem restr_eigen {A : Op L} {T : Matrix (Sector L k) (Sector L k) ℂ}
    (hr : ∀ (w : Finset (Fin L) → ℂ) (s : Sector L k), (T *ᵥ fun j => w j.val) s = (A *ᵥ w) s.val)
    {v : Spins L → ℂ} {c : ℂ} (h : spinMatrix A *ᵥ v = c • v) : T *ᵥ (restr k v).ofLp = c • (restr k v).ofLp := by
  funext s
  have h1 := congrFun h (Step33.WallCount.bits L s.val)
  rw [spinMatrix_action] at h1
  exact (hr (fun s => v (Step33.WallCount.bits L s)) s).trans h1

/-- **The transfer matrices of StringsIX.**  A joint eigenvector v of the transfer matrices (eq:tau) with the eigenvalues f(u) is,
in the sector with k down spins, an eigenvector of `Selection.transfer` with the eigenvalues f(u) for periodic chains and f(-u-η)
for open chains; there the sites are taken in the opposite order, g_- in the outer and g_+ in the inner factor. -/
theorem sel_of_tau {d : Boundary} {v : Spins L → ℂ} {f : ℂ → ℂ} (h : ∀ u, tau L t u d *ᵥ v = f u • v) (u : ℂ) :
    Selection.transfer d.per L k t d.fst d.snd u *ᵥ (restr k v).ofLp = flipU d t f u • (restr k v).ofLp := by
  cases d with
  | twisted φ =>
    have h1 : Selection.transfer true L k t φ 0 u = Q.Generic.ABA.Limit.per k (down L) 1 (I*t) (Q.twist φ) u := by
      rw [Q.Generic.ABA.Limit.per_scale one_ne_zero]; simp [Selection.transfer]; rfl
    change Selection.transfer true L k t φ 0 u *ᵥ _ = f u • _
    rw [h1]
    exact restr_eigen (fun w s => Q.Generic.ABA.Limit.per_restrict _ _ _ _ _ w s) (h u)
  | fields gm gp =>
    have h1 : Selection.transfer false L k t gm gp u =
        Q.Generic.ABA.Limit.op k (List.finRange L) 1 (I*t) (coefficient 1 (I*t) gm) (coefficient 1 (I*t) gp) u := by
      rw [Q.Generic.ABA.Limit.op_scale one_ne_zero, coeff_ratio, coeff_ratio]; simp [Selection.transfer]
    change Selection.transfer false L k t gm gp u *ᵥ _ = f (-u - I*t) • _
    rw [h1]
    refine restr_eigen (fun w s => Q.Generic.ABA.Limit.op_restrict _ _ _ _ _ _ w s) ?_
    have h2 := op_cross (List.nodup_finRange L) (I*t) (coefficient 1 (I*t) gm) (coefficient 1 (I*t) gp) (-u - I*t)
    rw [show -(-u - I*t) - I*t = u by ring] at h2
    rw [h2]
    exact h (-u - I*t)

/-- (eq:TQ) for open ends is invariant under u → -u-η, because Q is even. -/
theorem open_flip {η : ℂ} {f : ℂ → ℂ} {gm gp : ℝ} {q : Fin (k+1) → ℂ}
    (h : (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).RealSolution q) :
    (Q.openEnds L k Complex.sinh Complex.cosh (fun u => f (-u-η)) η gm gp).RealSolution q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun u => ?_, h3⟩
  have ev : ∀ w, (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (-w) =
      (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q w := fun w => by
    simp only [Q.Equation.eval, Q.openEnds, neg_div, Complex.sinh_neg, neg_sq]
  have h4 := h2 (-u-η)
  have e1 : 2*(-u-η) + η = -(2*u+η) := by ring
  have e2 : 2*(-u-η) - η = -(2*u+3*η) := by ring
  have e3 : 2*(-u-η) + 3*η = -(2*u-η) := by ring
  have e4 : 2*(-u-η) + 2*η = -(2*u) := by ring
  have e5 : 2*(-u-η) = -(2*u+2*η) := by ring
  change Complex.sinh (2*(-u-η)+η) * f (-u-η) * (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*(-u-η)+η) =
    Complex.sinh (2*(-u-η)+2*η) * Q.ends Complex.sinh Complex.cosh η gm gp (-u-η) * Complex.sinh (-u-η+η)^(2*L) *
        (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*(-u-η)-η) +
      Complex.sinh (2*(-u-η)) * Q.ends Complex.sinh Complex.cosh η gm gp (-(-u-η)-η) * Complex.sinh (-u-η)^(2*L) *
        (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*(-u-η)+3*η) at h4
  rw [e1, e2, e3, e4, e5, ev, ev, ev, Complex.sinh_neg, Complex.sinh_neg, Complex.sinh_neg, show -u-η+η = -u by ring,
    show -(-u-η)-η = u by ring, Complex.sinh_neg, show -u-η = -(u+η) by ring, Complex.sinh_neg, (even_two_mul L).neg_pow,
    (even_two_mul L).neg_pow, ← show -u-η = -(u+η) by ring] at h4
  change Complex.sinh (2*u+η) * f (-u-η) * (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*u+η) =
    Complex.sinh (2*u+2*η) * Q.ends Complex.sinh Complex.cosh η gm gp u * Complex.sinh (u+η)^(2*L) *
        (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*u-η) +
      Complex.sinh (2*u) * Q.ends Complex.sinh Complex.cosh η gm gp (-u-η) * Complex.sinh u^(2*L) *
        (Q.openEnds L k Complex.sinh Complex.cosh f η gm gp).eval q (2*u+3*η)
  linear_combination -h4

theorem sel_of_tq {d : Boundary} {f : ℂ → ℂ} {q : Fin (k+1) → ℂ} (h : (tq L k t f d).RealSolution q) :
    (Selection.equation d.per L k t d.fst d.snd (flipU d t f)).RealSolution q := by
  cases d with
  | twisted φ => exact h
  | fields gm gp => exact open_flip h

/-- The polynomial does not depend on the function f. -/
theorem eval_eq (d : Boundary) (f : ℂ → ℂ) (q : Fin (k+1) → ℂ) (x : ℂ) :
    (tq L k t f d).eval q x = Bax.poly Complex.sinh Complex.cosh q (ends d.per d.fst d.snd) x := by
  cases d <;> rfl

theorem sel_eval (d : Boundary) (f : ℂ → ℂ) (q : Fin (k+1) → ℂ) (x : ℂ) :
    (Selection.equation d.per L k t d.fst d.snd f).eval q x =
      Bax.poly Complex.sinh Complex.cosh q (ends d.per d.fst d.snd) x := by
  cases d <;> rfl
end Sel

/-! ### The transformed convention -/

/-- φ, or g_± = h_±/J. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Boundary.unit (J : ℝ) : Boundary → Boundary
  | .twisted φ => .twisted φ
  | .fields hm hp => .fields (hm/J) (hp/J)

/-- Conjugation by ∏_{2∣j}σ_j^z: (φ,g_±) → (φ+πL,-g_±). -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Boundary.alt (L : ℕ) : Boundary → Boundary
  | .twisted φ => .twisted (φ + π * L)
  | .fields gm gp => .fields (-gm) (-gp)

/-- Spin reversal: (φ,g_±) → (-φ,-g_±). -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Boundary.rvs : Boundary → Boundary
  | .twisted φ => .twisted (-φ)
  | .fields gm gp => .fields (-gm) (-gp)

/-- The parameters of `Bdry` at the length L. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.at (e : Bdry) (L : ℕ) : Boundary :=
  match e with
  | .periodic φ => .twisted (φ L)
  | .opened gm gp rev => .fields (turn (rev L) gm) (turn (rev L) gp)

/-- The parameters `Boundary.conv` are the result of the two transformations of 01_statement.tex, l. 30-38. -/
theorem conv_at (J : ℝ) (neg : Bool) (M : ℕ → ℕ) (e : Boundary) (L : ℕ) : (e.conv J neg M).at L =
    let d := if neg then (e.unit J).alt L else e.unit J
    if L < 2 * M (L-2) then d.rvs else d := by
  cases e <;> cases neg <;> by_cases h : L < 2 * M (L-2) <;>
    simp [Boundary.conv, Bdry.at, Boundary.unit, Boundary.alt, Boundary.rvs, turn, h]

/-- The vector ∏_{2∣j}σ_j^zψ for neg = true, followed by the reversal of all spins for rev = true. -/
def turned {L : ℕ} (neg rev : Bool) (ψ : Spins L → ℂ) : Spins L → ℂ := fun σ =>
  let ρ : Spins L := if rev then fun j => !σ j else σ
  (if neg then ∏ j : Fin L, (if ρ j then (-1:ℂ)^j.val else 1) else 1) * ψ ρ

theorem turned_eq {L : ℕ} (neg rev : Bool) (ψ : Spins L → ℂ) :
    turned neg rev ψ = (if rev then F L else 1) *ᵥ ((if neg then V L else 1) *ᵥ ψ) := by
  have h1 : (if neg then V L else 1) *ᵥ ψ = fun σ => (if neg then sign σ else 1) * ψ σ := by
    cases neg
    · simp
    · funext σ; simp [V_action]
  rw [h1]
  cases rev
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mulVec]; rfl
  · simp only [ite_true, F_action]; rfl

section Turn
variable {L M : ℕ} {t : ℝ} {ψ : Spins L → ℂ} {f : ℂ → ℂ}

theorem sector_fix (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) : Gibbs.sector L M *ᵥ ψ = ψ := by
  funext σ
  rw [Gibbs.sector, Matrix.mulVec_diagonal]
  by_cases h : Bethe.numberDown σ = M
  · simp [h]
  · have : ψ σ = 0 := by_contra fun h' => h (hs σ h')
    simp [this]

theorem V_supp (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) (σ) (h : (V L *ᵥ ψ) σ ≠ 0) : Bethe.numberDown σ = M := by
  rw [V_action] at h
  exact hs σ (right_ne_zero_of_mul h)

/-- (eq:negtau): the staggered conjugation maps the joint eigenvectors of the transfer matrices with η = i(π-t) to those with
η = it and the parameters φ+πL, -g_±. -/
theorem tau_alt {d : Boundary} (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) (h : ∀ u, tau L (π-t) u d *ᵥ ψ = f u • ψ) (u : ℂ) :
    tau L t u (d.alt L) *ᵥ (V L *ᵥ ψ) = ((if d.per then (-1)^M else -1) * f (-u)) • (V L *ᵥ ψ) := by
  have hp := Q.Generic.ABA.Limit.Negative.hyperbolic
  have e1 : (π:ℂ) * I - I * ((π - t : ℝ) : ℂ) = I * t := by push_cast; ring
  cases d with
  | twisted φ =>
    have h1 := hp.periodic_physical (I * ((π - t : ℝ) : ℂ)) (-u) φ L M
    rw [e1, neg_neg] at h1
    have h2 := rotate_eigen (V_sq L) (h (-u))
    change spinMatrix (perFull (down L) 1 (I*t) (Q.twist (φ + π * L)) u) *ᵥ (V L *ᵥ ψ) = ((-1)^M * f (-u)) • (V L *ᵥ ψ)
    change (V L * spinMatrix (perFull (down L) 1 (I * ((π - t : ℝ) : ℂ)) (Q.twist φ) (-u)) * V L) *ᵥ (V L *ᵥ ψ) = _ at h2
    have h3 : Gibbs.sector L M *ᵥ (V L *ᵥ ψ) = V L *ᵥ ψ := sector_fix (V_supp hs)
    conv_lhs => rw [← h3]
    rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h3, h2, smul_smul]
  | fields gm gp =>
    have h1 := hp.open_fields (I * ((π - t : ℝ) : ℂ)) (-u) gp gm (Or.inl rfl : down L = down L ∨ _)
    rw [e1, neg_neg] at h1
    have h2 := rotate_eigen (V_sq L) (h (-u))
    change spinMatrix (opFull (down L) 1 (I*t) (coefficient 1 (I*t) (-gp)) (coefficient 1 (I*t) (-gm)) u) *ᵥ (V L *ᵥ ψ) =
      (-1 * f (-u)) • (V L *ᵥ ψ)
    change (V L * spinMatrix (opFull (down L) 1 (I * ((π - t : ℝ) : ℂ)) (coefficient 1 (I * ((π - t : ℝ) : ℂ)) gp)
      (coefficient 1 (I * ((π - t : ℝ) : ℂ)) gm) (-u)) * V L) *ᵥ (V L *ᵥ ψ) = _ at h2
    rw [h1, Matrix.neg_mulVec, h2, neg_one_mul, neg_smul]

/-- Spin reversal maps the joint eigenvectors of the transfer matrices with φ, g_± to those with -φ, -g_±. -/
theorem tau_rvs {d : Boundary} (h : ∀ u, tau L t u d *ᵥ ψ = f u • ψ) (u : ℂ) :
    tau L t u d.rvs *ᵥ (F L *ᵥ ψ) = ((if d.per then Q.twist (-d.ang) else 1) * f u) • (F L *ᵥ ψ) := by
  have h2 := rotate_eigen (F_sq L) (h u)
  cases d with
  | twisted φ =>
    change spinMatrix (perFull (down L) 1 (I*t) (Q.twist (-φ)) u) *ᵥ (F L *ᵥ ψ) = (Q.twist (-φ) * f u) • (F L *ᵥ ψ)
    rw [Q.Generic.ABA.Limit.Negative.reverse_periodic, reversal_apply, Matrix.smul_mulVec, ← smul_smul]
    exact congrArg _ h2
  | fields gm gp =>
    change spinMatrix (opFull (down L) 1 (I*t) (coefficient 1 (I*t) (-gp)) (coefficient 1 (I*t) (-gm)) u) *ᵥ (F L *ᵥ ψ) =
      (1 * f u) • (F L *ᵥ ψ)
    rw [Q.Generic.ABA.Limit.Negative.reverse_open_fields, reversal_apply, one_mul]
    exact h2
end Turn

/-! ### The Hamiltonian -/

section Ham
variable {n : ℕ}

theorem real_smul_mat (r : ℝ) (A : Matrix (Spins (n+2)) (Spins (n+2)) ℂ) : (r : ℂ) • A = r • A := by
  ext σ τ
  simp [Matrix.smul_apply, Complex.real_smul]

/-- 𝐇 of (1.1) is the Hamiltonian of the bridge to StringsIX, with the fields in units of J. -/
theorem boldH_reduced {J : ℝ} (hJ : J ≠ 0) (h Δ : ℝ) (e : Boundary) (n : ℕ) :
    boldH J h Δ e n = Gibbs.Bond.reduced Δ (e.hm/J) (e.hp/J) e.ang e.per (n+2) := by
  rw [boldH_eq, ← Gibbs.Bond.reduced_eq J h _ _ _ _ _ hJ]
  unfold Chain.bH Gibbs.Bond.dimensionless
  rw [physH_E, num_E]
  have e1 : (-2 / (J:ℂ)) = ((-2/J : ℝ) : ℂ) := by push_cast; rfl
  rw [e1]
  refine (real_smul_mat _ _).trans ?_
  congr 2

theorem boldH_unit {J : ℝ} (hJ : J ≠ 0) (h Δ : ℝ) (e : Boundary) (n : ℕ) : boldH J h Δ e n = boldH 1 0 Δ (e.unit J) n := by
  rw [boldH_reduced hJ, boldH_reduced one_ne_zero]
  cases e <;> simp [Boundary.unit, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per]

/-- **Conjugation by V = ∏_{2∣j}σ_j^z**, 01_statement.tex, l. 32-35: V𝐇V = -𝐇 with (Δ,g_±,φ) replaced by (-Δ,-g_±,φ+πL). -/
theorem boldH_alt (Δ : ℝ) (d : Boundary) (n : ℕ) : V (n+2) * boldH 1 0 Δ d n * V (n+2) = -boldH 1 0 (-Δ) (d.alt (n+2)) n := by
  rw [← alternating_apply, boldH_reduced one_ne_zero, boldH_reduced one_ne_zero, alternating_reduced]
  cases d with
  | twisted φ => simp [Boundary.alt, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per]
  | fields a b =>
    simp only [Boundary.alt, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per, neg_div]
    rw [Q.Generic.ABA.Limit.Negative.reduced_open _ _ _ _ 0]

/-- **Spin reversal** F, l. 30-32: F𝐇F is 𝐇 with (φ,g_±) replaced by (-φ,-g_±). -/
theorem boldH_rvs (Δ : ℝ) (d : Boundary) (n : ℕ) : F (n+2) * boldH 1 0 Δ d n * F (n+2) = boldH 1 0 Δ d.rvs n := by
  rw [← reversal_apply, boldH_reduced one_ne_zero, boldH_reduced one_ne_zero, reversal_reduced]
  cases d <;> simp [Boundary.rvs, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per]

/-- The transformed vector is an eigenvector of the transformed Hamiltonian, with the eigenvalue -E for neg = true. -/
theorem boldH_turned {J : ℝ} (hJ : J ≠ 0) {h Δ : ℝ} {neg : Bool} {e : Boundary} {M : ℕ → ℕ} {ψ : Spins (n+2) → ℂ} {E : ℝ}
    (h1 : boldH J h (turn neg Δ) e n *ᵥ ψ = (E:ℂ) • ψ) :
    boldH 1 0 Δ ((e.conv J neg M).at (n+2)) n *ᵥ turned neg (decide (n+2 < 2 * M (n+2-2))) ψ =
      ((turn neg E : ℝ) : ℂ) • turned neg (decide (n+2 < 2 * M (n+2-2))) ψ := by
  rw [boldH_unit hJ] at h1
  rw [conv_at, turned_eq]
  have h2 : boldH 1 0 Δ (if neg then (e.unit J).alt (n+2) else e.unit J) n *ᵥ ((if neg then V (n+2) else 1) *ᵥ ψ) =
      ((turn neg E : ℝ) : ℂ) • ((if neg then V (n+2) else 1) *ᵥ ψ) := by
    cases neg
    · simpa [turn] using h1
    · have h3 := rotate_eigen (V_sq (n+2)) h1
      rw [boldH_alt, Matrix.neg_mulVec] at h3
      simp only [turn, ite_true, neg_neg] at h3 ⊢
      rw [Complex.ofReal_neg, neg_smul, ← h3, neg_neg]
  dsimp only
  by_cases hr : n+2 < 2 * M (n+2-2)
  · simp only [hr, decide_true, ite_true]
    have h3 := rotate_eigen (F_sq (n+2)) h2
    rwa [boldH_rvs] at h3
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec]
    exact h2
end Ham

/-! ### The lines and their roots -/

/-- **The roots of a line.**  For the chain of L sites with η = it and the boundary parameters d, v is an eigenvector of all
transfer matrices (eq:tau), and r are the roots of a projective Baxter polynomial Q of degree k that solves (eq:TQ) for the
eigenvalues of v and is real, Q(w̄) = conj Q(w), as in Lemma 2.1; for open chains both lifts are listed. -/
def IsLine (L k : ℕ) (t : ℝ) (d : Boundary) (v : Spins L → ℂ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : Prop :=
  ∃ (f : ℂ → ℂ) (q : Fin (k+1) → ℂ) (C : ℂ), (∀ u, tau L t u d *ᵥ v = f u • v) ∧ (tq L k t f d).RealSolution q ∧ C ≠ 0 ∧
    ∀ x, (tq L k t f d).eval q x = C * (hyperbolic (t/π)).Q r x

/-- **The roots `r i` of the joint eigenvectors ψ_i in the transformed convention**, 01_statement.tex, l. 30-39 and 56-65: with
M = M_i, k = min(M, L-M), the vector `turned` and the boundary parameters `Boundary.conv` of the statement files.  The anisotropy
of the chain is cos πα for neg = false and -cos πα for neg = true. -/
def Roots {J h' α : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool) : Prop :=
  ∀ i, IsLine (n+2) (B.minority i) (π*α) ((e.conv J neg fun _ => B.M i).at (n+2))
    (turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i)) (r i)

section Line
variable {L M k : ℕ} {t : ℝ} {ψ v : Spins L → ℂ} {f : ℂ → ℂ}

/-- The transformed vector has min(M, L-M) down spins. -/
theorem turned_supp (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) (hM : M ≤ L) (neg : Bool) (σ : Spins L)
    (h : turned neg (decide (L < 2*M)) ψ σ ≠ 0) : Bethe.numberDown σ = min M (L-M) := by
  unfold turned at h
  have h1 := hs _ (right_ne_zero_of_mul h)
  by_cases hr : L < 2*M
  · simp only [hr, decide_true, ite_true] at h1
    have h2 := reversed_count σ
    change Bethe.numberDown (fun j => !σ j) + _ = L at h2
    omega
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false] at h1
    omega

theorem turned_ne {neg rev : Bool} (h : ψ ≠ 0) : turned neg rev ψ ≠ 0 := by
  intro h1
  rw [turned_eq] at h1
  have h2 : ∀ w : Spins L → ℂ, (if rev then F L else 1) *ᵥ w = 0 → w = 0 := fun w hw => by
    cases rev
    · simpa using hw
    · have := congrArg (fun x => F L *ᵥ x) hw
      simpa [Matrix.mulVec_mulVec, F_sq] using this
  have h3 := h2 _ h1
  apply h
  cases neg
  · simpa using h3
  · have := congrArg (fun x => V L *ᵥ x) h3
    simpa [Matrix.mulVec_mulVec, V_sq] using this

/-- **The reduction for the transfer matrices**, 01_statement.tex, l. 30-39, and (eq:negtau): if ψ is a joint eigenvector of N and
of the transfer matrices of the chain itself, with η = it for neg = false and η = i(π-t) for neg = true, then the transformed
vector is a joint eigenvector of the transfer matrices with η = it and the parameters `Boundary.conv`. -/
theorem tau_turned (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) (J : ℝ) (neg : Bool) (e : Boundary) {N : ℕ → ℕ}
    (hN : N (L-2) = M) (h : ∀ u, tau L (if neg then π - t else t) u (e.unit J) *ᵥ ψ = f u • ψ) :
    ∃ f' : ℂ → ℂ, ∀ u, tau L t u ((e.conv J neg N).at L) *ᵥ turned neg (decide (L < 2*M)) ψ =
      f' u • turned neg (decide (L < 2*M)) ψ := by
  have h2 : ∃ f1 : ℂ → ℂ, ∀ u, tau L t u (if neg then (e.unit J).alt L else e.unit J) *ᵥ ((if neg then V L else 1) *ᵥ ψ) =
      f1 u • ((if neg then V L else 1) *ᵥ ψ) := by
    cases neg
    · exact ⟨f, fun u => by simpa using h u⟩
    · have h3 : ∀ u, tau L (π-t) u (e.unit J) *ᵥ ψ = f u • ψ := h
      exact ⟨_, tau_alt hs h3⟩
  obtain ⟨f1, h2⟩ := h2
  rw [conv_at, turned_eq, hN]
  dsimp only
  by_cases hr : L < 2*M
  · simp only [hr, decide_true, ite_true]
    exact ⟨_, tau_rvs h2⟩
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec]
    exact ⟨f1, h2⟩

theorem restr_ne (hv : v ≠ 0) (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) : (restr k v).ofLp ≠ 0 := by
  intro h
  apply hv
  funext σ
  by_contra h1
  have h2 := hs σ h1
  obtain ⟨s, rfl⟩ := (Step33.WallCount.bits L).surjective σ
  rw [numberDown_bits] at h2
  exact h1 (congrFun h ⟨s, h2⟩)

/-- **Lemma 2.1** for the transfer matrices (eq:tau): every joint eigenvector with k down spins has roots. -/
theorem line_exists {d : Boundary} (hv : v ≠ 0) (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k)
    (h : ∀ u, tau L t u d *ᵥ v = f u • v) : ∃ r : Fin (d.r * k) → ℂ ⊕ Bool, IsLine L k t d v r := by
  have h1 := sel_of_tau (k := k) h
  have h2 := restr_ne hv hs
  have h3 : ∃ q : Fin (k+1) → ℂ, (tq L k t f d).RealSolution q := by
    cases d with
    | twisted φ => exact Q.Generic.ABA.physical_periodic (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp) t φ h2 h1
    | fields gm gp =>
      obtain ⟨q, hq⟩ := Q.Generic.ABA.Open.physical_open (List.nodup_finRange L) (fun j => List.mem_finRange j) t gm gp h2 h1
      refine ⟨q, ?_⟩
      have h4 := open_flip hq
      have h5 : (fun u => flipU (.fields gm gp) t f (-u - I*t)) = f := by
        funext u
        change f (-(-u - I*t) - I*t) = f u
        congr 1; ring
      rw [h5] at h4
      exact h4
  obtain ⟨q, hq⟩ := h3
  have h4 : Bax.poly Complex.sinh Complex.cosh q (ends d.per d.fst d.snd) ≠ 0 := by
    intro h0
    exact hq.1 (funext fun x => (eval_eq d f q x).trans (congrFun h0 x))
  have h5 := Bax.roots_plane (ends d.per d.fst d.snd) h4
  have h6 : (ends d.per d.fst d.snd).r = d.r := by cases d <;> rfl
  rw [h6] at h5
  obtain ⟨r, C, hC, hr⟩ := h5
  exact ⟨r, f, q, C, h, hq, hC, fun x => by rw [eval_eq, hr, Regime.Qplane_eq (α := t/π)]⟩
end Line

section Basis
variable {J h' α : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

theorem conv_at_r (J : ℝ) (neg : Bool) (M : ℕ → ℕ) (e : Boundary) (L : ℕ) : ((e.conv J neg M).at L).r = e.r := by cases e <;> rfl

/-- The components of ψ_i vanish outside the configurations with M_i down spins. -/
theorem basis_supp {Δ : ℝ} (B : JointBasis J h' Δ e n) (i : Spins (n+2)) (σ : Spins (n+2)) (h : B.ψ i σ ≠ 0) :
    Bethe.numberDown σ = B.M i := Chain.comp_zero B.toLib h

theorem basis_ne {Δ : ℝ} (B : JointBasis J h' Δ e n) (i : Spins (n+2)) : B.ψ i ≠ 0 := by
  intro h
  have h1 := B.orth i i
  rw [h] at h1
  simp at h1

/-- **Lemma 2.1 and the reductions**: if ψ_i are joint eigenvectors of 𝐇, N and the transfer matrices of the chain itself, there
are roots in the sense of `Roots`. -/
theorem roots_exist (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    (h : ∀ i, ∃ f : ℂ → ℂ, ∀ u, tau (n+2) (if neg then π - π*α else π*α) u (e.unit J) *ᵥ B.ψ i = f u • B.ψ i) :
    ∃ r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool, Roots B r := by
  have key : ∀ i, ∃ r : Fin (e.r * B.minority i) → ℂ ⊕ Bool, IsLine (n+2) (B.minority i) (π*α)
      ((e.conv J neg fun _ => B.M i).at (n+2)) (turned neg (decide (n+2 < 2 * B.M i)) (B.ψ i)) r := by
    intro i
    obtain ⟨f, hf⟩ := h i
    obtain ⟨f', hf'⟩ := tau_turned (basis_supp B i) J neg e (N := fun _ => B.M i) rfl hf
    have h1 := line_exists (k := B.minority i) (turned_ne (basis_ne B i)) (turned_supp (basis_supp B i) (B.M_le i) neg) hf'
    rwa [conv_at_r] at h1
  choose r hr using key
  exact ⟨r, hr⟩
end Basis

#print axioms op_cross
#print axioms sel_of_tau
#print axioms sel_of_tq
#print axioms tau_alt
#print axioms tau_rvs
#print axioms boldH_alt
#print axioms boldH_rvs
#print axioms boldH_turned
#print axioms roots_exist
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
end

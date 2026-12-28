import Bridge.PairGrid
import StringsIX.FreeIXResult
import StringsIX.OppAnalytic

/-!
The column with an extra pair of displacement λ read along the chain, at finite length.

The L-th power of the matrix `colM` is closed with `colD`: the matrix e ⊗ ℓ of the scalar line e of the extra pair and its
normalized trace dual ℓ, and the closing matrix of the open chain on every temperature pair.  Read along the chain this trace
is the trace over L sites of the n temperature rows, the weight e^{z(N-L/2)} and the closed row `passM` of the extra pair
(`openedP_eq`).  At λ = 0 the closed row is the identity (`passM_zero`), and its derivative there is the operator `traceD` of
the two opposite passes (`passM_deriv`).  So the derivative of the logarithm, once in λ and once in every β_i, is the n-th
derivative in b of the mean of `traceD` in the state e^{-b𝐇+z(N-L/2)} of the open chain (`answerP_eq`, `answerP_jet`); the
factor is one.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairCol
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix Filter
open scoped Kronecker Topology
open StringsIX StringsIX.QtmClose StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction)
open Step61.Site.Fusion.Spin (scalar)
open Product.ScalarQuotient (Interior)
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge (Spins)
variable {n m R : ℕ} {η v : ℂ}

/-- The matrix e ⊗ ℓ of the scalar line e of the extra pair and its normalized trace dual ℓ. -/
def closing (hp : Interior m η) : Square (Opp.Aux m) ℂ := Matrix.vecMulVec (Opp.unitLine m η) (Opp.trWeight hp)

theorem closing_keeps (hp : Interior m η) : closing hp *ᵥ Opp.unitLine m η = Opp.unitLine m η := by
  rw [closing, Matrix.vecMulVec_mulVec, dotProduct, Opp.trWeight_sum]
  simp

theorem back_chain (H : Bool × Bool → ℂ → Opp.AuxMat m) (x y : Spins R) (s : ℂ) :
    back (fun j => H (x j, y j) s) = Opp.chainK H (Opp.path false x y) s := by
  unfold Opp.chainK Opp.path Opp.line back StringsIX.Returns.product StringsIX.Returns.run
  rw [List.ofFn_eq_map, ← List.map_reverse, List.map_map]
  rfl

/-- The row of the extra pair with displacement s, closed with e ⊗ ℓ, as an operator on R sites of the chain. -/
def passM (hp : Interior m η) (v : ℂ) (R : ℕ) (s : ℂ) : Square (Spins R) ℂ :=
  passE R (fun d a => Opp.localK m η v (scalar m η v) (d, a) s) (closing hp)

theorem passM_eq (hp : Interior m η) (v : ℂ) (R : ℕ) (s : ℂ) :
    passM hp v R s = ∑ i, Opp.trWeight hp i • ∑ j, Opp.unitLine m η j • Opp.P m R η v (scalar m η v) s false i j := by
  ext x y
  rw [passM, passE, Matrix.of_apply, back_chain (fun e => Opp.localK m η v (scalar m η v) e), Matrix.trace]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Opp.P_entry, Matrix.diag_apply, Matrix.mul_apply, closing,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem passM_zero (hp : Interior m η) (hg : scalar m η v ≠ 0) (R : ℕ) : passM hp v R 0 = 1 := by
  rw [passM_eq]
  have h : ∀ i, ∑ j, Opp.unitLine m η j • Opp.P m R η v (scalar m η v) 0 false i j =
      Opp.unitLine m η i • (1 : Product.Physical R) := fun i => by
    rw [← Opp.normal_unit hp hg R i]
    exact sum_congr rfl fun j _ => by rw [Opp.normal_P]
  rw [Finset.sum_congr rfl fun i _ => by rw [h i, smul_smul], ← Finset.sum_smul, Opp.trWeight_sum, one_smul]

/-- The derivative of the closed row in the displacement of the extra pair is the trace part `traceD` of the derivative of the
two opposite passes. -/
theorem passM_deriv (hp : Interior m η) (v : ℂ) (R : ℕ) (x y : Spins R) :
    HasDerivAt (fun s => passM hp v R s x y) (Opp.traceD hp v 0 R x y) 0 := by
  have h : ∀ i j, HasDerivAt (fun s => Opp.P m R η v (scalar m η v) s false i j x y) (Opp.derivPass m η v 0 R i j x y) 0 := by
    intro i j
    have h1 := (Opp.pair_diff m R η v (scalar m η v) (Product.order false R) i j x y).hasDerivAt
    have h2 : Opp.derivPass m η v 0 R i j x y =
        deriv (fun t => Opp.pair m R η v (scalar m η v) t (Product.order false R) i j x y) 0 := by
      rw [Opp.derivPass, Opp.error, mul_zero, zero_smul, sub_zero]
      rfl
    rw [h2]
    exact h1
  simp only [passM_eq, Opp.traceD, Opp.columnD, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ => (h i j).const_mul _).const_mul _

variable (c : Resonance.Model)

/-- The closing matrix of the column: e ⊗ ℓ on the extra pair, `Cut.cap` on each temperature pair. -/
def colD (hp : Interior m (weights c).η) (n : ℕ) : Square (Label m n) ℂ :=
  closing hp ⊗ₖ tensor (fun _ : Fin n => Cut.cap (weights c))

/-- The trace of the L-th power of the column against `colD`. -/
def openedP (z : ℝ) (hp : Interior m (weights c).η) (v : ℂ) (L : ℕ) (p : ℂ × Variables n) : ℂ :=
  Matrix.trace (colM c m z v p ^ L * colD c hp n)

/-- (3.18) read along the chain: n rows of an open chain of L sites and the closed row of the extra pair. -/
theorem openedP_eq (z : ℝ) (hp : Interior m (weights c).η) (v : ℂ) (L : ℕ) (p : ℂ × Variables n) :
    openedP c z hp v L p = recorded (passM hp v L p.1 * Highest.tilt L z) (Cut.row (weights c) L) p.2 := by
  have h := rotatedLast_exchange (Cut.cap (weights c)) L (spinWeight z)
    (fun d a => Opp.localK m (weights c).η v (scalar m (weights c).η v) (d, a) p.1) (spins (weights c) p.2) (closing hp)
  refine h.trans ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rfl

theorem openedP_start (z : ℝ) (hp : Interior m (weights c).η) (hg : scalar m (weights c).η v ≠ 0) (L : ℕ)
    (b : Variables n) : openedP c z hp v L (0, b) = Highest.OpenEnd.record c z L b := by
  rw [openedP_eq, passM_zero hp hg, one_mul]
  rfl

theorem openedP_slope (z : ℝ) (hp : Interior m (weights c).η) (v : ℂ) (L : ℕ) (b : Variables n) :
    HasDerivAt (fun s => openedP c z hp v L (s, b))
      (recorded (Opp.traceD hp v 0 L * Highest.tilt L z) (Cut.row (weights c) L) b) 0 := by
  simp only [openedP_eq, recorded, Matrix.mul_assoc]
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (passM_deriv hp v L x y).mul_const _

theorem openedP_first (z : ℝ) (hp : Interior m (weights c).η) (hg : scalar m (weights c).η v ≠ 0) {L : ℕ} (hL : n < L) :
    Projected.leading (fun p : ℂ × Variables n => Complex.log (openedP c z hp v L p)) =ᶠ[𝓝 0]
      fun b => recorded (Opp.traceD hp v 0 L * Highest.tilt L z) (Cut.row (weights c) L) b /
        Highest.OpenEnd.record c z L b := by
  have h := (Extra.same (Highest.OpenEnd.step c (Nat.lt_of_le_of_lt (Nat.zero_le n) hL)) (Highest.tilt L z) n).left
  filter_upwards [h.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
    (Highest.OpenEnd.in_slit c z hL))] with b hb
  have h' : openedP c z hp v L (0, b) ∈ Complex.slitPlane := by rw [openedP_start c z hp hg]; exact hb
  simpa only [Projected.leading, openedP_start c z hp hg] using ((openedP_slope c z hp v L b).clog h').deriv

/-- The mean of `traceD` in the state exp(b(gen) + z(N - L/2)), as a function of complex b. -/
def answerP (z : ℝ) (hp : Interior m (weights c).η) (v : ℂ) (L : ℕ) (b : ℂ) : ℂ :=
  bulk (Opp.traceD hp v 0 L * Highest.tilt L z) (Cut.gen (Real.cos c.t) L) b /
    bulk (Highest.tilt L z) (Cut.gen (Real.cos c.t) L) b

open scoped Matrix.Norms.L2Operator in
theorem tilt_commute (z Δ : ℝ) (L : ℕ) (b : ℂ) : Commute (evolution (Cut.gen Δ L) b) (Highest.tilt L z) := by
  have hm := XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.commute_free z Δ L
  have hc : Commute (Cut.gen Δ L) (Distinct.ColumnTrace.Charge.Grid.diag (field L z)) :=
    ((Commute.one_left _).smul_left _).add_left hm
  rw [Highest.tilt, basic_weights, ← gibbs_diag]
  exact (hc.smul_left b).exp

open Gibbs in
theorem answerP_eq (z : ℝ) (hp : Interior m (weights c).η) (v : ℂ) (L : ℕ) :
    (fun b : ℝ => answerP c z hp v L b) =
      fun b => Centered.mean (Bond.freeExponent b z (Real.cos c.t) L) (Opp.traceD hp v 0 L) := by
  funext b
  have hk := Bond.free_self b z (Real.cos c.t) L
  unfold answerP bulk
  conv_lhs =>
    lhs
    rw [Matrix.mul_assoc, ← (tilt_commute z (Real.cos c.t) L b).eq, Highest.OpenEnd.tilted, Matrix.trace_mul_comm]
  conv_lhs => rhs; rw [Matrix.trace_mul_comm, Highest.OpenEnd.tilted]
  rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (by exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Cumulant.trace_real hk, div_eq_inv_mul, Centered.mean, state, Gibbs.normalized,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rfl

/-- The derivatives in β_1, …, β_n and once in the displacement of the extra pair, at finite L. -/
theorem answerP_jet (z : ℝ) (hp : Interior m (weights c).η) (hg : scalar m (weights c).η v ≠ 0) {L : ℕ} (hL : n < L)
    (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun b : ℝ => answerP c z hp v L b) 0 =
      Jets.mixed direction S (Projected.leading (fun p => Complex.log (openedP c z hp v L p))) 0 := by
  have h := Highest.OpenEnd.step c (L := L) (by omega)
  have h₁ := Extra.same h (Opp.traceD hp v 0 L * Highest.tilt L z) n
  have h₀ := Extra.same h (Highest.tilt L z) n
  have hn := Complex.slitPlane_ne_zero (Highest.OpenEnd.in_slit c z hL)
  have he := Cumulant.value h₀
  simp only [Pi.zero_apply, sum_const_zero] at he
  have hb : bulk (Highest.tilt L z) (Cut.gen (Real.cos c.t) L) 0 ≠ 0 := by
    rw [← he]; exact hn
  have ha : AnalyticAt ℂ (answerP c z hp v L) 0 := (bulk_regular _ _).div (bulk_regular _ _) hb
  rw [(Distinct.ColumnTrace.Jets.congr direction (openedP_first c z hp hg hL) S).self_of_nhds]
  exact jets_to_real ha (h₁.ratio h₀ hn) S

#print axioms passM_zero
#print axioms passM_deriv
#print axioms openedP_eq
#print axioms answerP_eq
#print axioms answerP_jet
end XXZ.AnnalsGibbs.TBA.Bridge.PairCol
end

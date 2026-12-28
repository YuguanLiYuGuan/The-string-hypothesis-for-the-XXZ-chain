import Bridge.PairLimit
import Bridge.AxisSplitPass

/-!
The leading eigenvalue of a column with n temperature pairs and one extra row H, for every weight of the model.

H(d,a;s) are the local matrices of the extra row with the displacement s, for the auxiliary spins d, a, on a finite space.  The
statements use of H only `AxPass.Laws` (a line e on which the row acts at s = 0 as the identity of the chain, and a dual line f
with ∑ f_i e_i = 1), analyticity in s, and `Decays`: the row of length n at s = 0 without its part on the line e decays
exponentially in n, in the state of the chain at b = 0.  Then

* `gridA_decay`: at zero displacement the powers of the column divided by 2cosh(z/2), without its part on e ⊗ s^{⊗n}, tend to
  zero, so 2cosh(z/2) is a simple eigenvalue (05_column.tex:37-46);
* `grid_limit`: for every analytic eigenvalue Λ of the column with an eigenvector that continues e ⊗ s^{⊗n}, the n-th derivatives
  in b at b = 0 of the means L⁻¹⟨∂_s(row of length L)⟩ in the open chain of L sites tend to ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero
  displacements (05_column.tex:49-87).  No premise on the infinite chain is used.

The two proofs are those of `PairSimple` and `PairLimit`, where H is the double pass with the weight sinh and η = it.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix Filter
open scoped Kronecker Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction Physical Reduction.rest)
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge (Spins sing sectionK)
open PairCol AxPass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n R : ℕ}

/-! ### The row of the chain -/

section pass
variable (H : Model.Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ)

theorem back_pass (x y : Spins R) (s : ℂ) : back (fun j => H (x j, y j) s) = Opp.chainK H (Opp.path false x y) s := by
  unfold Opp.chainK Opp.path Opp.line back StringsIX.Returns.product StringsIX.Returns.run
  rw [List.ofFn_eq_map, ← List.map_reverse, List.map_map]
  rfl

theorem passE_single (R : ℕ) (s : ℂ) (i j : ι) :
    passE R (fun d a => H (d,a) s) (Matrix.single j i 1) = passR H R false s i j := by
  ext x y
  rw [passE, Matrix.of_apply, back_pass, Matrix.trace_mul_single]
  simp [passR]

theorem passE_closed (R : ℕ) (s : ℂ) :
    passE R (fun d a => H (d,a) s) (Matrix.vecMulVec e f) = closedR H e f R s := by
  ext x y
  rw [passE, Matrix.of_apply, back_pass, Matrix.trace]
  simp only [closedR, passR, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {H e f}

/-- The derivative of the closed row in its displacement. -/
theorem closed_deriv (hH : Returns.Smooth H) (e f : ι → ℂ) (R : ℕ) (x y : Spins R) :
    HasDerivAt (fun s => closedR H e f R s x y) (traceR H e f R x y) 0 := by
  have h : ∀ i j, HasDerivAt (fun s => passR H R false s i j x y) (derR H R false i j x y) 0 := fun i j =>
    (Opp.chainK_diff hH (Opp.path false x y) i j).hasDerivAt
  simp only [closedR, traceR, colR, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ => (h i j).const_mul _).const_mul _

end pass

/-! ### The column read along the chain -/

section grid
variable (W : Q.Weights) (z : ℝ) (H : Model.Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ)

/-- The column with n temperature pairs and the extra row H, at the displacement λ of H and the parameters β_i. -/
def gridA (p : ℂ × Variables n) : Square (ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)) ℂ :=
  rotatedLast (spinWeight z) (fun d a => H (d,a) p.1) (spins W p.2)

/-- The closing matrix of the column: e ⊗ f on the extra row, `Cut.cap` on each temperature pair. -/
def capA (n : ℕ) : Square (ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)) ℂ :=
  Matrix.vecMulVec e f ⊗ₖ tensor (fun _ : Fin n => Cut.cap W)

/-- The trace of the L-th power of the column against `capA`. -/
def openA (L : ℕ) (p : ℂ × Variables n) : ℂ := Matrix.trace (gridA W z H p ^ L * capA W e f n)

/-- The n rows of the open chain of L sites with the weight e^{z(N-L/2)}. -/
def recordA (L : ℕ) (b : Variables n) : ℂ := recorded (Highest.tilt L z) (Cut.row W L) b

/-- The trace over the column is a trace over the open chain of L sites. -/
theorem openA_eq (L : ℕ) (p : ℂ × Variables n) :
    openA W z H e f L p = recorded (closedR H e f L p.1 * Highest.tilt L z) (Cut.row W L) p.2 := by
  have h := rotatedLast_exchange (Cut.cap W) L (spinWeight z) (fun d a => H (d,a) p.1) (spins W p.2) (Matrix.vecMulVec e f)
  refine h.trans ?_
  rw [passE_closed, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rfl

variable {W z H e f}

theorem openA_start (hl : Laws H e f) (L : ℕ) (b : Variables n) :
    openA W z H e f L (0, b) = recordA W z L b := by
  rw [openA_eq, closedR_zero hl, one_mul]
  rfl

theorem openA_slope (hH : Returns.Smooth H) (L : ℕ) (b : Variables n) :
    HasDerivAt (fun s => openA W z H e f L (s, b))
      (recorded (traceR H e f L * Highest.tilt L z) (Cut.row W L) b) 0 := by
  simp only [openA_eq, recorded, Matrix.mul_assoc]
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (closed_deriv hH e f L x y).mul_const _

variable (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ)

include hW hw hΔ in
theorem recordA_slit {L : ℕ} (hL : n < L) : recordA W z L (0 : Variables n) ∈ Complex.slitPlane := by
  have h0 : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le n) hL
  have he : recordA W z L (0 : Variables n) = basicPartition L W z (0 : Variables n) := by
    simp only [recordA, recorded, basicPartition, rows, weighted, Pi.zero_apply, (Cut.first hW hw hΔ h0).zero,
      (ordinary_first hW hw h0).zero]
    rfl
  have hh := Cumulant.value (Cumulant.spin_same hW hw z hL)
  rw [Cumulant.leading_zero, ← Complex.ofReal_pow] at hh
  rw [he, hh]
  exact Cumulant.positive_slit (pow_pos (Cumulant.spinSum_pos z) _)

include hW hw hΔ in
theorem openA_first (hl : Laws H e f) {L : ℕ} (hL : n < L) :
    Projected.leading (fun p : ℂ × Variables n => Complex.log (openA W z H e f L p)) =ᶠ[𝓝 0]
      fun b => recorded (traceR H e f L * Highest.tilt L z) (Cut.row W L) b / recordA W z L b := by
  have h := (Extra.same (Cut.first hW hw hΔ (Nat.lt_of_le_of_lt (Nat.zero_le n) hL)) (Highest.tilt L z) n).left
  filter_upwards [h.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
    (recordA_slit (z := z) hW hw hΔ hL))] with b hb
  have h' : openA W z H e f L (0, b) ∈ Complex.slitPlane := by rw [openA_start hl]; exact hb
  simpa only [Projected.leading, openA_start hl] using ((openA_slope hl.smooth L b).clog h').deriv

/-- The mean of an operator X of L sites in the state exp(b(gen) + z(N - L/2)), as a function of complex b. -/
def answerA (Δ z : ℝ) {L : ℕ} (X : Product.Physical L) (b : ℂ) : ℂ :=
  bulk (X * Highest.tilt L z) (Cut.gen Δ L) b / bulk (Highest.tilt L z) (Cut.gen Δ L) b

open Gibbs in
theorem answerA_eq (Δ z : ℝ) {L : ℕ} (X : Product.Physical L) :
    (fun b : ℝ => answerA Δ z X b) = fun b => Centered.mean (Bond.freeExponent b z Δ L) X := by
  funext b
  have hk := Bond.free_self b z Δ L
  unfold answerA bulk
  conv_lhs =>
    lhs
    rw [Matrix.mul_assoc, ← (tilt_commute z Δ L b).eq, Highest.OpenEnd.tilted, Matrix.trace_mul_comm]
  conv_lhs => rhs; rw [Matrix.trace_mul_comm, Highest.OpenEnd.tilted]
  rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (by exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Cumulant.trace_real hk, div_eq_inv_mul, Centered.mean, state, Gibbs.normalized,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rfl

include hW hw hΔ in
/-- The derivatives in β_1, …, β_n and once in the displacement of the extra row, at finite L. -/
theorem answerA_jet (hl : Laws H e f) {L : ℕ} (hL : n < L) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun b : ℝ => answerA Δ z (traceR H e f L) b) 0 =
      Jets.mixed direction S (Projected.leading (fun p => Complex.log (openA W z H e f L p))) 0 := by
  have h := Cut.first hW hw hΔ (R := L) (by omega)
  have h₁ := Extra.same h (traceR H e f L * Highest.tilt L z) n
  have h₀ := Extra.same h (Highest.tilt L z) n
  have hn := Complex.slitPlane_ne_zero (recordA_slit (z := z) hW hw hΔ hL)
  have he := Cumulant.value h₀
  simp only [Pi.zero_apply, sum_const_zero] at he
  have hb : bulk (Highest.tilt L z) (Cut.gen Δ L) 0 ≠ 0 := by
    rw [← he]; exact hn
  have ha : AnalyticAt ℂ (answerA Δ z (traceR H e f L)) 0 := (bulk_regular _ _).div (bulk_regular _ _) hb
  rw [(Distinct.ColumnTrace.Jets.congr direction (openA_first hW hw hΔ hl hL) S).self_of_nhds]
  exact jets_to_real ha (h₁.ratio h₀ hn) S

end grid

/-! ### Zero displacement -/

section zero
variable (z : ℝ) (H : Model.Letter → ℂ → Matrix ι ι ℂ)

/-- The column of the extra row alone at zero displacement, tr_{C²}(Z_z H(0)), divided by 2cosh(z/2). -/
def oneA : Square ι ℂ := (character z)⁻¹ • closeLast (spinWeight z) (fun d a => H (d,a) 0) 1

/-- The entries of its R-th power are the means of the row of length R in the state at b = 0. -/
theorem oneA_pow (Δ : ℝ) (R : ℕ) (i j : ι) :
    (oneA z H ^ R) i j = Gibbs.Centered.mean (Gibbs.Bond.freeExponent 0 z Δ R) (passR H R false 0 i j) := by
  have hE : ∀ A : Square ι ℂ, Matrix.trace (A * Matrix.single j i 1) = A i j := fun A => by
    rw [Matrix.trace_mul_single]; simp
  have h := closeLast_back (spinWeight z) (fun d a => H (d,a) 0) (fun _ : Fin R => (1 : Square Bool ℂ)) (Matrix.single j i 1)
  rw [back_const, hE, Distinct.ColumnTrace.Charge.Grid.tensor_one, Matrix.mul_one, passE_single] at h
  rw [oneA, smul_pow, Matrix.smul_apply, smul_eq_mul, h, inv_pow]
  exact trace_mean z Δ R _

variable {z H} {e f : ι → ℂ}

theorem oneA_fix (hl : Laws H e f) : oneA z H *ᵥ e = e := by
  funext i
  have h : ∀ j, oneA z H i j = Gibbs.Centered.mean (Gibbs.Bond.freeExponent 0 z 0 1) (passR H 1 false 0 i j) :=
    fun j => by rw [← oneA_pow z H 0 1 i j, pow_one]
  have hk := Gibbs.Bond.free_self 0 z 0 1
  rw [Matrix.mulVec, dotProduct]
  simp only [h]
  have h2 : Gibbs.Centered.mean (Gibbs.Bond.freeExponent 0 z 0 1) (∑ j, e j • passR H 1 false 0 i j) = e i := by
    rw [pass_unit hl 1 false i, Gibbs.Centered.mean, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      Gibbs.Centered.mean_one hk, smul_eq_mul, mul_one]
  refine Eq.trans ?_ h2
  simp only [Gibbs.Centered.mean, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- The row of length n at zero displacement without its part on the line e decays exponentially in n, in the state of the
chain at b = 0. -/
def Decays (H : Model.Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (z Δ : ℝ) : Prop := ∃ B δ : ℝ, 0 < δ ∧
  ∀ n i j, Product.freeNorm (Model.rootAt 0 z Δ) (resR H e f n i j) ≤ B * Real.exp (-δ*n)

open Gibbs Gibbs.Bond in
/-- The powers of the reduced one-site matrix tend to zero. -/
theorem oneA_decay {Δ : ℝ} (hl : Laws H e f) {o : ι} (ho : e o = 1) (hD : Decays H e f z Δ) :
    Tendsto (fun k : ℕ => Reduction.rest o e (oneA z H) ^ k) atTop (𝓝 0) := by
  obtain ⟨B, δ, hδ, h⟩ := hD
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hf : oneA z H *ᵥ e = (1:ℂ) • e := by rw [one_smul]; exact oneA_fix hl
  let N (k : ℕ) (i : ι) := resR H e f (k+1) i j
  have h1 : ∀ k : ℕ, (Reduction.rest o e (oneA z H) ^ (k+1)) i j =
      Centered.mean (freeExponent 0 z Δ (k+1)) (N k i) - e i * Centered.mean (freeExponent 0 z Δ (k+1)) (N k o) := by
    intro k
    have h2 := congrFun (congrFun (Distinct.ColumnTrace.Reduction.powers (x := o) ho hf k) i) j
    rw [Matrix.sub_apply, Matrix.vecMulVec_apply, oneA_pow z H Δ, oneA_pow z H Δ] at h2
    have h3 : ∀ i, passR H (k+1) false 0 i j = N k i + e i • rowR H f (k+1) j := fun i => (sub_add_cancel _ _).symm
    rw [h3 i, h3 o, mean_add_smul, mean_add_smul, ho] at h2
    linear_combination -h2
  have hb : Tendsto (fun k : ℕ => (1 + ‖e i‖) * (B * Real.exp (-δ*((k+1:ℕ):ℝ)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => Real.exp (-δ) ^ (k+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)).comp
        (tendsto_add_atTop_nat 1)
    have h3 := (h2.const_mul B).const_mul (1 + ‖e i‖)
    rw [mul_zero, mul_zero] at h3
    refine h3.congr fun k => ?_
    rw [← Real.exp_nat_mul, mul_comm ((k+1:ℕ):ℝ)]
  refine squeeze_zero_norm (fun k => ?_) hb
  rw [h1]
  have hm : ∀ i, ‖Centered.mean (freeExponent 0 z Δ (k+1)) (N k i)‖ ≤ B * Real.exp (-δ*((k+1:ℕ):ℝ)) :=
    fun i => (Centered.mean_le_freeNorm (H := freeExponent 0 z Δ) (free_self 0 z Δ (k+1)) _).trans (h (k+1) i j)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left (hm o) (norm_nonneg (e i))
  linarith [hm i]

end zero

/-! ### The column at zero displacement -/

section full
variable (W : Q.Weights) (z : ℝ) (H : Model.Letter → ℂ → Matrix ι ι ℂ)

theorem spinsW_zero (x y : Fin n → Distinct.ColumnTrace.Charge.Pair) (k : Fin n) :
    entries (spins W (0 : Variables n)) x y k = Matrix.of fun a d => sectionK W 0 a d (x k) (y k) := by
  ext a d
  simp only [entries, spins, Matrix.of_apply, Pi.zero_apply, shift_zero]

theorem spinsW_range (x y : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    direct (entries (spins W (0 : Variables n)) x y) =
      sings x • direct (fun k => Matrix.of fun a d : Bool => sectionK W 0 a d id (y k)) := by
  have h : ∀ k, entries (spins W (0 : Variables n)) x y k =
      sing (x k) • Matrix.of fun a d : Bool => sectionK W 0 a d id (y k) := by
    intro k
    rw [spinsW_zero]
    ext a d
    rw [Matrix.of_apply, Distinct.ColumnTrace.Charge.ordinary_rank, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
  rw [funext h, direct_smul]
  rfl

theorem spinsW_sum (hW : Physical W) (hw : W.s W.η ≠ 0) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    ∑ y, sings y • direct (entries (spins W (0 : Variables n)) x y) = sings x • (1 : Square Bool ℂ) := by
  have h : ∀ k, (∑ u : Distinct.ColumnTrace.Charge.Pair, sing u •
      Matrix.of fun a d : Bool => sectionK W 0 a d (x k) u) = sing (x k) • (1 : Square Bool ℂ) := by
    intro k
    ext a d
    have h1 := congrFun (Distinct.ColumnTrace.Charge.ordinary_sing hW hw a d) (x k)
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
    rw [mul_comm (sing (x k)), ← h1]
    exact sum_congr rfl fun u _ => mul_comm _ _
  have h2 := direct_sum (fun (k : Fin n) (u : Distinct.ColumnTrace.Charge.Pair) =>
    sing u • Matrix.of fun a d : Bool => sectionK W 0 a d (x k) u)
  rw [funext h, direct_smul, direct_one] at h2
  rw [show sings x = ∏ k, sing (x k) from rfl, h2]
  refine sum_congr rfl fun y _ => ?_
  rw [direct_smul, funext (spinsW_zero W x y)]
  rfl

/-- At zero displacement the values of the matrix lie in H ⊗ s^{⊗n}. -/
theorem gridA_range (w : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair) → ℂ) (i : ι)
    (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (gridA W z H 0 *ᵥ w) (i, x) = sings x * (gridA W z H 0 *ᵥ w) (i, fun _ b => b) := by
  have h : ∀ x (r : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)), gridA W z H 0 (i, x) r = sings x *
      closeLast (spinWeight z) (fun d a => H (d, a) 0)
        (direct (fun k => Matrix.of fun a d : Bool => sectionK W 0 a d id (r.2 k))) i r.1 := by
    rintro x ⟨j, y⟩
    rw [gridA, rotatedLast_apply]
    have h1 := spinsW_range W x y
    rw [show (0 : ℂ × Variables n).2 = 0 from rfl, show (0 : ℂ × Variables n).1 = 0 from rfl]
    change closeLast _ _ (direct (entries (spins W (0 : Variables n)) x y)) i j = _
    rw [h1, closeLast_smul, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [h x r, h _ r, sings_base, one_mul, mul_assoc]

/-- On H ⊗ s^{⊗n} the matrix at zero displacement acts as the one-site matrix on H. -/
theorem gridA_sings (hW : Physical W) (hw : W.s W.η ≠ 0) (h : ι → ℂ) (i : ι) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (gridA W z H 0 *ᵥ fun r => h r.1 * sings r.2) (i, x) =
      (closeLast (spinWeight z) (fun d a => H (d, a) 0) 1 *ᵥ h) i * sings x := by
  let F (d a : Bool) := H (d, a) 0
  have h1 : ∀ j y, gridA W z H 0 (i, x) (j, y) =
      closeLast (spinWeight z) F (direct (entries (spins W (0 : Variables n)) x y)) i j := by
    intro j y
    rw [gridA, rotatedLast_apply]
    rfl
  have h2 : ∀ j, ∑ y, gridA W z H 0 (i, x) (j, y) * (h j * sings y) =
      closeLast (spinWeight z) F 1 i j * h j * sings x := by
    intro j
    have h3 := congrArg (fun U => closeLast (spinWeight z) F U i j) (spinsW_sum W hW hw x)
    simp only [closeLast_sum, closeLast_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h3
    simp only [h1]
    calc ∑ y, closeLast (spinWeight z) F (direct (entries (spins W (0 : Variables n)) x y)) i j * (h j * sings y)
        = h j * ∑ y, sings y * closeLast (spinWeight z) F (direct (entries (spins W (0 : Variables n)) x y)) i j := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [h3]; ring
  have h5 : (gridA W z H 0 *ᵥ fun r => h r.1 * sings r.2) (i, x) =
      ∑ j, ∑ y, gridA W z H 0 (i, x) (j, y) * (h j * sings y) := by
    rw [Matrix.mulVec, dotProduct]
    exact Fintype.sum_prod_type _
  rw [h5]
  simp only [h2]
  rw [← Finset.sum_mul]
  rfl

/-- The column at zero displacement divided by its eigenvalue 2cosh(z/2). -/
def normA (n : ℕ) : Square (ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)) ℂ := (character z)⁻¹ • gridA W z H 0

/-- The scalar vector e ⊗ s^{⊗n}. -/
def refA (e : ι → ℂ) (n : ℕ) (q : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)) : ℂ := e q.1 * sings q.2

/-- The label at which `refA` is one, if e is one at o. -/
def topA (o : ι) (n : ℕ) : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair) := (o, fun _ b => b)

variable {W z H}

theorem refA_top {e : ι → ℂ} {o : ι} (ho : e o = 1) (n : ℕ) : refA e n (topA o n) = 1 := by
  rw [refA, topA, ho, sings_base, one_mul]

/-- The powers of the reduced column at zero displacement tend to zero, for every number n of temperature pairs. -/
theorem gridA_decay (hW : Physical W) (hw : W.s W.η ≠ 0) {e f : ι → ℂ} {Δ : ℝ} (hl : Laws H e f) {o : ι} (ho : e o = 1)
    (hD : Decays H e f z Δ) (n : ℕ) :
    Tendsto (fun k : ℕ => Reduction.rest (topA o n) (refA e n) (normA W z H n) ^ k) atTop (𝓝 0) := by
  have hT := oneA_decay hl ho hD
  set N := Reduction.rest (topA o n) (refA e n) (normA W z H n)
  set T := Reduction.rest o e (oneA z H)
  have hr : ∀ (w : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair) → ℂ) i x,
      (normA W z H n *ᵥ w) (i, x) = sings x * (normA W z H n *ᵥ w) (i, fun _ b => b) := by
    intro w i x
    simp only [normA, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [gridA_range]
    ring
  have hs : ∀ (g : ι → ℂ) i (x : Fin n → Distinct.ColumnTrace.Charge.Pair),
      (normA W z H n *ᵥ fun r => g r.1 * sings r.2) (i, x) = (oneA z H *ᵥ g) i * sings x := by
    intro g i x
    simp only [normA, oneA, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [gridA_sings W z H hW hw]
    ring
  let g (w : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair) → ℂ) (i : ι) : ℂ :=
    (normA W z H n *ᵥ w) (i, fun _ b => b) - e i * (normA W z H n *ᵥ w) (topA o n)
  have h1 : ∀ w, N *ᵥ w = fun r => g w r.1 * sings r.2 := by
    intro w
    funext r
    obtain ⟨i, x⟩ := r
    rw [rest_apply, hr, refA]
    ring
  have h2 : ∀ f : ι → ℂ, (N *ᵥ fun r => f r.1 * sings r.2) = fun r => (T *ᵥ f) r.1 * sings r.2 := by
    intro f
    funext r
    obtain ⟨i, x⟩ := r
    rw [rest_apply, hs, topA, hs, rest_apply, refA, sings_base]
    ring
  have h3 : ∀ (k : ℕ) w, N^(k+1) *ᵥ w = fun r => (T^k *ᵥ g w) r.1 * sings r.2 := by
    intro k w
    induction k with
    | zero => rw [zero_add, pow_one, h1, pow_zero, Matrix.one_mulVec]
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h2, Matrix.mulVec_mulVec, ← pow_succ']
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun s => ?_
  have h4 : ∀ k : ℕ, (N^(k+1)) r s = (∑ j, (T^k) r.1 j * g (Pi.single s 1) j) * sings r.2 := by
    intro k
    have h5 := congrFun (h3 k (Pi.single s 1)) r
    rw [Matrix.mulVec_single_one] at h5
    exact h5
  have h6 : Tendsto (fun k : ℕ => (∑ j, (T^k) r.1 j * g (Pi.single s 1) j) * sings r.2) atTop
      (𝓝 ((∑ _j : ι, 0) * sings r.2)) := by
    refine (tendsto_finsetSum _ fun j _ => ?_).mul_const _
    have h7 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT r.1) j).mul_const (g (Pi.single s 1) j)
    rw [Matrix.zero_apply, zero_mul] at h7
    exact h7
  rw [Finset.sum_const_zero, zero_mul] at h6
  exact h6.congr fun k => (h4 k).symm

/-- The closing matrix of the column fixes the scalar vector. -/
theorem capA_keeps (hW : Physical W) (hw : W.s W.η ≠ 0) {e f : ι → ℂ} (hd : ∑ i, f i * e i = 1) (n : ℕ) :
    capA W e f n *ᵥ refA e n = refA e n := by
  funext q
  obtain ⟨i, x⟩ := q
  have h2 : ∑ y : Fin n → Distinct.ColumnTrace.Charge.Pair, Distinct.ColumnTrace.Charge.Grid.tensor
      (fun _ => Cut.cap W) x y * sings y = sings x := by
    change ∑ y : Fin n → Distinct.ColumnTrace.Charge.Pair, (∏ i, Cut.cap W (x i) (y i)) * (∏ i, sing (y i)) = ∏ i, sing (x i)
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (u : Distinct.ColumnTrace.Charge.Pair) => Cut.cap W (x i) u * sing u)]
    exact prod_congr rfl fun i _ => congrFun (Cut.cap_fixes hW hw) (x i)
  have h1 : ∑ j, Matrix.vecMulVec e f i j * e j = e i := by
    simp only [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hd, mul_one]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [capA, kronecker_apply, refA]
  rw [← h1, ← h2, Finset.sum_mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring

end full

/-! ### The limit of the traces -/

section limit

theorem list_analytic {E κ I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [DecidableEq I]
    {A : κ → E → Square I ℂ} {x : E} (h : ∀ k i j, AnalyticAt ℂ (fun p => A k p i j) x) (l : List κ) (i j : I) :
    AnalyticAt ℂ (fun p => (l.map fun k => A k p).prod i j) x := by
  induction l generalizing i j with
  | nil => simp only [List.map_nil, List.prod_nil]; exact analyticAt_const
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun r _ => (h k i r).mul (ih r j)

theorem trace_analytic {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J] [DecidableEq J]
    {A : E → Matrix J J ℂ} {p : E} (h : ∀ q r, AnalyticAt ℂ (fun y => A y q r) p) (D : Matrix J J ℂ) (L : ℕ) :
    AnalyticAt ℂ (fun y => Matrix.trace (A y ^ L * D)) p := by
  have ha : ∀ q r, AnalyticAt ℂ (fun y => (A y ^ L) q r) p := by
    induction L with
    | zero => intro q r; simp only [pow_zero]; exact analyticAt_const
    | succ L ih =>
      intro q r
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => (ih q k).mul (h k r)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun q _ => Finset.analyticAt_fun_sum _ fun k _ => (ha q k).mul analyticAt_const

variable {W : Q.Weights} {z : ℝ} {H : Model.Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

theorem gridA_analytic (W : Q.Weights) (z : ℝ) (hH : ∀ a i j, AnalyticAt ℂ (fun s => H a s i j) 0)
    (q r : ι × (Fin n → Distinct.ColumnTrace.Charge.Pair)) :
    AnalyticAt ℂ (fun p : ℂ × Variables n => gridA W z H p q r) 0 := by
  obtain ⟨i, x⟩ := q
  obtain ⟨j, y⟩ := r
  simp only [gridA, rotatedLast_apply, closeLast, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.analyticAt_fun_sum _ fun s _ => ?_
  have h1 : AnalyticAt ℂ (fun p : ℂ × Variables n =>
      direct (fun k => Matrix.of fun a d => spins W p.2 k a d (x k) (y k)) s.1 s.2) 0 := by
    refine list_analytic (A := fun k (p : ℂ × Variables n) => Matrix.of fun a d => spins W p.2 k a d (x k) (y k))
      (fun k a d => ?_) (List.finRange n) s.1 s.2
    have h2 : AnalyticAt ℂ (fun s => sectionK W s a d (x k) (y k)) 0 :=
      Differentiable.analyticAt (Distinct.ColumnTrace.Charge.B_diff W 1 0 a.toNat d.toNat (x k) (y k)) 0
    have h4 : AnalyticAt ℂ (fun p : ℂ × Variables n => p.2 k) 0 :=
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ ℂ (Variables n))).analyticAt 0
    exact AnalyticAt.comp_of_eq (f := fun p : ℂ × Variables n => p.2 k) (entire_shift W h2) h4 rfl
  have h5 : AnalyticAt ℂ (fun p : ℂ × Variables n => H (s.2, s.1) p.1 i j) 0 :=
    AnalyticAt.comp_of_eq (f := fun p : ℂ × Variables n => p.1) (hH _ i j) analyticAt_fst rfl
  exact (analyticAt_const.mul h1).mul h5

theorem openA_analytic (W : Q.Weights) (z : ℝ) (hH : ∀ a i j, AnalyticAt ℂ (fun s => H a s i j) 0) (L : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × Variables n => openA W z H e f L p) 0 :=
  trace_analytic (gridA_analytic W z hH) _ L

variable {Λ : ℂ × Variables n → ℂ} {w : ℂ × Variables n → ι × (Fin n → Distinct.ColumnTrace.Charge.Pair) → ℂ}

open scoped Matrix.Norms.Operator in
open Gibbs.Bond in
/-- **The limit of the traces**: for an analytic eigenvalue Λ of the column with an eigenvector that continues e ⊗ s^{⊗n}, the
n-th derivatives in b at b = 0 of the means L⁻¹⟨∂_s(row of length L)⟩ in the open chain of L sites tend to
∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements. -/
theorem grid_limit (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ)
    (hH : ∀ a i j, AnalyticAt ℂ (fun s => H a s i j) 0) (hl : Laws H e f) {o : ι} (ho : e o = 1)
    (hD : Decays H e f z Δ) (ha : AnalyticAt ℂ Λ 0) (h0 : Λ 0 = character z) (hc : ContinuousAt w 0) (hi : w 0 = refA e n)
    (he : ∀ᶠ p in 𝓝 0, gridA W z H p *ᵥ w p = Λ p • w p) :
    Tendsto (fun L : ℕ => iteratedDeriv n (fun b : ℝ => finiteR H e f b z Δ L) 0) atTop
      (𝓝 (Jets.mixed (Projected.dirs direction) Finset.univ (fun p => Complex.log (Λ p)) 0)) := by
  have hx : Λ 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
    rw [h0, character]
    push_cast
    rfl
  have hn : Λ 0 ≠ 0 := by rw [h0]; exact character_ne z
  have hne := ha.continuousAt.eventually_ne hn
  let A (p : ℂ × Variables n) := (Λ p)⁻¹ • gridA W z H p
  let F (L : ℕ) (p : ℂ × Variables n) : ℂ := Matrix.trace (A p ^ L * capA W e f n)
  have h1 : ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), ∀ q r, AnalyticAt ℂ (fun p => A p q r) p :=
    eventually_all.mpr fun q => eventually_all.mpr fun r => ((ha.inv hn).mul (gridA_analytic W z hH q r)).eventually_analyticAt
  have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), ∀ L, AnalyticAt ℂ (F L) p :=
    h1.mono fun p h L => trace_analytic h _ L
  have h3 : Tendsto (fun p : ℕ × (ℂ × Variables n) => F p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
    refine Projected.projected_trace (A := A) (v := w) (x := topA o n) (D := capA W e f n) ?_ hc ?_ ?_ ?_ ?_
    · exact tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun r => (h1.self_of_nhds q r).continuousAt
    · filter_upwards [he, hne] with p hp hq
      rw [Matrix.smul_mulVec, hp, smul_smul, inv_mul_cancel₀ hq, one_smul]
    · rw [hi]; exact refA_top ho n
    · rw [hi]; exact capA_keeps hW hw hl.dual n
    · rw [hi, show A 0 = normA W z H n by simp only [A, normA, h0]]
      exact gridA_decay hW hw hl ho hD n
  have h4 := Projected.mixed_limit ha (by positivity : 0 < 2 * Real.cosh (z/2)) hx h2 h3 (Projected.dirs direction)
    (Projected.indices Finset.univ)
  rw [indices_univ] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop n] with L hL
  have h5 : (fun p => Complex.log (openA W z H e f L p)) =ᶠ[𝓝 0] fun p => Complex.log (Λ p ^ L * F L p) := by
    filter_upwards [hne] with p hq
    congr 1
    simp only [F, A, openA]
    rw [smul_pow, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero L hq),
      one_mul]
  have hs : openA W z H e f L (0 : ℂ × Variables n) ∈ Complex.slitPlane := by
    change openA W z H e f L (0, (0 : Variables n)) ∈ Complex.slitPlane
    rw [openA_start hl]
    exact recordA_slit hW hw hΔ hL
  have h6 := Projected.coeff direction _ (x := (0 : Variables n)) ((openA_analytic W z hH L).clog hs) Finset.univ
  have h7 := answerA_jet (z := z) hW hw hΔ hl hL Finset.univ
  rw [answerA_eq, Finset.card_univ, Fintype.card_fin, h6, indices_univ] at h7
  rw [← (Distinct.ColumnTrace.Jets.congr (Projected.dirs direction) h5 Finset.univ).self_of_nhds]
  simp only [finiteR]
  rw [iteratedDeriv_div_const]
  exact congrArg (fun w : ℂ => w / (L:ℂ)) h7.symm

end limit

#print axioms answerA_jet
#print axioms gridA_decay
#print axioms grid_limit
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end

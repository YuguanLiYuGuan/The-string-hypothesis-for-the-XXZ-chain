import Bridge.Analytic
import Bridge.ExtraDefs
import StringsIX.AcrossIXResponse
import StringsIX.OppFiniteLimit
import StringsIX.ZeroIXMoment
import StringsIX.ZeroIXSwap
import StringsIX.CompactIXPrefix

/-!
Derivatives in b of the finite-volume mean of the differentiated pass (05_column.tex:71-91, (3.12), (3.19)).

`finiteMean hi b z Δ L u` is the mean of L⁻¹ ∂_λ of the trace of the pass of L sites in the free chain, and `dLimit M hi b z v` is
the thermal mean d_D(v; b, z) for D = M + 2.  The trace of the differentiated pass is a sum of translates of the local
increments A_{k+1} - A_k of (3.12), whose bulk mean square norms decay exponentially in k.  If local means depend on a distant end
of the chain by an exponentially small amount, with common constants for the temperatures near b, then the derivatives of every
order in b of the finite means converge to those of d_D (`strip_derivative`).  For every real b this follows from exponential
clustering (`response_derivative`), at b = 0 it holds without a premise (`response_derivative_zero`).

At b = 0 this is the last step in the proof of the second line of (3.19): `extraResponse_zero` and `extraResponse_of_trace` reduce
`ExtraResponse` to the finite chain, that is to the convergence of the derivatives of the finite means to the mixed derivatives
of log Λ.

The namespace `Hot` contains the estimate near b = 0.  Every bond of the chain has its own coupling x_i.  The trace of e^H X is an
entire function of the couplings.  Changing real couplings in [-1,1] by complex numbers y_i, one obtains at most the partition
function before the change times exp(c Σ|y_i|) ‖X‖, with c independent of the length (`trace_chain`).  If a coupling between the
sites of X and a bond w vanishes, the traces factorize there and the mean of X does not depend on x_w (`split_chain`).  Hence the
effect of w on the mean of X vanishes as soon as one of the q couplings in between is zero, and it is O(e^{-q}) for |b| below a
constant that depends on z and Δ only (`mean_gap`, `deletion_hot`).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Hot
open StringsIX
open Product Gibbs Gibbs.Bond Gibbs.Centered
open NormedSpace (exp)
open scoped Matrix Matrix.Norms.L2Operator
variable {z Δ : ℝ} {N : ℕ}

/-- The bond term of the sites i, i+1 in a chain of N sites, zero for i+1 ≥ N. -/
def link (Δ : ℝ) (N i : ℕ) : Physical N := if i+1 < N then pair 1 Δ 0 N i (i+1) else 0

/-- The exponent of a free chain with the field z and the coupling x i at the bond i. -/
def chainExp (z Δ : ℝ) (N : ℕ) (x : ℕ → ℂ) : Physical N := ∑ i ∈ Finset.range N, (field z N i + x i • link Δ N i)

theorem link_norm (i : ℕ) : ‖link Δ N i‖ ≤ pairBound 1 Δ := by
  unfold link
  split
  · exact pair_norm _ _ _ _ _ _
  · rw [norm_zero]; exact pairBound_nonneg 1 Δ

theorem link_away {i k : ℕ} (h : i ≠ k) (h' : i+1 ≠ k) : Away (link Δ N i) k := by
  intro a e
  unfold link
  split
  · exact pair_away h h' 1 Δ 0 a e
  · exact Commute.zero_left _

theorem link_comm {A : Physical N} {i : ℕ} (hi : Away A i) (hj : Away A (i+1)) : Commute A (link Δ N i) := by
  unfold link
  split
  · exact hi.pair_comm hj 1 Δ 0
  · exact Commute.zero_right _

theorem link_star (i : ℕ) : star (link Δ N i) = link Δ N i := by
  unfold link
  split
  · exact pair_star _ _ _ (by omega)
  · exact star_zero _

theorem chainExp_add (x y : ℕ → ℂ) :
    chainExp z Δ N (fun i => x i + y i) = chainExp z Δ N x + ∑ i ∈ Finset.range N, y i • link Δ N i := by
  unfold chainExp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_smul, add_assoc]

theorem chainExp_star (x : ℕ → ℂ) : star (chainExp z Δ N x) = chainExp z Δ N (fun i => star (x i)) := by
  unfold chainExp
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_add, field_star, star_smul, link_star]

theorem chainExp_self (x : ℕ → ℝ) : IsSelfAdjoint (chainExp z Δ N (fun i => (x i : ℂ))) := by
  rw [IsSelfAdjoint, chainExp_star]
  simp

/-- The local perturbation by one bond of a chain with couplings in [-1,1]. -/
theorem chain_local {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (i : ℕ) :
    LocalCut (chainExp z Δ N (fun j => (x j : ℂ))) (chainExp z Δ N (fun j => (x j : ℂ)) + link Δ N i) (16 * size 1 z Δ) := by
  have hs := size_nonneg 1 z Δ
  have hp : pairBound 1 Δ ≤ size 1 z Δ := le_add_of_nonneg_left (abs_nonneg _)
  have hA : ∀ {j k : ℕ}, j ≠ k → j+1 ≠ k → Away (field z N j + (x j : ℂ) • link Δ N j) k := fun h h' a e =>
    (field_away h z a e).add_left ((link_away h h' a e).smul_left _)
  have hC : ∀ {A : Physical N} {j : ℕ}, Away A j → Away A (j+1) → Commute A (field z N j + (x j : ℂ) • link Δ N j) :=
    fun h h' => (h.field_comm z).add_right ((link_comm h h').smul_right _)
  refine ⟨?_, indices N, near i (i+1), fun j => field z N j.toNat + (x j.toNat : ℂ) • link Δ N j.toNat, size 1 z Δ, hs, ?_, ?_,
    fun j _ => ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (link_norm i).trans (by linarith)
  · have hm : ((near i (i+1)).card : ℝ) ≤ 4 := by exact_mod_cast near_card i (i+1)
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  · have he : Function.Injective (fun i : ℕ => (i : ℤ)) := fun i j h => by simpa using h
    unfold indices chainExp
    rw [Finset.sum_image he.injOn]
    simp only [Int.toNat_natCast]
  · refine (norm_add_le _ _).trans (add_le_add (field_norm z N _) ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hx _) (link_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro j hj k hk h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
    rw [lt_abs] at h
    simp only [Int.toNat_natCast]
    exact hC (hA (by omega) (by omega)) (hA (by omega) (by omega))
  · intro j hj hn
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [near, Finset.mem_insert, Finset.mem_singleton, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, not_or] at hn
    rw [add_sub_cancel_left]
    simp only [Int.toNat_natCast]
    exact hC (link_away (by omega) (by omega)) (link_away (by omega) (by omega))

/-- The constant of the evolution in imaginary time of one bond, uniform in the chain length. -/
def bondCost (z Δ : ℝ) : ℝ := uniformCost (16 * size 1 z Δ)

theorem bondCost_nonneg (z Δ : ℝ) : 0 ≤ bondCost z Δ := by
  have := size_nonneg 1 z Δ
  unfold bondCost uniformCost majorant
  positivity

/-- The evolution in imaginary time of a change y of the couplings, for real x in [-1,1]. -/
theorem interaction_chain {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (y : ℕ → ℂ) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹) :
    ‖interaction (chainExp z Δ N (fun i => (x i : ℂ))) (chainExp z Δ N (fun i => (x i : ℂ) + y i)) u‖ ≤
      bondCost z Δ * ∑ i ∈ Finset.range N, ‖y i‖ := by
  rw [chainExp_add, interaction, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := (chain_local (z := z) (Δ := Δ) (N := N) hx i).bound u hu
  rw [interaction, add_sub_cancel_left] at h
  rw [mul_smul_comm, smul_mul_assoc, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The trace of e^H X for the couplings x + y, with x real in [-1,1] and y complex, is at most Z(x) exp(c Σ|y_i|) ‖X‖.  The
constant c depends on z and Δ only and not on the length of the chain. -/
theorem trace_chain {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (y : ℕ → ℂ) (X : Physical N) :
    ‖(exp (chainExp z Δ N (fun i => (x i : ℂ) + y i)) * X).trace‖ ≤
      partition (chainExp z Δ N (fun i => (x i : ℂ))) * (Real.exp (bondCost z Δ * ∑ i ∈ Finset.range N, ‖y i‖) * ‖X‖) := by
  set K := chainExp z Δ N (fun i => (x i : ℂ)) with hK
  set H := chainExp z Δ N (fun i => (x i : ℂ) + y i) with hH
  have hs : IsSelfAdjoint K := chainExp_self x
  have hp := partition_pos hs
  have h1 := (half_comparison K H fun u hu => interaction_chain hx y hu).1
  have h2 : ‖Gibbs.half H * Gibbs.half (-K)‖ ≤ Real.exp (bondCost z Δ * (∑ i ∈ Finset.range N, ‖y i‖) / 2) := by
    have h3 := (half_comparison K (chainExp z Δ N (fun i => (x i : ℂ) + star (y i))) fun u hu =>
      interaction_chain hx (fun i => star (y i)) hu).1
    simp only [norm_star] at h3
    rw [← norm_star, star_mul]
    have e1 : star (Gibbs.half (-K)) = Gibbs.half (-K) := by
      unfold Gibbs.half
      rw [NormedSpace.star_exp, star_smul, star_trivial, star_neg, hs.star_eq]
    have e2 : star (Gibbs.half H) = Gibbs.half (chainExp z Δ N (fun i => (x i : ℂ) + star (y i))) := by
      unfold Gibbs.half
      rw [NormedSpace.star_exp, star_smul, star_trivial, hH, chainExp_star]
      simp
    rw [e1, e2]
    exact h3
  have h4 : exp H = (Gibbs.half H * Gibbs.half (-K)) * exp K * (Gibbs.half (-K) * Gibbs.half H) := by
    have e1 : Gibbs.half K * Gibbs.half (-K) = 1 := half_inv K
    have e2 : Gibbs.half (-K) * Gibbs.half K = 1 := by have := half_inv (-K); rwa [neg_neg] at this
    have e3 : ∀ A : Physical N, Gibbs.half A * Gibbs.half A = exp A := fun A => by
      let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
      unfold Gibbs.half
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num
    rw [← e3 K, ← e3 H]
    calc Gibbs.half H * Gibbs.half H =
          Gibbs.half H * (Gibbs.half (-K) * Gibbs.half K) * (Gibbs.half K * Gibbs.half (-K)) * Gibbs.half H := by
          rw [e1, e2, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]
  have h5 : (exp H * X).trace =
      (partition K : ℂ) * mean K ((Gibbs.half (-K) * Gibbs.half H) * X * (Gibbs.half H * Gibbs.half (-K))) := by
    unfold mean state normalized
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      show (partition K : ℂ) * ((exp K).trace.re : ℂ)⁻¹ = 1 from mul_inv_cancel₀ (by exact_mod_cast hp.ne'), one_mul, h4]
    generalize Gibbs.half H * Gibbs.half (-K) = E₁
    generalize Gibbs.half (-K) * Gibbs.half H = E₂
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm E₁]
    simp only [mul_assoc]
  rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine mul_le_mul_of_nonneg_left ((norm_state_trace hs _).trans ?_) hp.le
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _) (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_right_comm, ← Real.exp_add]
  ring_nf

open StringsIX.FiniteDifference (expected supported independent radius radius_pos)

/-- At zero field the expectation of the product measure is the normalized trace. -/
theorem expected_trace (M : Physical N) : expected 0 M = ((2:ℂ)^N)⁻¹ * M.trace := by
  have h1 : ∀ s, Distinct.ColumnTrace.Charge.Grid.Cumulant.probability 0 s = 2⁻¹ := fun s => by
    unfold Distinct.ColumnTrace.Charge.Grid.Cumulant.probability
    norm_num [Distinct.ColumnTrace.Charge.Grid.Cumulant.spinSum]
  unfold expected Distinct.ColumnTrace.Charge.Grid.Cumulant.law
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rw [inv_pow]

/-- If the coupling at the bond c vanishes, the trace factorizes there, and the mean of an operator on the sites ≤ c does not
depend on the couplings to the right of c. -/
theorem split_chain {x x' : ℕ → ℂ} {c : ℕ} (h0 : x c = 0) (h : ∀ i ≤ c, x' i = x i) {X : Physical N}
    (hX : ∀ k, c < k → k < N → Away X k) :
    (exp (chainExp z Δ N x) * X).trace * (exp (chainExp z Δ N x')).trace =
      (exp (chainExp z Δ N x') * X).trace * (exp (chainExp z Δ N x)).trace := by
  let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
  let L : (ℕ → ℂ) → Physical N := fun x => ∑ i ∈ (Finset.range N).filter (· ≤ c), (field z N i + x i • link Δ N i)
  let R : (ℕ → ℂ) → Physical N := fun x => ∑ i ∈ (Finset.range N).filter (¬ · ≤ c), (field z N i + x i • link Δ N i)
  let S : Finset (Fin N) := Finset.univ.filter fun k => k.val ≤ c
  have hsum : ∀ x, chainExp z Δ N x = L x + R x := fun x => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hL : L x' = L x := Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_filter.1 hi).2]
  have aL : ∀ k, c < k → Away (L x) k := fun k hk a e => by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    have hi := (Finset.mem_filter.1 hi).2
    refine (field_away (by omega) z a e).add_left ?_
    rcases eq_or_lt_of_le hi with rfl | hi
    · rw [h0, zero_smul]; exact Commute.zero_left _
    · exact (link_away (by omega) (by omega) a e).smul_left _
  have aR : ∀ x, ∀ k ≤ c, Away (R x) k := fun x k hk a e => by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    have hi := (Finset.mem_filter.1 hi).2
    exact (field_away (by omega) z a e).add_left ((link_away (by omega) (by omega) a e).smul_left _)
  have hc : ∀ x', Commute (L x) (R x') := fun x' => by
    refine Commute.sum_right _ _ _ fun i hi => ?_
    have hi := (Finset.mem_filter.1 hi).2
    exact ((aL i (by omega)).field_comm z).add_right ((link_comm (aL i (by omega)) (aL (i+1) (by omega))).smul_right _)
  have key : ∀ (x' : ℕ → ℂ) (hL : L x' = L x) (Y : Physical N), (∀ k, c < k → k < N → Away Y k) →
      (exp (chainExp z Δ N x') * Y).trace = (2:ℂ)^N * (expected 0 (Y * exp (L x)) * expected 0 (exp (R x'))) := by
    intro x' hL Y hY
    have h1 : supported S (Y * exp (L x)) := fun i hi a e => by
      have hi : c < i.val := by simpa [S] using hi
      exact (hY i hi i.isLt a e).mul_left (aL i hi a e).exp_left
    have h2 : supported Sᶜ (exp (R x')) := fun i hi a e => by
      have hi : i.val ≤ c := by simpa [S] using hi
      exact (aR x' i hi a e).exp_left
    rw [← independent 0 h1 h2, expected_trace, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N two_ne_zero), one_mul, hsum, hL,
      NormedSpace.exp_add_of_commute (hc x'), Matrix.trace_mul_comm, mul_assoc]
  have h1 : ∀ k, c < k → k < N → Away (1 : Physical N) k := fun _ _ _ _ _ => Commute.one_left _
  have e1 := key x rfl X hX
  have e2 := key x' hL X hX
  have e3 := key x rfl 1 h1
  have e4 := key x' hL 1 h1
  rw [mul_one] at e3 e4
  rw [e1, e2, e3, e4]
  ring

/-- The couplings Y j at the bonds p + j, j < q. -/
def bridge (p q : ℕ) (Y : Fin q → ℂ) (i : ℕ) : ℂ := ∑ j : Fin q, if i = p + j.val then Y j else 0

theorem bridge_at (p : ℕ) {q : ℕ} (Y : Fin q → ℂ) (j : Fin q) : bridge p q Y (p + j.val) = Y j := by
  unfold bridge
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by omega))]
  exact ite_eq_left rfl

theorem bridge_off (p : ℕ) {q : ℕ} (Y : Fin q → ℂ) {i : ℕ} (h : i < p ∨ p + q ≤ i) : bridge p q Y i = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => by have := j.isLt; omega

theorem bridge_norm (p : ℕ) {q : ℕ} (Y : Fin q → ℂ) (N : ℕ) : ∑ i ∈ Finset.range N, ‖bridge p q Y i‖ ≤ ∑ j, ‖Y j‖ := by
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ∀ i, ‖if i = p + j.val then Y j else (0:ℂ)‖ = if i = p + j.val then ‖Y j‖ else 0 := fun i => by split <;> simp
  simp only [h1, Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact norm_nonneg _

/-- The trace of e^H X with the couplings x at all bonds, t at the bond w and κY at the bonds p + j. -/
def bent (z Δ : ℝ) (x : ℕ → ℝ) (p q w : ℕ) (κ : ℝ) (X : Physical N) (t : ℂ) (Y : Fin q → ℂ) : ℂ :=
  (exp (chainExp z Δ N (fun i => (x i : ℂ) + ((if i = w then t else 0) + κ * bridge p q Y i))) * X).trace

/-- `bent` is bounded by an exponential of the sum of the moduli of the couplings. -/
theorem bent_bound {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (p q w : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (X : Physical N) (t : ℂ)
    (Y : Fin q → ℂ) :
    ‖bent z Δ x p q w κ X t Y‖ ≤ partition (chainExp z Δ N (fun i => (x i : ℂ))) *
      (Real.exp (bondCost z Δ * (‖t‖ + κ * ∑ j, ‖Y j‖)) * ‖X‖) := by
  have hp := partition_pos (chainExp_self (z := z) (Δ := Δ) (N := N) x)
  refine (trace_chain hx _ X).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ?_ (bondCost_nonneg z Δ))) (norm_nonneg _)) hp.le)
  refine (Finset.sum_le_sum fun i _ => norm_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have h1 : ∀ i, ‖if i = w then t else (0:ℂ)‖ = if i = w then ‖t‖ else 0 := fun i => by split <;> simp
    simp only [h1, Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact norm_nonneg _
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bridge_norm p Y N) hκ

/-- `bent` is entire along every complex line of couplings. -/
theorem bent_diff (x : ℕ → ℝ) (p q w : ℕ) (κ : ℝ) (X : Physical N) (t : ℂ) (Y Z : Fin q → ℂ) :
    Differentiable ℂ fun s : ℂ => bent z Δ x p q w κ X t (Y + s • Z) := by
  have h1 : ∀ s : ℂ, chainExp z Δ N (fun i => (x i : ℂ) + ((if i = w then t else 0) + κ * bridge p q (Y + s • Z) i)) =
      chainExp z Δ N (fun i => (x i : ℂ) + ((if i = w then t else 0) + κ * bridge p q Y i)) +
        s • ∑ i ∈ Finset.range N, (κ * bridge p q Z i) • link Δ N i := fun s => by
    rw [Finset.smul_sum]
    simp only [smul_smul]
    rw [← chainExp_add]
    congr 1
    funext i
    have h2 : bridge p q (Y + s • Z) i = bridge p q Y i + s * bridge p q Z i := by
      unfold bridge
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    rw [h2]; ring
  unfold bent
  simp only [h1]
  intro s
  refine AnalyticAt.differentiableAt ?_
  have h2 : AnalyticAt ℂ (fun s : ℂ => chainExp z Δ N (fun i => (x i : ℂ) + ((if i = w then t else 0) + κ * bridge p q Y i)) +
      s • ∑ i ∈ Finset.range N, (κ * bridge p q Z i) • link Δ N i) s :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h3 := (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h2
  exact ((Matrix.traceLinearMap (Fin N → Bool) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp (h3.mul analyticAt_const)

open StringsIX.FiniteDifference (diff bound)

/-- Let X act on the sites ≤ p, and let the index w at Tr(e^H X) and at Z = Tr e^H say that the chain contains the bond p + q.
Then Tr(e^H X)_w Z - Tr(e^H X) Z_w is O(16^{-q}): as a function of the q couplings at the bonds p, ..., p + q - 1 it vanishes
whenever one of them is zero, and `FiniteDifference.bound` estimates the finite difference over all q of them. -/
theorem bent_gap {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) {p q : ℕ} (h0 : ∀ i, p ≤ i → i < p + q → x i = 0) {X : Physical N}
    (hX : ∀ k, p < k → k < N → Away X k) {b : ℝ} (hb : (2 * bondCost z Δ + 1) * |b| < radius) :
    ‖bent z Δ x p q (p+q) 1 X b (fun _ => b) * bent z Δ x p q (p+q) 1 (1 : Physical N) 0 (fun _ => b) -
        bent z Δ x p q (p+q) 1 X 0 (fun _ => b) * bent z Δ x p q (p+q) 1 (1 : Physical N) b (fun _ => b)‖ ≤
      2 * partition (chainExp z Δ N (fun i => (x i : ℂ))) ^ 2 * Real.exp (bondCost z Δ * |b|) * ‖X‖ * (1/16)^q := by
  have hc := bondCost_nonneg z Δ
  set c := bondCost z Δ with hcd
  set Z := partition (chainExp z Δ N (fun i => (x i : ℂ))) with hZd
  have hZ : 0 < Z := partition_pos (chainExp_self x)
  rcases eq_or_ne X 0 with rfl | hX0
  · have h1 : ∀ t, bent z Δ x p q (p+q) 1 (0 : Physical N) t (fun _ => (b:ℂ)) = 0 := fun t => by
      unfold bent; rw [mul_zero, Matrix.trace_zero]
    rw [h1, h1, zero_mul, zero_mul, sub_zero, norm_zero]
    positivity
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX0
  have hone : ‖(1 : Physical N)‖ = 1 := norm_one
  let κ : ℝ := (2 * c + 1)⁻¹
  have hκ : 0 < κ := by positivity
  let m : ℝ := 2 * Z ^ 2 * Real.exp (c * |b|) * ‖X‖
  have hm : 0 < m := by positivity
  let φ : PiLp 1 (fun _ : Fin q => ℂ) → ℂ := fun Y =>
    (bent z Δ x p q (p+q) κ X b Y.ofLp * bent z Δ x p q (p+q) κ (1 : Physical N) 0 Y.ofLp -
      bent z Δ x p q (p+q) κ X 0 Y.ofLp * bent z Δ x p q (p+q) κ (1 : Physical N) b Y.ofLp) / m
  have hφd : ∀ Y Z : PiLp 1 (fun _ : Fin q => ℂ), Differentiable ℂ (fun s : ℂ => φ (Y + s • Z)) := fun Y Z =>
    (((bent_diff x p q (p+q) κ X b Y.ofLp Z.ofLp).mul (bent_diff x p q (p+q) κ (1 : Physical N) 0 Y.ofLp Z.ofLp)).sub
      ((bent_diff x p q (p+q) κ X 0 Y.ofLp Z.ofLp).mul (bent_diff x p q (p+q) κ (1 : Physical N) b Y.ofLp Z.ofLp))).div_const _
  have hφb : ∀ Y : PiLp 1 (fun _ : Fin q => ℂ), ‖φ Y‖ ≤ Real.exp ‖Y‖ := fun Y => by
    have e1 : ∑ j, ‖Y.ofLp j‖ = ‖Y‖ := (PiLp.norm_eq_of_L1 Y).symm
    have b1 := bent_bound (z := z) (Δ := Δ) hx p q (p+q) hκ.le X (b:ℂ) Y.ofLp
    have b2 := bent_bound (z := z) (Δ := Δ) hx p q (p+q) hκ.le (1 : Physical N) 0 Y.ofLp
    have b3 := bent_bound (z := z) (Δ := Δ) hx p q (p+q) hκ.le X 0 Y.ofLp
    have b4 := bent_bound (z := z) (Δ := Δ) hx p q (p+q) hκ.le (1 : Physical N) (b:ℂ) Y.ofLp
    rw [e1, ← hZd, ← hcd] at b1 b2 b3 b4
    rw [Complex.norm_real, Real.norm_eq_abs] at b1 b4
    rw [norm_zero, zero_add] at b2 b3
    rw [hone, mul_one] at b2 b4
    have b5 : ‖φ Y‖ ≤ (Z * (Real.exp (c * (|b| + κ * ‖Y‖)) * ‖X‖) * (Z * Real.exp (c * (κ * ‖Y‖))) +
        Z * (Real.exp (c * (κ * ‖Y‖)) * ‖X‖) * (Z * Real.exp (c * (|b| + κ * ‖Y‖)))) / m := by
      unfold φ
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hm.le
      · rw [norm_mul]; exact mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul b3 b4 (norm_nonneg _) (by positivity)
    refine b5.trans ?_
    have e2 : Z * (Real.exp (c * (|b| + κ * ‖Y‖)) * ‖X‖) * (Z * Real.exp (c * (κ * ‖Y‖))) +
        Z * (Real.exp (c * (κ * ‖Y‖)) * ‖X‖) * (Z * Real.exp (c * (|b| + κ * ‖Y‖))) = m * Real.exp (2 * c * κ * ‖Y‖) := by
      have e3 : Real.exp (c * (|b| + κ * ‖Y‖)) = Real.exp (c * |b|) * Real.exp (c * (κ * ‖Y‖)) := by
        rw [← Real.exp_add]; ring_nf
      have e4 : Real.exp (2 * c * κ * ‖Y‖) = Real.exp (c * (κ * ‖Y‖)) * Real.exp (c * (κ * ‖Y‖)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e3, e4]
      unfold m
      ring
    rw [e2, mul_div_cancel_left₀ _ hm.ne']
    refine Real.exp_le_exp.2 (mul_le_of_le_one_left (norm_nonneg _) ?_)
    unfold κ
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  let v : Fin q → PiLp 1 (fun _ : Fin q => ℂ) := fun j => PiLp.single 1 j (1:ℂ)
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => by
    unfold v
    rw [PiLp.norm_single, norm_one]
  let y : ℂ := ((b * (2 * c + 1) : ℝ) : ℂ)
  have hy : ‖y‖ < radius := by
    unfold y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * c + 1), mul_comm]
    exact hb
  have hU : ∀ (U : Finset (Fin q)) j, (0 + y • ∑ i ∈ U, v i).ofLp j = if j ∈ U then y else 0 := fun U j => by
    simp [v, Finset.sum_apply, Pi.single_apply]
  have hzero : ∀ U : Finset (Fin q), U ≠ Finset.univ → FiniteDifference.moment φ v y 0 U = 0 := fun U hne => by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ U := by
      by_contra! h; exact hne (Finset.eq_univ_iff_forall.2 h)
    have h1 := split_chain (z := z) (Δ := Δ) (N := N) (c := p + j.val) (X := X)
      (x := fun i => (x i : ℂ) + ((if i = p+q then (b:ℂ) else 0) + κ * bridge p q (0 + y • ∑ i ∈ U, v i).ofLp i))
      (x' := fun i => (x i : ℂ) + ((if i = p+q then (0:ℂ) else 0) + κ * bridge p q (0 + y • ∑ i ∈ U, v i).ofLp i))
      (by
        have := j.isLt
        simp only [bridge_at, hU, hj, ite_false, h0 _ (Nat.le_add_right p j.val) (by omega), Complex.ofReal_zero, mul_zero,
          add_zero, ite_eq_right (show ¬ p + j.val = p + q by omega)])
      (fun i hi => by
        have := j.isLt
        simp only [ite_eq_right (show ¬ i = p + q by omega)])
      (fun k hk hk2 => hX k (by omega) hk2)
    unfold FiniteDifference.moment φ bent
    rw [mul_one, mul_one, h1, sub_self, zero_div]
  have hfull : ∀ (X : Physical N) (t : ℂ), bent z Δ x p q (p+q) κ X t (0 + y • ∑ i ∈ Finset.univ, v i).ofLp =
      bent z Δ x p q (p+q) 1 X t (fun _ => b) := fun X t => by
    have h1 : (0 + y • ∑ i ∈ Finset.univ, v i).ofLp = fun _ => y := by
      funext j; rw [hU]; simp
    have h2 : ∀ i, (κ:ℂ) * bridge p q (fun _ : Fin q => y) i = ((1:ℝ):ℂ) * bridge p q (fun _ : Fin q => (b:ℂ)) i := fun i => by
      unfold bridge
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · unfold y κ
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        field_simp
      · simp
    unfold bent
    rw [h1]
    simp only [h2]
  have h1 := bound (φ := φ) (v := v) hφd hφb hv hy Finset.univ 0
  rw [diff, Finset.sum_eq_single_of_mem Finset.univ (by simp) (fun U _ hne => by
    rw [Finset.union_empty, hzero U hne, mul_zero]), Finset.union_empty, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_zero, Real.exp_zero, mul_one, Finset.card_univ, Fintype.card_fin] at h1
  unfold FiniteDifference.moment φ at h1
  rw [hfull, hfull, hfull, hfull, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_le_iff₀ hm] at h1
  refine h1.trans (le_of_eq ?_)
  unfold m
  ring

/-- The trace of e^K is the partition function. -/
theorem trace_exp {K : Physical N} (hK : IsSelfAdjoint K) : (exp K).trace = (partition K : ℂ) := by
  have h1 := mean_one hK
  have h2 : (partition K : ℂ) ≠ 0 := by exact_mod_cast (partition_pos hK).ne'
  unfold state normalized at h1
  rw [Matrix.trace_smul, smul_eq_mul] at h1
  change (partition K : ℂ)⁻¹ * _ = 1 at h1
  field_simp at h1
  exact h1

/-- The trace of e^K X is the partition function times the mean of X. -/
theorem trace_mean {K : Physical N} (hK : IsSelfAdjoint K) (X : Physical N) :
    (exp K * X).trace = (partition K : ℂ) * mean K X := by
  have h2 : (partition K : ℂ) ≠ 0 := by exact_mod_cast (partition_pos hK).ne'
  unfold mean state normalized
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact (mul_inv_cancel_left₀ h2 _).symm

/-- The partition functions for two families of couplings in [-1,1]. -/
theorem partition_compare {x x' : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    partition (chainExp z Δ N (fun i => (x' i : ℂ))) ≤
      partition (chainExp z Δ N (fun i => (x i : ℂ))) * Real.exp (bondCost z Δ * ∑ i ∈ Finset.range N, |x' i - x i|) := by
  have h1 := trace_chain (z := z) (Δ := Δ) (N := N) hx (fun i => ((x' i - x i : ℝ) : ℂ)) 1
  have h2 : (fun i => (x i : ℂ) + ((x' i - x i : ℝ) : ℂ)) = fun i => (x' i : ℂ) := by
    funext i; push_cast; ring
  rw [h2, mul_one, trace_exp (chainExp_self x'), Complex.norm_real, Real.norm_of_nonneg (partition_pos (chainExp_self x')).le,
    norm_one, mul_one] at h1
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h1

/-- Removing the bond p + q from a chain with the coupling b changes the mean of an operator on the sites ≤ p by at most
2e^{2-q}‖X‖, for |b| below a constant that depends on z and Δ only. -/
theorem mean_gap {p q : ℕ} {X : Physical N} (hX : ∀ k, p < k → k < N → Away X k) {b : ℝ}
    (hb : (2 * bondCost z Δ + 1) * |b| < radius) :
    ‖mean (chainExp z Δ N (fun _ => (b : ℂ))) X - mean (chainExp z Δ N (fun i => ((if i = p + q then 0 else b : ℝ) : ℂ))) X‖ ≤
      2 * Real.exp (2 - q) * ‖X‖ := by
  have hc := bondCost_nonneg z Δ
  have hb1 : |b| ≤ 1 := by
    have := FiniteDifference.radius_small
    nlinarith [abs_nonneg b, mul_nonneg hc (abs_nonneg b)]
  have hcb : 2 * bondCost z Δ * |b| ≤ 1 := by
    have := FiniteDifference.radius_small
    nlinarith [abs_nonneg b]
  let x : ℕ → ℝ := fun i => if p ≤ i ∧ i ≤ p + q then 0 else b
  have hx : ∀ i, |x i| ≤ 1 := fun i => by unfold x; split <;> simp [hb1]
  have h1 := bent_gap (z := z) (Δ := Δ) hx (p := p) (q := q) (fun i h h' => ite_eq_left ⟨h, h'.le⟩) hX hb
  have hA : ∀ i, (x i : ℂ) + ((if i = p + q then (b:ℂ) else 0) + ((1:ℝ):ℂ) * bridge p q (fun _ => (b:ℂ)) i) =
      (b : ℂ) := fun i => by
    by_cases h : p ≤ i ∧ i < p + q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
      have := bridge_at p (fun _ : Fin q => (b:ℂ)) ⟨j, by omega⟩
      rw [this]
      simp [x, h.2.le, show j ≠ q by omega]
    · rw [bridge_off p _ (by omega)]
      by_cases h' : i = p + q
      · simp [x, h']
      · simp [x, h', show ¬ (p ≤ i ∧ i ≤ p + q) by omega]
  have hB : ∀ i, (x i : ℂ) + ((if i = p + q then (0:ℂ) else 0) + ((1:ℝ):ℂ) * bridge p q (fun _ => (b:ℂ)) i) =
      ((if i = p + q then 0 else b : ℝ) : ℂ) := fun i => by
    by_cases h : p ≤ i ∧ i < p + q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
      have := bridge_at p (fun _ : Fin q => (b:ℂ)) ⟨j, by omega⟩
      rw [this]
      simp [x, h.2.le, show j ≠ q by omega]
    · rw [bridge_off p _ (by omega)]
      by_cases h' : i = p + q
      · simp [x, h']
      · simp [x, h', show ¬ (p ≤ i ∧ i ≤ p + q) by omega]
  set x₁ : ℕ → ℝ := fun i => if i = p + q then 0 else b with hx₁
  have hx1 : ∀ i, |x₁ i| ≤ 1 := fun i => by unfold x₁; split <;> simp [hb1]
  set A := chainExp z Δ N (fun _ => (b : ℂ)) with hAd
  set A' := chainExp z Δ N (fun i => (x₁ i : ℂ)) with hAd'
  have sA : IsSelfAdjoint A := chainExp_self fun _ => b
  have sA' : IsSelfAdjoint A' := chainExp_self x₁
  have pA := partition_pos sA
  have pA' := partition_pos sA'
  unfold bent at h1
  simp only [hA, hB, mul_one] at h1
  rw [← hAd, ← hAd', trace_mean sA, trace_mean sA', trace_exp sA, trace_exp sA'] at h1
  have e1 : (partition A : ℂ) * mean A X * (partition A' : ℂ) - (partition A' : ℂ) * mean A' X * (partition A : ℂ) =
      ((partition A * partition A' : ℝ) : ℂ) * (mean A X - mean A' X) := by push_cast; ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos pA pA').le] at h1
  have hsum : ∀ (x' : ℕ → ℝ), (∀ i, |x i - x' i| ≤ if i ∈ Finset.Icc p (p+q) then |b| else 0) →
      ∑ i ∈ Finset.range N, |x i - x' i| ≤ (q+1) * |b| := fun x' h => by
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg b)
    have h2 : ((Finset.range N).filter (· ∈ Finset.Icc p (p+q))).card ≤ (Finset.Icc p (p+q)).card :=
      Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
    rw [Nat.card_Icc] at h2
    have h3 : ((Finset.range N).filter (· ∈ Finset.Icc p (p+q))).card ≤ q + 1 := by omega
    exact_mod_cast h3
  have z1 := partition_compare (z := z) (Δ := Δ) (N := N) (x := fun _ => b) (x' := x) (fun _ => hb1)
  have z2 := partition_compare (z := z) (Δ := Δ) (N := N) (x := x₁) (x' := x) hx1
  have s1 := hsum (fun _ => b) fun i => by
    unfold x; simp only [Finset.mem_Icc]; split <;> simp
  have s2 := hsum x₁ fun i => by
    unfold x x₁; simp only [Finset.mem_Icc]
    by_cases h : p ≤ i ∧ i ≤ p + q
    · by_cases h' : i = p + q <;> simp [h, h']
    · simp [h, show ¬ i = p + q by omega]
  rw [← hAd] at z1
  rw [← hAd'] at z2
  set Z := partition (chainExp z Δ N (fun i => (x i : ℂ))) with hZd
  have hZ : 0 < Z := partition_pos (chainExp_self x)
  have hexp : ∀ s : ℝ, s ≤ (q+1) * |b| → Real.exp (bondCost z Δ * s) ≤ Real.exp ((q+1)/2) := fun s hs => by
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hs hc).trans ?_)
    have : (0:ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [mul_le_mul_of_nonneg_left hcb (by positivity : (0:ℝ) ≤ (q+1)/2)]
  have z3 : Z ≤ partition A * Real.exp ((q+1)/2) := z1.trans (mul_le_mul_of_nonneg_left (hexp _ s1) pA.le)
  have z4 : Z ≤ partition A' * Real.exp ((q+1)/2) := z2.trans (mul_le_mul_of_nonneg_left (hexp _ s2) pA'.le)
  have z5 : Z ^ 2 ≤ (partition A * partition A') * Real.exp (q+1) := by
    refine (pow_two Z).trans_le ((mul_le_mul z3 z4 hZ.le (by positivity)).trans (le_of_eq ?_))
    rw [show Real.exp ((q:ℝ)+1) = Real.exp ((q+1)/2) * Real.exp ((q+1)/2) by rw [← Real.exp_add]; ring_nf]
    ring
  have z6 : Real.exp (bondCost z Δ * |b|) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc (abs_nonneg b)])
  have z7 : ((1:ℝ)/16)^q ≤ Real.exp (-2*q) := by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ q
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have h2 := Real.exp_one_lt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have h2 : partition A * partition A' * ‖mean A X - mean A' X‖ ≤
      partition A * partition A' * (2 * Real.exp (2 - q) * ‖X‖) := by
    refine h1.trans ?_
    have e2 : Real.exp (2 - q) = Real.exp (q+1) * Real.exp 1 * Real.exp (-2*q) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e2]
    have hn := norm_nonneg X
    calc 2 * Z^2 * Real.exp (bondCost z Δ * |b|) * ‖X‖ * (1/16)^q
        ≤ 2 * (partition A * partition A' * Real.exp (q+1)) * Real.exp 1 * ‖X‖ * Real.exp (-2*q) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 (mul_pos pA pA')

open Gibbs.Centered.Cluster (Deletion pack cat cat_assoc)
open StringsIX.Resonance.Model (PrefixEstimate prefix_deletion norm_join)

theorem masked_link (b : ℝ) (c i : ℕ) :
    masked b z Δ N c i = field z N i + ((if i + 1 = c then 0 else b : ℝ) : ℂ) • link Δ N i := by
  have h1 : ∀ i j, pair b Δ 0 N i j = (b : ℂ) • pair 1 Δ 0 N i j := fun i j => by
    unfold pair
    rw [one_smul]
    ext x y
    simp [Matrix.smul_apply]
    ring
  unfold masked link
  congr 1
  by_cases h : i + 1 < N <;> by_cases h' : i + 1 = c <;> simp [h, h', h1]

/-- The chain cut before the site c is the chain with the coupling zero at the bond c - 1. -/
theorem cut_chain (b : ℝ) (c : ℕ) :
    cutExponent b z Δ N c = chainExp z Δ N (fun i => ((if i + 1 = c then 0 else b : ℝ) : ℂ)) :=
  Finset.sum_congr rfl fun i _ => masked_link b c i

theorem free_chain (b : ℝ) : freeExponent b z Δ N = chainExp z Δ N (fun _ => (b : ℂ)) := by
  unfold freeExponent
  rw [cut_chain]
  simp

/-- The mean of an operator on the first factor in a chain that is cut. -/
theorem mean_split {n d : ℕ} (o : Bool) {K : Physical n} {T : Physical d} (hK : IsSelfAdjoint K) (hT : IsSelfAdjoint T)
    (hS : IsSelfAdjoint (splitExponent o K T)) (A : Physical n) :
    mean (splitExponent o K T) (Product.join o A 1) = mean K A := by
  have k1 : (partition K : ℂ) ≠ 0 := by exact_mod_cast (partition_pos hK).ne'
  have k2 : (partition T : ℂ) ≠ 0 := by exact_mod_cast (partition_pos hT).ne'
  have h1 := trace_mean hS (Product.join o A 1)
  have h2 := trace_exp hS
  rw [exp_split, join_mul, mul_one, trace_join, trace_mean hK, trace_exp hT] at h1
  rw [exp_split, trace_join, trace_exp hK, trace_exp hT] at h2
  rw [← h2] at h1
  have h3 : (partition K : ℂ) * partition T * (mean (splitExponent o K T) (Product.join o A 1) - mean K A) = 0 := by
    linear_combination -h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero k1 k2))

/-- The mean in the chain of d + (q + r) sites cut after the site d + q is the mean in the chain of d + q sites. -/
theorem mean_cut (b z Δ : ℝ) {d : ℕ} (q r : ℕ) (X : Physical d) :
    mean (cutExponent b z Δ (d + (q + r)) (d + q)) (Product.join false X (1 : Physical (q + r))) =
      mean (freeExponent b z Δ (d + q)) (Product.join false X (1 : Physical q)) := by
  have he : pack (Product.join false X (1 : Physical (q + r))) =
      pack (Product.join false (Product.join false X (1 : Physical q)) (1 : Physical r)) := by
    have h1 := cat_assoc (pack X) (pack (1 : Physical q)) (pack (1 : Physical r))
    have h2 : cat (pack (1 : Physical q)) (pack (1 : Physical r)) = pack (1 : Physical (q + r)) := by
      change pack (Product.join false (1 : Physical q) (1 : Physical r)) = _
      rw [join_one]
    rw [h2] at h1
    exact h1.symm
  have h1 := congrArg (fun A : Gibbs.Centered.Cluster.Segment => mean (cutExponent b z Δ A.1 (d + q)) A.2) he
  refine h1.trans ?_
  change mean (cutExponent b z Δ (d + q + r) (d + q)) (Product.join false (Product.join false X 1) 1) = _
  have h2 : splitExponent false (freeExponent b z Δ (d+q)) (freeExponent b z Δ r) = cutExponent b z Δ (d + q + r) (d + q) :=
    split_eq b z Δ false (d + q) r
  have h3 : IsSelfAdjoint (cutExponent b z Δ (d + q + r) (d + q)) := by rw [cut_chain]; exact chainExp_self _
  rw [← h2] at h3 ⊢
  exact mean_split false (free_self b z Δ _) (free_self b z Δ _) h3 _

/-- For |b| below a constant that depends on z and Δ only, the means of an operator X on the first d sites in the free chains of
d + q and of d + Q sites, q < Q, differ by at most 2e^{2-q}‖X‖. -/
theorem prefix_hot {b : ℝ} (hb : (2 * bondCost z Δ + 1) * |b| < radius) :
    PrefixEstimate (freeExponent b z Δ) (fun l => 2 * Real.exp (3 - l)) := by
  intro d q Q hd hq hQ X
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hQ
  have h1 := mean_cut b z Δ q (r + 1) X
  have hX : ∀ k, d - 1 < k → k < d + (q + (r + 1)) → Away (Product.join false X (1 : Physical (q + (r + 1)))) k :=
    fun k hk hk2 => Distinct.ColumnTrace.Charge.Grid.Impurity.left_away (by omega) hk2
  have h2 := mean_gap (z := z) (Δ := Δ) (p := d - 1) (q := q) hX hb
  rw [← free_chain, show (fun i => ((if i = d - 1 + q then 0 else b : ℝ) : ℂ)) =
    fun i => ((if i + 1 = d + q then 0 else b : ℝ) : ℂ) by
      funext i; simp only [show i = d - 1 + q ↔ i + 1 = d + q by omega], ← cut_chain, h1] at h2
  rw [norm_sub_rev]
  refine h2.trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · change _ ≤ 2 * Real.exp (3 - ((q + 1 : ℕ) : ℝ))
    rw [show (3:ℝ) - ((q + 1 : ℕ) : ℝ) = 2 - q by push_cast; ring]
  · exact (norm_join ..).trans_eq (by rw [norm_one, mul_one])

/-- The mean of a local operator in the free chain changes by O(e^{-2m}) when an end at distance m is changed, with constants that
are common to all b in a neighbourhood of 0. -/
theorem deletion_hot {b : ℝ} (hb : (2 * bondCost z Δ + 1) * |b| < radius) :
    Deletion (freeExponent b z Δ) (2 * Real.exp 2) 2 := by
  have he : (1:ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  refine prefix_deletion (prefix_hot hb) (by linarith) fun q m _ hq => ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  have : (2:ℝ) * m ≤ q := by exact_mod_cast hq
  push_cast
  linarith

/-- **The estimate that `TraceLimit.averaged_derivative` takes from clustering holds at b = 0 without a premise**, for all real z
and Δ. -/
theorem interval_zero (z Δ : ℝ) : ∃ ε d C, TraceLimit.Interval 0 z Δ ε d C := by
  have hc := bondCost_nonneg z Δ
  have hp := pairBound_nonneg 1 Δ
  have hr := radius_pos
  have he : (1:ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  let ε := min 1 (min (radius / (2 * (2 * bondCost z Δ + 1))) (1 / (64 * (pairBound 1 Δ + 1))))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity) (by positivity))
  have h1 : ε ≤ radius / (2 * (2 * bondCost z Δ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ε ≤ 1 / (64 * (pairBound 1 Δ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1 h2
  refine ⟨ε, 1/64, 2 * Real.exp 2, by norm_num, by linarith, hε, min_le_left _ _, ?_, fun u hu => ?_⟩
  · rw [abs_of_pos hε]
    nlinarith
  · have h3 : |u| ≤ ε := by
      rw [zero_sub, zero_add] at hu
      exact abs_le.2 hu
    have h4 : (2 * bondCost z Δ + 1) * |u| < radius := by nlinarith [abs_nonneg u]
    have h5 := deletion_hot h4
    norm_num
    exact h5

end XXZ.AnnalsGibbs.TBA.Bridge.Hot

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp.General (dLimit)
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion

theorem mean_total {n : ℕ} (K : Physical n) {ι : Type*} (s : Finset ι) (A : ι → Physical n) :
    mean K (∑ i ∈ s, A i) = ∑ i ∈ s, mean K (A i) := by
  unfold mean
  rw [Finset.mul_sum, Matrix.trace_sum]

/-- The finite mean of the differentiated pass is the sum over the lengths k < n of the site averages of the means of the
translates of the local increments A_k - A_{k-1} of (3.12). -/
theorem finiteMean_density {M : ℕ} {η u : ℂ} (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (b z Δ : ℝ) (n : ℕ) :
    finiteMean hp b z Δ n u = ∑ k ∈ Finset.range n, TraceLimit.density b z Δ (diffF (response hp u)) k n := by
  unfold finiteMean TraceLimit.density
  rw [traceD_full hp hg, fullF_range, mean_total, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold atLength
  rw [mean_total, ← Fin.sum_univ_eq_sum_range (fun i => mean (freeExponent b z Δ n) (TraceLimit.readSite _ k i n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold TraceLimit.readSite
  rw [dite_eq_left i.isLt]

/-- Every b-derivative of the finite mean converges to the derivative of the thermal mean, for a spectral parameter u with the
bounds `Caps`, if near b the means of local operators depend on a distant end by an exponentially small amount with common
constants (`TraceLimit.Interval`). -/
theorem finite_derivative {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ : ℝ} (h0 : Caps hp u b z Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) (hI : ∃ ε d C, TraceLimit.Interval b z Δ ε d C) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hp b z Δ L u) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => centre hp u b Δ z) b)) := by
  obtain ⟨hB, hl⟩ := returns_of_caps h0 hg
  have hJ := cutConstant_pos (16*Bond.size b z Δ)
  have ht := hl.translates (free_self b z Δ) hB.le hJ (xxz_cut le_rfl) false
  obtain ⟨ε, d, C, h1⟩ := hI
  obtain ⟨ε', d', h2, hd⟩ := h1.shrink h0.dg
  have h := h2.spatial_derivative ht (by positivity) hd tendsto_id n
  refine h.congr fun L => ?_
  congr 1
  funext t
  exact (finiteMean_density hp hg t z Δ L).symm

/-- The same for the parameters of the paper: v in the strip of Section 3.1 with Re v ≠ 0, and the limit d_D. -/
theorem strip_derivative {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ} (hi : Interior (M+1) (anisotropy t)) (hv : v.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit)) {b : ℝ} (z : ℝ)
    (hI : ∃ ε d C, TraceLimit.Interval b z (Real.cos t) ε d C) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hi b z (Real.cos t) L (Twisted.start M t v)) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => dLimit M hi b z v) b)) := by
  obtain ⟨B, K, δ, h⟩ := strict_caps_temp b z (Real.cos t) ha hv hi
  have hw : (⟨v.re, v.im - MetricForm.Line.phase phaseBit⟩ : ℂ) ∈ window (M+1) phaseBit t := ⟨hv, ha⟩
  have hg := window_scalar hw
  rw [parameter_eq] at hg
  have h2 := finite_derivative h.self_of_nhds hg hI n
  unfold Opp.General.dLimit
  rw [Opp.General.start_eq M phaseBit t]
  exact h2

/-- **The derivatives in b of the finite mean of the differentiated pass converge to those of d_D** (05_column.tex:71-91): for
every order n, every real b and z, and every v in the strip of Section 3.1 with Re v ≠ 0.  The premise is exponential clustering
at the one temperature that belongs to b. -/
theorem response_derivative {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ} (hi : Interior (M+1) (anisotropy t)) (hv : v.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit)) {b : ℝ} (z : ℝ)
    (hc : BergamaschiChen (linkTemperature b z (Real.cos t))) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hi b z (Real.cos t) L (Twisted.start M t v)) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => dLimit M hi b z v) b)) :=
  strip_derivative hi hv ha z (TraceLimit.links hc) n

/-- **At b = 0 the derivatives of every order converge without a premise on clustering** (05_column.tex:71-91). -/
theorem response_derivative_zero {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ} (hi : Interior (M+1) (anisotropy t))
    (hv : v.re ≠ 0) (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit)) (z : ℝ) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hi b z (Real.cos t) L (Twisted.start M t v)) 0) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => dLimit M hi b z v) 0)) :=
  strip_derivative hi hv ha z (Hot.interval_zero z (Real.cos t)) n

/-- **The second line of (3.19) from the finite chain**: `ExtraResponse` holds if for every n the n-th b-derivatives at b = 0 of
the finite means converge to the mixed derivative ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements.  No clustering is assumed. -/
theorem extraResponse_zero {M : ℕ} {a : Angle} {phaseBit : Bool} {z : ℝ} {u : ℂ} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit a.t (u.im - MetricForm.Line.phase phaseBit))
    (H : ∀ (hi : Interior (M+1) (anisotropy a.t)) (n : ℕ) (A : Extra.Line n (M+1) a z u),
      Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hi b z (Real.cos a.t) L (Twisted.start M a.t u)) 0) atTop
        (𝓝 (Distinct.ColumnTrace.Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0))) :
    ExtraResponse M a z u :=
  fun hi n A => tendsto_nhds_unique (H hi n A) (response_derivative_zero hi hu ha z n)

/-- The statement of `extraResponse_zero` with the limit of the derivatives taken from clustering at b = 0. -/
theorem extraResponse_of_trace {M : ℕ} {a : Angle} {phaseBit : Bool} {z : ℝ} {u : ℂ} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit a.t (u.im - MetricForm.Line.phase phaseBit))
    (hc : BergamaschiChen (linkTemperature 0 z (Real.cos a.t)))
    (H : ∀ (hi : Interior (M+1) (anisotropy a.t)) (n : ℕ) (A : Extra.Line n (M+1) a z u),
      Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteMean hi b z (Real.cos a.t) L (Twisted.start M a.t u)) 0) atTop
        (𝓝 (Distinct.ColumnTrace.Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0))) :
    ExtraResponse M a z u :=
  fun hi n A => tendsto_nhds_unique (H hi n A) (response_derivative hi hu ha z hc n)

#print axioms Hot.deletion_hot
#print axioms Hot.interval_zero
#print axioms finiteMean_density
#print axioms strip_derivative
#print axioms response_derivative
#print axioms response_derivative_zero
#print axioms extraResponse_zero
#print axioms extraResponse_of_trace
end XXZ.AnnalsGibbs.TBA.Bridge
end

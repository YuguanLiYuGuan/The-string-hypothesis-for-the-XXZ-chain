import StringsIX.CompactIXCited
import StringsIX.ClusterIXAssembly

/-! The trace norm version of the external input. Define the prefix
marginal by summing its suffix index and apply the trace pairing bound
for a self-adjoint matrix to the difference of two such marginals. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000
variable {b w z Δ B C γ D δ : ℝ} {H : Product.State} {n d : ℕ}

open scoped MatrixOrder ComplexOrder
variable {q : ℕ}

def prefixState (H : Product.State) (d q : ℕ) : Physical d :=
  Matrix.of fun x y => ∑ a : Bits q, state (H (d+q))
    ((pieces false d q).symm (x,a)) ((pieces false d q).symm (y,a))

theorem prefix_mean (H : Product.State) (X : Physical d) (q : ℕ) :
    mean (H (d+q)) (join false X (1 : Physical q)) =
      (prefixState H d q * X).trace := by
  simp only [mean,trace,diag_apply,Matrix.mul_apply]
  rw [sum_pieces]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_pieces (p:=d) (q:=q),joined_entry,Matrix.one_apply, mul_ite,
    mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,prefixState,Matrix.of_apply,Finset.sum_mul]
  rw [sum_comm]

theorem prefix_self (h : IsSelfAdjoint (H (d+q))) : IsSelfAdjoint (prefixState H d q) := by
  have hs : (state (H (d+q)))ᴴ = state (H (d+q)) := (state_pos h).posSemidef.isHermitian
  rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.conjTranspose_apply,prefixState,of_apply,star_sum]
  exact sum_congr rfl fun a _ => congrFun (congrFun hs _) _

theorem positive_pairing {Y : Physical n} (hy : 0 ≤ Y) (X : Physical n) :
    ‖(Y * X).trace‖ ≤ Y.trace.re * ‖X‖ := by
  rcases eq_zero_or_norm_pos X with h | h
  · simp [h]
  let S := CFC.sqrt Y
  have hs : S * Sᴴ = Y := by
    rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg _).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hy
  have hn : square Sᴴ = Y.trace.re := by
    rw [square_trace,conjTranspose_conjTranspose,trace_mul_comm,hs]
  have hb : square (X * S) ≤ ‖X‖^2 * Y.trace.re := by
    have hp := trace_pos_mul hy (sub_nonneg.mpr (star_bound X))
    simp only [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,Complex.real_smul,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mul_one,sub_nonneg] at hp
    rw [←weighted,weighted_trace,hs]
    exact hp
  have he : square ((‖X‖:ℂ) • Sᴴ) = ‖X‖^2 * square Sᴴ := by
    simp only [square,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h,mul_pow,←Finset.mul_sum]
  have hd := diagonal_estimate ((‖X‖:ℂ) • Sᴴ) (X * S)
  rw [he,hn,smul_mul_assoc] at hd
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h,← Finset.mul_sum] at hd
  conv_lhs => rw [←hs,trace_mul_cycle,trace_mul_cycle,Matrix.mul_assoc,Matrix.trace]
  simp only [Matrix.diag_apply]
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ h
  linarith

theorem traceNorm_pairing {Y : Physical n} (hy : IsSelfAdjoint Y) (X : Physical n) :
    ‖(Y * X).trace‖ ≤ traceNorm Y * ‖X‖ := by
  conv_lhs => rw [←CFC.posPart_sub_negPart Y hy,Matrix.sub_mul,trace_sub]
  rw [traceNorm,←CFC.posPart_add_negPart Y hy,trace_add,Complex.add_re,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (positive_pairing (CFC.posPart_nonneg Y) X) (positive_pairing (CFC.negPart_nonneg Y) X))

def MarginalEstimate (H : Product.State) (ε : ℕ → ℝ) : Prop :=
  ∀ d q Q : ℕ, 0 < d → 0 < q → q < Q →
    traceNorm (prefixState H d q - prefixState H d Q) ≤ ε (q+1)

theorem marginal_prefix {ε : ℕ → ℝ} (hh : ∀ n, 2 ≤ n → IsSelfAdjoint (H n))
    (he : MarginalEstimate H ε) : PrefixEstimate H ε := by
  intro d q Q hd hq hQ X
  rw [prefix_mean,prefix_mean,←trace_sub,←Matrix.sub_mul]
  exact (traceNorm_pairing ((prefix_self (hh (d+q) (by omega))).sub
    (prefix_self (hh (d+Q) (by omega)))) X).trans
    (mul_le_mul_of_nonneg_right (he d q Q hd hq hQ) (norm_nonneg X))

theorem LinkChain.self (hH : LinkChain B H) (hn : 2 ≤ n) : IsSelfAdjoint (H n) := by
  obtain ⟨A,Y,hA,hY,hs⟩ := hH
  rw [hs n hn,IsSelfAdjoint,star_smul,star_trivial,star_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ n from by
    have := mem_range.mp hi
    omega)
  rw [hY]
  change star (insertAt false i k (A i)) = insertAt false i k (A i)
  simp only [Matrix.star_eq_conjTranspose,insertAt,join_adjoint,Matrix.conjTranspose_one,
    show (A i)ᴴ = A i from (hA i).1]

/-- Corollary I.2 and Lemma B.1 of arXiv:2510.08533v2, in the
operator norm and trace norm respectively, restricted to qubits. -/
def SpinChainBounds (B : ℝ) : Prop :=
  ∃ C γ κ μ τ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < κ ∧ 0 < μ ∧ 0 < τ ∧
    LinkClustering B C γ ∧
    ∀ H : Product.State, LinkChain B H → MarginalEstimate H (marginalError C γ κ μ τ)

theorem SpinChainBounds.to_expectations (hc : SpinChainBounds B) :
    BergamaschiChen B := by
  obtain ⟨C,γ,κ,μ,τ,hC,hg,hk,hu,ht,hw,he⟩ := hc
  refine ⟨C,γ,κ,μ,τ,hC,hg,hk,hu,ht,hw,fun H hH => marginal_prefix ?_ (he H hH)⟩
  exact fun n hn => hH.self hn

theorem bulk_spin_chains_at (hc : SpinChainBounds (linkTemperature b z Δ)) :
    uniformBulk b z Δ :=
  bulk_cited_at hc.to_expectations

theorem bulk_spin_chains (hc : ∀ B : ℝ, 0 < B → SpinChainBounds B) (b z Δ : ℝ) :
    uniformBulk b z Δ :=
  bulk_spin_chains_at (hc _ (linkTemperature_pos b z Δ))

#print axioms XXZ.StringsIX.Resonance.Model.prefix_mean
#print axioms XXZ.StringsIX.Resonance.Model.prefix_self
#print axioms XXZ.StringsIX.Resonance.Model.positive_pairing
#print axioms XXZ.StringsIX.Resonance.Model.traceNorm_pairing
#print axioms XXZ.StringsIX.Resonance.Model.marginal_prefix
#print axioms XXZ.StringsIX.Resonance.Model.LinkChain.self
#print axioms XXZ.StringsIX.Resonance.Model.SpinChainBounds.to_expectations
#print axioms XXZ.StringsIX.Resonance.Model.bulk_spin_chains_at
#print axioms XXZ.StringsIX.Resonance.Model.bulk_spin_chains
end XXZ.StringsIX.Resonance.Model
end

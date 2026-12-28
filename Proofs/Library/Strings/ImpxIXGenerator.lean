import StringsIX.ImpxIXLayer
import StringsIX.ImpxIXEnds
import StringsIX.CumulIXPeriod

/-! Choose the open reference with the two ends uncoupled. Its scalar
shift R Δ cancels from the commutator. The remaining bonds of the free
generator are indexed by 0,...,R-2. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {d R k : ℕ}

def link (d : ℕ) (Δ : ℝ) (R i : ℕ) : Big d R :=
  extend (Fin d) (Gibbs.Bond.pair 1 Δ 0 R i (i+1))

def reference (Δ : ℝ) (R : ℕ) : Product.Physical R :=
  ((R:ℂ)*Δ) • (1:Product.Physical R) + freeExponent 1 0 Δ R

def base (d : ℕ) (Δ : ℝ) : JointOp d := up d (reference Δ)

theorem free_links_eq (Δ : ℝ) (R : ℕ) :
    freeExponent 1 0 Δ R = ∑ i ∈ range (R-1), Gibbs.Bond.pair 1 Δ 0 R i (i+1) := by
  rw [free_sum]
  simp [Gibbs.Bond.field]

theorem base_eq (d : ℕ) (Δ : ℝ) (R : ℕ) :
    base d Δ R = ((R:ℂ)*Δ) • (1:Big d R) + ∑ i ∈ range (R-1), link d Δ R i := by
  change copies (Spins R) (Fin d) (reference Δ R) = _
  rw [reference,free_links_eq,map_add,map_smul,map_sum]
  change _ • extend (Fin d) (1:Product.Physical R) + _ = _
  rw [extend_one]
  rfl

theorem ring_eq {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) (hR : 2 ≤ R) :
    (ordinaryJ W : Product.Physical R) = reference Δ R + Gibbs.Bond.pair 1 Δ 0 R (R-1) 0 := by
  have he := Cumulant.exponent_eq hW hw hΔ 0 1 hR
  simpa [Cumulant.K,Cumulant.charge_eq,reference,exponent,Gibbs.Bond.boundary,hR,add_assoc] using he

theorem link_norm [NeZero d] (Δ : ℝ) (R i : ℕ) : ‖link d Δ R i‖ ≤ pairBound 1 Δ := by
  rw [link,norm_extend]
  exact pair_norm ..

theorem comm_ext {A B : Product.Physical R} (h : Commute A B) :
    Commute (extend (Fin d) A) (extend (Fin d) B) := by
  show _ * _ = _ * _
  rw [extend_mul,extend_mul,h.eq]

theorem links_comm (d : ℕ) (Δ : ℝ) (R i j : ℕ) (h : i+1 < j ∨ j+1 < i) :
    Commute (link d Δ R i) (link d Δ R j) :=
  comm_ext (Gibbs.Bond.Away.pair_comm (pair_away (by omega) (by omega) 1 Δ 0)
    (pair_away (by omega) (by omega) 1 Δ 0) 1 Δ 0)

theorem left_away {A : Product.Physical k} {i : ℕ} (hi : k ≤ i) (hl : i < k+R) :
    Gibbs.Bond.Away (leftPart false k R A) i := by
  intro a b
  have he : E (k+R) i a b = rightPart false k R (E R (i-k) a b) := by
    rw [right_E _ _ (by omega)]
    simp [rightStart,Nat.add_sub_of_le hi]
  rw [he]
  change join false A (1:Product.Physical R) * join false (1:Product.Physical k) _ =
    join false (1:Product.Physical k) _ * join false A (1:Product.Physical R)
  simp only [join_mul,one_mul,mul_one]

theorem right_away {A : Product.Physical k} {i : ℕ} (hi : i < R) :
    Gibbs.Bond.Away (rightPart false R k A) i := by
  intro a b
  have he : E (R+k) i a b = leftPart false R k (E R i a b) := by
    rw [left_E _ _ hi]
    simp [leftStart]
  rw [he]
  change join false (1:Product.Physical R) A * join false _ (1:Product.Physical k) =
    join false _ (1:Product.Physical k) * join false (1:Product.Physical R) A
  simp only [join_mul,one_mul,mul_one]

theorem Simple.support {A : JointOp d} (ha : Simple A) (Δ : ℝ) :
    ∃ k, ∀ᶠ R in atTop, A R ∈ touched (R-1) (link d Δ R) k := by
  obtain ⟨P,Q,D,hp,hq,he⟩ := ha
  unfold Side at hp
  obtain ⟨k,hk,hp,hq⟩ := ((eventually_gt_atTop 0).and (hp.and (right_eq hq))).exists
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop k,he] with R hr he
  rw [he]
  refine ⟨hk,fun i hi h₀ h₁ => ?_⟩
  have hs (j : ℕ) (hj : k ≤ j) (hj' : j+k < R) : Gibbs.Bond.Away (P R * Q R) j := by
    have hl : Gibbs.Bond.Away (P R) j := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [hp]
      exact left_away hj (by omega)
    have hr' : Gibbs.Bond.Away (Q R) j := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
      rw [hq]
      exact right_away (by omega)
    exact fun a b => (hl a b).mul_left (hr' a b)
  exact (comm_ext (Gibbs.Bond.Away.pair_comm (hs i h₀ (by omega))
    (hs (i+1) (by omega) (by omega)) 1 Δ 0)).mul_left (disjoint_factors _ D).symm

theorem split_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) {N k : ℕ}
    (hk : 2*k ≤ N) (hz : ∀ i < N, k ≤ i → i+k < N → f i = 0) :
    (∑ i ∈ range N, f i) = ∑ i ∈ range k, (f i + f (N-1-i)) := by
  let q := N-k-k
  have hn : N = k+q+k := by unfold q; omega
  have hzero : (∑ i ∈ range q, f (k+i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact hz _ (by omega) (by omega) (by omega)
  conv_lhs => rw [hn,sum_range_add,sum_range_add,hzero,add_zero]
  rw [sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (k+q+i))]
  exact sum_congr rfl fun i hi => congrArg f (by have := mem_range.mp hi; omega)

theorem Simple.bracket {A : JointOp d} (ha : Simple A) (Δ : ℝ) :
    Local (A*base d Δ-base d Δ*A) := by
  obtain ⟨k,hk⟩ := ha.support Δ
  let P (i : ℕ) := up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site false i R) (site false (i+1) R))
  let Q (i : ℕ) := up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site true (i+1) R) (site true i R))
  have hP (i) : Local (P i) := local_pair d Δ _ _ _ _
  have hQ (i) : Local (Q i) := local_pair d Δ _ _ _ _
  have hl (B : JointOp d) (hB : Local B) : Local (A*B-B*A) :=
    (ha.locality.mul hB).sub (hB.mul ha.locality)
  refine (Local.sum (range k) (fun i => (A*P i-P i*A)+(A*Q i-Q i*A))
    (fun i _ => (hl _ (hP i)).add (hl _ (hQ i)))).congr ?_
  filter_upwards [hk,eventually_ge_atTop (2*k+1)] with R hr hR
  have he (i : ℕ) (hi : i ∈ range k) : Q i R = link d Δ R (R-1-1-i) := by
    have := mem_range.mp hi
    simp only [Q,up,site,ite_true,link]
    rw [show R-1-(i+1) = R-1-1-i by omega,show R-1-i = R-1-1-i+1 by omega]
  have hs := split_sum (comm (link d Δ R) (A R)) (N:=R-1) (k:=k) (by omega)
    (fun i hi h₀ h₁ => sub_eq_zero.mpr (hr.2 i hi h₀ h₁).eq)
  simp only [Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  rw [base_eq,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,
    Matrix.one_mul,add_sub_add_left_eq_sub,Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib]
  refine Eq.trans ?_ hs.symm
  apply sum_congr rfl
  intro i hi
  rw [he i hi]
  rfl

theorem Local.bracket {A : JointOp d} (ha : Local A) (Δ : ℝ) :
    Local (A*base d Δ-base d Δ*A) := by
  unfold Local at ha
  induction ha using Submodule.span_induction with
  | mem X hx => exact Simple.bracket hx Δ
  | zero => rw [zero_mul,mul_zero,sub_zero]; exact local_zero d
  | add X Y _ _ h₁ h₂ =>
    rw [add_mul,mul_add,add_sub_add_comm]
    exact h₁.add h₂
  | smul z X _ h => rw [smul_mul_assoc,mul_smul_comm,← smul_sub]; exact h.smul z

theorem Local.step {A H : JointOp d} (ha : Local A) (Δ : ℝ) (h : Local (H-base d Δ)) :
    Local (A*H-base d Δ*A) := by
  have e : A*H-base d Δ*A = A*(H-base d Δ) + (A*base d Δ-base d Δ*A) := by
    rw [mul_sub]
    abel
  rw [e]
  exact (ha.mul h).add (ha.bracket Δ)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Local.step
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.base_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.ring_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Simple.support
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end

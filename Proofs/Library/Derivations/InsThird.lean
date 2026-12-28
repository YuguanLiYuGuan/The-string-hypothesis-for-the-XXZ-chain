import AFRUCluster
import PauliGibbs
import AnnalsGibbs.ShiftPaper
import StringsIX.OppIXVarDecay

/-! Proposition 3.3, Step 2. Truncate the centred Pauli average on each
side by exactly floor(m/3) sites before applying the covariance bound. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
open AnnalsGibbs Matrix Finset Product
open Gibbs Gibbs.Bond Gibbs.Centered Clu
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d R m : ℕ} {r : Bool} {b z Δ C c B t : ℝ}

/-- A_I of the paper, normalized to mean one. -/
theorem pauli_mean (r : Bool) (hd : d ≤ n) (i : Site d n)
    {H : Product.State} (hh : IsSelfAdjoint (H n)) :
    insertion H r d n i = ((4:ℂ)^d)⁻¹ • ∑ p, insertTerm (H n) (Original.pauliInterval r n d i p) ∧
    mean (H n) (insertion H r d n i) = 1 := by
  constructor
  · rw [Gibbs.Bond.insertion_eq hh,Original.centred_pauli r hd i hh,sub_sub_cancel]
  · rw [Gibbs.Bond.insertion_eq hh,mean,Matrix.mul_sub,Matrix.mul_one,trace_sub,centred_mean hh,mean_one hh,sub_zero]

def Sep (K : Physical n) (C c : ℝ) : Prop :=
  ∀ p m : ℕ, p+m ≤ n → ∀ X Y : Physical n,
    Supp {i | i < p} X → Supp {i | p+m ≤ i} Y →
    ‖cov K X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-c*m) ∧
    ‖cov K Y X‖ ≤ C * ‖Y‖ * ‖X‖ * Real.exp (-c*m)

theorem short_support {i : Site d n} {X : Physical n} (h : LocalObservable r d R n i X) :
    Supp {p | p < start r i + d + (R+1)} X ∧
    Supp {p | start r i ≤ p + (R+1)} X := by
  have hs : Supp {p | start r i ≤ p+R+1 ∧ p ≤ start r i+d+R} X := by
    intro p hp a b
    by_cases hn : p < n
    · exact h.1 p (mem_range.mpr hn) (fun h' => hp (mem_filter.mp h').2) a b
    have he : E n p a b = 1 := by
      unfold E
      simp only [show ∀ k : Fin n, k.val ≠ p by intro k; omega,ite_false,tensor_one]
    rw [he]
    exact Commute.one_right _
  constructor <;> apply hs.mono <;> intro j hj <;> simp only [Set.mem_ofPred_eq] at * <;> omega

theorem short_pair {i j : Site d n} {K X Y : Physical n} (h : Sep K C c)
    (hx : LocalObservable r d R n i X) (hy : LocalObservable r d R n j Y) (hd : d ≤ n)
    (hg : start r i+d+3*(R+1) ≤ start r j ∨ start r j+d+3*(R+1) ≤ start r i) :
    ‖connected K X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-c*(R+1:ℕ)) := by
  obtain ⟨hl,hr⟩ := short_support hx
  obtain ⟨hl',hr'⟩ := short_support hy
  have hn (a : Site d n) : start r a ≤ n := by unfold start offset; split <;> omega
  change ‖cov K Xᴴ Y‖ ≤ _
  rw [← Matrix.l2_opNorm_conjTranspose X]
  rcases hg with hg | hg
  · refine (h (start r i+d+(R+1)) (R+1) (by have := hn j; omega) Xᴴ Y hl.star ?_).1
    apply hr'.mono
    intro q hq
    simp only [Set.mem_ofPred_eq] at *
    omega
  · refine (h (start r j+d+(R+1)) (R+1) (by have := hn i; omega) Y Xᴴ hl' ?_).2
    apply hr.star.mono
    intro q hq
    simp only [Set.mem_ofPred_eq] at *
    omega

/-- Error in the covariance of two approximants. Neither approximant
is assumed centred. The bound does not require a small truncation error. -/
theorem approximate {K X Y A D : Physical n} (hk : IsSelfAdjoint K)
    (hy : (state K * Y).trace = 0) (hb : 0 ≤ B)
    (ha : ‖A‖ ≤ B) (hy' : ‖Y‖ ≤ B)
    (hx : ‖X - A‖ ≤ t) (he : ‖Y - D‖ ≤ t) :
    ‖(state K * (Xᴴ * Y)).trace‖ ≤ ‖connected K A D‖ + t * (3 * B) := by
  have hmean : ‖(state K * D).trace‖ ≤ t := by
    have h := (norm_state_trace hk (Y - D)).trans he
    rw [Matrix.mul_sub, trace_sub, hy, zero_sub, norm_neg] at h
    exact h
  have hfirst : ‖(state K * Aᴴ).trace‖ ≤ B :=
    (norm_state_trace hk Aᴴ).trans ((Matrix.l2_opNorm_conjTranspose A).le.trans ha)
  have hprod := mul_le_mul hfirst hmean (norm_nonneg _) hb
  rw [← norm_mul] at hprod
  have herr := (norm_state_pair hk (X - A) Y).trans
    (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))
  have herr' := (norm_state_pair hk A (Y - D)).trans (mul_le_mul ha he (norm_nonneg _) hb)
  have hid : (state K * (Xᴴ * Y)).trace =
      connected K A D + (state K * Aᴴ).trace * (state K * D).trace +
      (state K * ((X - A)ᴴ * Y)).trace + (state K * (Aᴴ * (Y - D))).trace := by
    simp only [connected, sub_add_cancel, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl hprod)) herr)) herr').trans_eq ?_
  ring

#print axioms pauli_mean
#print axioms short_support
#print axioms short_pair
#print axioms approximate
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
end


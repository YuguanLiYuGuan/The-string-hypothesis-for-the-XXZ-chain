import AnnalsGibbs.GibbsWeight
import AnnalsGibbs.GibbsRefresh

/-! At a free cut, and on restoring boundary terms, the two relative
factors at time 1/2 are all that is needed for the operator comparison.
Both normalization factors are retained. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

variable {C : ℝ} {A B : Physical n}

theorem order_scale (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    (c:ℂ) • A ≤ (c:ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (real_nonneg hc)

theorem scale_order (hb : 0 ≤ B) {a b : ℝ} (h : a ≤ b) :
    (a:ℂ) • B ≤ (b:ℂ) • B := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact hb.posSemidef.smul (real_nonneg (sub_nonneg.mpr h))

theorem normalized_bound (hb : 0 ≤ B) (ha : 0 < A.trace.re) (ht : 0 < B.trace.re)
    (hu : A ≤ (C:ℂ) • B) (hl : B ≤ (C:ℂ) • A) :
    normalized A ≤ ((C^2 : ℝ):ℂ) • normalized B := by
  have hp := trace_mono hl
  rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hp
  have hc : 0 < C := pos_of_mul_pos_left (ht.trans_le hp) ha.le
  have hr : (A.trace.re)⁻¹ * C ≤ C^2 * (B.trace.re)⁻¹ := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ ha ht, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hc.le
  rw [normalized, normalized, ← Complex.ofReal_inv, ← Complex.ofReal_inv]
  refine (order_scale hu (inv_nonneg.mpr ha.le)).trans ?_
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact scale_order hb hr

def Relative (A B : Physical n) (C : ℝ) : Prop :=
  ∃ F G : Physical n, A = B * F ∧ B = A * G ∧ ‖F‖ ≤ C ∧ ‖G‖ ≤ C

theorem relative_bound {X Y : Physical n} (hx : A * Aᴴ = X) (hy : B * Bᴴ = Y)
    (hp : 0 < X.trace.re) (hq : 0 < Y.trace.re) (h : Relative A B C) :
    normalized X ≤ (((C^2)^2:ℝ):ℂ) • normalized Y ∧
    normalized Y ≤ (((C^2)^2:ℝ):ℂ) • normalized X := by
  obtain ⟨F,G,hf,hg,hf',hg'⟩ := h
  subst X Y
  have hu := factor_bound hf hf'
  have hl := factor_bound hg hg'
  exact ⟨normalized_bound (posSemidef_self_mul_conjTranspose B).nonneg hp hq hu hl,
    normalized_bound (posSemidef_self_mul_conjTranspose A).nonneg hq hp hl hu⟩

theorem join_normalized (r : Bool) (A : Physical n) (B : Physical d)
    (ha : 0 ≤ A) : normalized (join r A B) = join r (normalized A) (normalized B) := by
  have hi := (Complex.nonneg_iff.mp ha.posSemidef.trace_nonneg).2
  rw [normalized, trace_join, Complex.mul_re, ← hi, zero_mul, sub_zero, Complex.ofReal_mul,
    mul_inv]
  ext x y
  simp only [join, normalized, of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem cut_bound (r : Bool) {H : Physical (n+d)} {K : Physical n} {T : Physical d}
    (hh : IsSelfAdjoint H) (hk : IsSelfAdjoint K) (ht : IsSelfAdjoint T)
    (h : Relative (half H) (join r (half K) (half T)) C) :
    state H ≤ (((C^2)^2:ℝ):ℂ) • join r (state K) (state T) := by
  have hy : join r (half K) (half T) * (join r (half K) (half T))ᴴ =
      join r (NormedSpace.exp K) (NormedSpace.exp T) := by
    rw [join_adjoint, join_mul, half_sq hk, half_sq ht]
  have hp : 0 < (join r (NormedSpace.exp K) (NormedSpace.exp T)).trace.re := by
    rw [trace_join, Complex.mul_re,
      ← (Complex.nonneg_iff.mp hk.exp_nonneg.posSemidef.trace_nonneg).2, zero_mul, sub_zero]
    exact mul_pos (partition_pos hk) (partition_pos ht)
  have hu := (relative_bound (half_sq hh) hy (partition_pos hh) hp h).1
  rw [join_normalized _ _ _ hk.exp_nonneg] at hu
  exact hu

theorem relative_cut (r : Bool) (H : Physical (n+d)) (K : Physical n) (T : Physical d)
    (h : ‖join r (half (-K)) (half (-T)) * half H‖ ≤ C)
    (h' : ‖half (-H) * join r (half K) (half T)‖ ≤ C) :
    Relative (half H) (join r (half K) (half T)) C := by
  refine ⟨_,_,?_,?_,h,h'⟩
  · rw [← Matrix.mul_assoc, join_mul, half_inv, half_inv, join_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc, half_inv, Matrix.one_mul]

theorem relative_boundary (H K : Physical n)
    (h : ‖half (-K) * half H‖ ≤ C) (h' : ‖half (-H) * half K‖ ≤ C) :
    Relative (half H) (half K) C := by
  refine ⟨_,_,?_,?_,h,h'⟩ <;> rw [← Matrix.mul_assoc, half_inv, Matrix.one_mul]

variable {Z : Type} [TopologicalSpace Z] {H : Z → Product.State}

theorem free (hc : ∀ n, Continuous fun z => H z n) (hh : ∀ z n, IsSelfAdjoint (H z n))
    (hC : 0 < C)
    (hcut : ∀ z r n d, Relative (half (H z (n+d))) (join r (half (H z n)) (half (H z d))) C)
    (ht : ∀ z r d, 0 < d → Tendsto (fun n => traceNorm (difference (root (H z)) r d n))
      atTop (𝓝 0)) :
    Inversion.Reorder.Free (fun z => root (H z)) ((C^2)^2) := by
  refine free_of_traceNorm ?_ ?_ (by positivity) ?_ ht
  · intro n
    simp_rw [root_eq _ (hh _ _)]
    exact state_continuous (hc n) (fun z => hh z n)
  · intro z n
    rw [root_eq _ (hh _ _)]
    exact state_trace (hh z n)
  intro z r n d
  rw [root_eq _ (hh _ _), root_eq _ (hh _ _), root_eq _ (hh _ _)]
  exact cut_bound r (hh _ _) (hh _ _) (hh _ _) (hcut z r n d)

#print axioms order_scale
#print axioms scale_order
#print axioms normalized_bound
#print axioms relative_bound
#print axioms join_normalized
#print axioms cut_bound
#print axioms relative_cut
#print axioms relative_boundary
#print axioms free
end XXZ.AnnalsGibbs.Gibbs
end

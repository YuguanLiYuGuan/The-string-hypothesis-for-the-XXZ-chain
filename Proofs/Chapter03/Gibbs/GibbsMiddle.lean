import AnnalsGibbs.GibbsCut

/-! The average over matrix units on a fixed interval is the normalized
trace on that interval, with the identity reinserted. The exterior state
can be entangled. Mathlib4 v4.36.0 (Apache 2.0), Matrix.single_mul_mul_single
and CFC.sqrt_mul_sqrt_self. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

theorem join_mono (r : Bool) {A C : Physical n} {B D : Physical d}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hac : A ≤ C) (hbd : B ≤ D) :
    join r A B ≤ join r C D := by
  apply le_trans (b:=join r C B)
  · rw [← sub_nonneg]
    convert join_pos r (sub_nonneg.mpr hac) hb using 1
    ext i j
    simp [join, sub_mul]
  rw [← sub_nonneg]
  convert join_pos r (ha.trans hac) (sub_nonneg.mpr hbd) using 1
  ext i j
  simp [join, mul_sub]

theorem star_bound (A : Physical n) : Aᴴ * A ≤ (‖A‖^2 : ℝ) • (1 : Physical n) := by
  rw [← Matrix.star_eq_conjTranspose, ← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _),
    CStarRing.norm_star_mul_self, sq]

def unitBlock (r : Bool) (l d k : ℕ) (i j : Bits d) : Physical (l+d+k) :=
  join r (join r (1 : Physical l) (Matrix.single i j 1)) (1 : Physical k)

def replaceBlock (r : Bool) (l d k : ℕ) (X : Physical (l+d+k)) : Physical (l+d+k) :=
  ((2:ℂ)^d)⁻¹ • ∑ i, ∑ j, unitBlock r l d k i j * X * (unitBlock r l d k i j)ᴴ

theorem replace_pos (r : Bool) (l d k : ℕ) {X : Physical (l+d+k)} (hx : 0 ≤ X) :
    0 ≤ replaceBlock r l d k X := by
  have hh : 0 ≤ ∑ i, ∑ j, unitBlock r l d k i j * X * (unitBlock r l d k i j)ᴴ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      (hx.posSemidef.mul_mul_conjTranspose_same _).nonneg
  exact (hh.posSemidef.smul (a:=((2:ℂ)^d)⁻¹)
    (by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩)).nonneg

theorem dual_sum {I : Type} [Fintype I] (U : I → I → Physical n)
    (he : ∀ i j, (U i j)ᴴ = U j i) (X Y : Physical n) :
    ((∑ i, ∑ j, U i j * X * (U i j)ᴴ) * Y).trace =
      (X * ∑ i, ∑ j, U i j * Y * (U i j)ᴴ).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc (U j i * X), Matrix.mul_assoc, trace_mul_comm (U j i)]
  simp only [Matrix.mul_assoc]

theorem replace_dual (r : Bool) (l d k : ℕ) (X Y : Physical (l+d+k)) :
    (replaceBlock r l d k X * Y).trace = (X * replaceBlock r l d k Y).trace := by
  have he (i j : Bits d) : (unitBlock r l d k i j)ᴴ = unitBlock r l d k j i := by
    simp [unitBlock, join_adjoint]
  rw [replaceBlock, replaceBlock, smul_mul_assoc, mul_smul_comm, trace_smul,
    trace_smul, dual_sum _ he]

theorem replace_join (r : Bool) (A : Physical n) (B : Physical d) (D : Physical k) :
    replaceBlock r n d k (join r (join r A B) D) =
      (((2:ℂ)^d)⁻¹ * B.trace) • join r (join r A (1 : Physical d)) D := by
  have he (i j : Bits d) :
      unitBlock r n d k i j * join r (join r A B) D * (unitBlock r n d k i j)ᴴ =
        join r (join r A (Matrix.single i i (B j j))) D := by
    simp only [unitBlock, join_adjoint, join_mul, conjTranspose_one, conjTranspose_single,
      star_one, Matrix.single_mul_mul_single, one_mul, mul_one]
  simp only [replaceBlock, he]
  rw [← Matrix.sum_single_one (m:=Bits d) (α:=ℂ)]
  ext x y
  simp only [join, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    diag_apply, Finset.sum_mul, Finset.mul_sum, Matrix.single_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem outer (r : Bool) (A : Physical n) (D : Physical k) (d : ℕ) :
    join r (join r (Aᴴ * A) (1 : Physical d)) (Dᴴ * D) ≤
      (‖A‖^2 * ‖D‖^2 : ℝ) • (1 : Physical (n+d+k)) := by
  have ha := (posSemidef_conjTranspose_mul_self A).nonneg
  have hd := (posSemidef_conjTranspose_mul_self D).nonneg
  refine (join_mono r (join_pos r ha zero_le_one) hd
    (join_mono r ha zero_le_one (star_bound A) (le_refl (1 : Physical d))) (star_bound D)).trans_eq ?_
  rw [← join_one r (n+d) k, ← join_one r n d]
  ext x y
  simp only [join, of_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

def replaced (S : Product.State) : Replaced :=
  fun r l d k => CFC.sqrt (replaceBlock r l d k (S (l+d+k) * (S (l+d+k))ᴴ))

theorem replaced_eq (S : Product.State) (r : Bool) (l d k : ℕ) :
    replaced S r l d k * (replaced S r l d k)ᴴ =
      replaceBlock r l d k (S (l+d+k) * (S (l+d+k))ᴴ) := by
  rw [← Matrix.star_eq_conjTranspose (replaced S r l d k), replaced, (CFC.sqrt_nonneg _).star_eq]
  exact CFC.sqrt_mul_sqrt_self _
    (replace_pos _ _ _ _ (posSemidef_self_mul_conjTranspose _).nonneg)

theorem middle {S : Product.State} (hs : ∀ n, (S n * (S n)ᴴ).trace.re = 1) :
    Middle (replaced S) := by
  intro r l d k A B D
  let X := S (l+d+k) * (S (l+d+k))ᴴ
  let Y := join r (join r (Aᴴ * A) (1 : Physical d)) (Dᴴ * D)
  have h := trace_pos_mul (show 0 ≤ X from (posSemidef_self_mul_conjTranspose _).nonneg)
    (sub_nonneg.mpr (outer r A D d))
  have hx : X.trace.re = 1 := hs _
  have hy : (X * Y).trace.re ≤ ‖A‖^2 * ‖D‖^2 := by
    simp only [Matrix.mul_sub, mul_smul_comm, trace_sub, trace_smul,
      Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hx, mul_one, sub_nonneg] at h
    exact h
  have hb : ((2:ℂ)^d)⁻¹ * (Bᴴ * B).trace = (meanSq B : ℂ) := by
    have hi := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose B).trace_nonneg).2
    rw [trace_mul_comm, meanSq, square_trace, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, inv_mul_eq_div]
    congr 1
    exact Complex.ext rfl hi.symm
  have hn : 0 ≤ meanSq B :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [weighted_trace, replaced_eq, replace_dual, join_adjoint, join_adjoint, join_mul,
    join_mul, replace_join, hb, mul_smul_comm, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left hy hn).trans_eq (by ring)

#print axioms join_mono
#print axioms star_bound
#print axioms replace_pos
#print axioms dual_sum
#print axioms replace_dual
#print axioms replace_join
#print axioms outer
#print axioms replaced_eq
#print axioms middle
end XXZ.AnnalsGibbs.Gibbs
end

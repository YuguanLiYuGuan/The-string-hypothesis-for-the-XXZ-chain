import StringsIX.LinMap
import StringsIX.OpRatEdges

/-! Normalized entries on the scalar quotient and on the full auxiliary space.
The argument passes to zero only at a fixed spin and a fixed chain length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Complex Filter Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Inversion.Reorder.Fusion
open RatEnds (rowZ rowZ_scale rowZ_cont)
open Twisted.Linear (G G_scale G_zero G_inv_cont wordZ word_zero word_scale word_cont)
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {m n M N : ℕ} {z v : ℂ}

def pairZ (M N m : ℕ) (z v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M N) :
    Physical n := (G m z v ^ n)⁻¹ •
      (rowZ M z (v+I) σ i.1 j.1 * rowZ N z v σ i.2 j.2)
theorem pairZ_cont (m : ℕ) (hv : v.re ≠ 0) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M N) :
    ContinuousAt (fun z => pairZ M N m z v σ i j) 0 :=
  (G_inv_cont m n hv).smul (((rowZ_cont _ _ _ _ _).mul (rowZ_cont _ _ _ _ _)).continuousAt)
theorem pair_scale (m : ℕ) (hz : z ≠ 0) (v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex M N) :
    pairZ M N m z v σ i j = (Spin.scalar m (z*I) (z*v) ^ n)⁻¹ •
      (row M (z*I) (z*v+z*I) σ i.1 j.1 * row N (z*I) (z*v) σ i.2 j.2) := by
  rw [pairZ,rowZ_scale _ hz,rowZ_scale _ hz,mul_add,smul_mul_assoc,
    mul_smul_comm,smul_smul (z⁻¹ ^ n) (z⁻¹ ^ n),← mul_pow,G_scale _ hz,mul_pow,_root_.mul_inv_rev,
    ← smul_smul,inv_smul_smul₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hz)))]

def actZ (m : ℕ) (z v : ℂ) (x y : Bits n) (A : EndSpace m) :=
  (G m z v ^ n)⁻¹ • wordZ m z v x y A
theorem act_cont (hv : v.re ≠ 0) (x y : Bits n) (A : EndSpace m) :
    ContinuousAt (fun z => actZ m z v x y A) 0 :=
  (G_inv_cont m n hv).smul ((word_cont v x y (A:=fun _ => A) continuous_const).continuousAt)
theorem act_scale (hz : z ≠ 0) (v : ℂ) (x y : Bits n) (A : EndSpace m) :
    actZ m z v x y A = Product.action m (z*I) (z*v) x y A := by
  rw [actZ,word_scale hz,G_scale _ hz,mul_pow,_root_.mul_inv_rev,← smul_smul,
    inv_smul_smul₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hz)))]
  rfl
theorem act_zero (v : ℂ) (x y : Bits n) (A : EndSpace m) :
    actZ m 0 v x y A = action m I v x y A := by
  rw [actZ,G_zero,word_zero]; rfl

theorem on_quotient (hv : v.re ≠ 0) (σ : Equiv.Perm (Fin n)) (x y : Bits n)
    (A : EndSpace (M+1)) :
    (Matrix.of fun i j => pairZ M (M+2) (M+1) 0 v σ i j x y) *ᵥ mapZ (M+1) 0 A =
      mapZ (M+1) 0 (action (M+1) I v (words σ x) (words σ y) A) := by
  rw [←act_zero]
  let T (z : ℂ) := Matrix.of fun i j => pairZ M (M+2) (M+1) z v σ i j x y
  have hc : ContinuousAt T 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact element_at (pairZ_cont (M+1) hv σ i j) x y
  have ht : Continuous (fun b : (Matrix (Index M) (Index M) ℂ) × After (M+1) =>
      b.1 *ᵥ b.2) := continuous_fst.matrix_mulVec continuous_snd
  refine equal_near (ht.continuousAt.comp (hc.prodMk
    (mapZ_cont (A:=fun _ => A) continuousAt_const)))
    (mapZ_cont (act_cont hv (words σ x) (words σ y) A)) ?_
  filter_upwards [self_mem_nhdsWithin,regular_near (M+1)] with t ht hr
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  have hs : Spin.S (t*I) (t*v) (M+1) ≠ 0 := by
    apply sinh_off
    simp [hv,ne_of_gt (show 0 < t from ht)]
  have he : T t = Matrix.of fun i j => Product.entry M (t*I) (t*v) σ i j x y := by
    ext i j
    simp only [T,Matrix.of_apply,pair_scale _ hn,Product.entry]
  simp only [Function.comp_apply,he,mapZ_scale _ hn,act_scale hn,Matrix.mulVec_smul,
    Product.entry_quotient hr hs]

theorem on_full (hv : v.re ≠ 0) (σ : Equiv.Perm (Fin n)) (i j : DoubleIndex (M+1) (M+1)) :
    pairZ (M+1) (M+1) (M+1) 0 v σ i j =
      (wtZ (M+1) 0 i.2.rev.val / wtZ (M+1) 0 j.2.rev.val) •
        U M I v σ j.1 j.2.rev i.1 i.2.rev := by
  ext x y
  simp only [Matrix.smul_apply,U,Matrix.of_apply,←act_zero,smul_eq_mul]
  have hj : j.2.rev.val ≤ M+1 := by omega
  have hi : i.2.rev.val ≤ M+1 := by omega
  refine equal_near (element_at (pairZ_cont (M+1) hv σ i j) x y)
    (((wtZ_cont hi).div (wtZ_cont hj) (wtZ_ne (regular_at_zero _) hj)).mul
      (element_at (act_cont hv (words σ x) (words σ y)
        (Matrix.single j.1 j.2.rev 1)) i.1 i.2.rev)) ?_
  filter_upwards [self_mem_nhdsWithin,regular_near (M+1)] with t ht hr
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  simp only [Pi.mul_apply,Pi.div_apply]
  rw [pair_scale _ hn,wtZ_scale _ hn,wtZ_scale _ hn,act_scale hn,Matrix.smul_apply,
    paired,Inversion.Reorder.combined_unit hr]
  simp only [Product.action,Matrix.smul_apply,smul_eq_mul]
  ring

#print axioms on_full
#print axioms on_quotient
end XXZ.AnnalsGibbs.Product.Rational
end

import StringsIX.RatTransfer
import StringsIX.RatWord

/-! The two twists have product z^m on the scalar line. Its trace is
the identity after normalisation. The other diagonal entries are exactly
the quotient coordinates of DVIIIWord. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000

variable {m n M : ℕ} {z v : ℂ}

def G (m : ℕ) (z v : ℂ) := Limit.s z (v+(m+1:ℕ)*I) * Limit.s z v

theorem G_zero (m : ℕ) (v : ℂ) : G m 0 v = Product.Rational.scalar m I v := by
  rw [G,Limit.s_zero]
  rfl

theorem G_scale (m : ℕ) (hz : z ≠ 0) (v : ℂ) :
    G m z v = (z⁻¹*z⁻¹)*Spin.scalar m (z*I) (z*v) := by
  rw [G,Limit.s_ne hz,Limit.s_ne hz,Spin.scalar,Spin.S,
    show z * (v+(m+1:ℕ)*I) = z*v+(m+1:ℕ)*(z*I) by ring]
  ring

theorem G_inv_cont (m n : ℕ) (hv : v.re ≠ 0) :
    ContinuousAt (fun z => (G m z v ^ n)⁻¹) 0 := by
  have h : Product.Rational.Shifts I v := by
    intro j he
    exact hv (by simpa [Product.Rational.S] using congrArg Complex.re he)
  have hg : G m 0 v ≠ 0 := by rw [G_zero]; exact h.scalar_ne m
  have hc : Continuous fun z => G m z v := (s_cont _).mul (s_cont v)
  exact ((hc.pow n).continuousAt).inv₀ (pow_ne_zero _ hg)

def pMatrixZ (n m : ℕ) (z v : ℂ) (φ : ℝ) :=
  (Q.twist φ ^ m)⁻¹ • ((G m z v ^ n)⁻¹ •
    (transferZ n m z (v+I) φ * transferZ n m z v φ))

def pMatrix (n m : ℕ) (v : ℂ) (φ : ℝ) :=
  (Q.twist φ ^ m)⁻¹ • ((Product.Rational.scalar m I v ^ n)⁻¹ •
    (T n m (v+I) φ * T n m v φ))

theorem product_scale (n m : ℕ) (hz : z ≠ 0) (v : ℂ) (φ : ℝ) :
    pMatrixZ n m z v φ = Twisted.pMatrix n m (z*I) (z*v) φ := by
  rw [pMatrixZ,transfer_scale _ _ hz,transfer_scale _ _ hz,mul_add,smul_mul_assoc,
    mul_smul_comm,smul_smul (z⁻¹ ^ n) (z⁻¹ ^ n),← mul_pow,G_scale _ hz,
    mul_pow (z⁻¹*z⁻¹) (Spin.scalar m (z*I) (z*v)),_root_.mul_inv_rev,← smul_smul,
    inv_smul_smul₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hz)))]
  rfl

theorem quotient_scale (n m : ℕ) (hz : z ≠ 0) (v : ℂ) (i : Coord m) :
    (G m z v ^ n)⁻¹ • diagonalZ n m z v i =
      Product.ScalarQuotient.entry m (z*I) (z*v) (1 : Equiv.Perm (Fin n)) i i := by
  rw [G_scale _ hz,mul_pow,mul_inv,← smul_smul,diagonal_scale _ _ hz,
    inv_smul_smul₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hz)))]

theorem equal_near {f g : ℂ → Product.Physical n}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = g t) : f 0 = g 0 := by
  have hh : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact tendsto_nhds_unique (Tendsto.congr'
    (show (f ∘ (↑)) =ᶠ[𝓝[>] (0:ℝ)] (g ∘ (↑)) from h) (hf.tendsto.comp hh))
    (hg.tendsto.comp hh)

theorem product_cont (m : ℕ) (hv : v.re ≠ 0) (φ : ℝ) (n : ℕ) :
    ContinuousAt (fun z => pMatrixZ n m z v φ - 1) 0 := by
  have hc : Continuous fun _ : ℂ => (Q.twist φ ^ m)⁻¹ := continuous_const
  have ho : Continuous fun _ : ℂ => (1 : Product.Physical n) := continuous_const
  have hm : Continuous fun z => transferZ n m z (v+I) φ * transferZ n m z v φ :=
    (transfer_cont n m (v+I) φ).mul (transfer_cont n m v φ)
  unfold pMatrixZ
  exact (hc.continuousAt.smul ((G_inv_cont m n hv).smul hm.continuousAt)).sub ho.continuousAt

theorem quotient_cont (m : ℕ) (hv : v.re ≠ 0) (φ : ℝ) (n : ℕ) :
    ContinuousAt (fun z => ∑ i : Coord m, coeff φ m i •
      ((G m z v ^ n)⁻¹ • diagonalZ n m z v i)) 0 := by
    have hs (i : Coord m) (z : ℂ) :
        coeff φ m i • ((G m z v ^ n)⁻¹ • diagonalZ n m z v i) =
          (G m z v ^ n)⁻¹ • (coeff φ m i • diagonalZ n m z v i) := smul_comm _ _ _
    simp only [hs,← Finset.smul_sum]
    have hc : Continuous fun z => ∑ i : Coord m, coeff φ m i • diagonalZ n m z v i :=
      continuous_finsetSum _ fun i _ => (continuous_const (y:=coeff φ m i)).smul (diagonal_cont n m v i)
    exact (G_inv_cont m n hv).smul hc.continuousAt

theorem trace_error (m : ℕ) (hv : v.re ≠ 0) (φ : ℝ) (n : ℕ) :
    pMatrix n m v φ - 1 = ∑ i : Coord m, coeff φ m i •
      Product.Rational.entry m I v (1 : Equiv.Perm (Fin n)) i i := by
  have he := equal_near (product_cont m hv φ n) (quotient_cont m hv φ n) (by
    filter_upwards [Product.Rational.eventual_scale,Product.Rational.regular_near m]
      with t ht hr
    have hh : Product.ScalarQuotient.Interior m (t*I) := fun j hj hk => hr _ hj (by omega)
    have ht' : ((t:ℂ)*v).re ≠ 0 := by
      simpa using mul_ne_zero (ofReal_ne_zero.mp ht.1) hv
    have hg : Spin.scalar m (t*I) (t*v) ≠ 0 := by
      rw [Spin.scalar,Spin.S]
      refine mul_ne_zero (sinh_off ?_) (sinh_off ht')
      simpa using mul_ne_zero (ofReal_ne_zero.mp ht.1) hv
    simp only [product_scale _ _ ht.1,quotient_scale _ _ ht.1,Twisted.trace_error hh hg])
  simpa only [pMatrixZ,transfer_zero,G_zero,diagonal_zero,pMatrix] using he

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {r y : X → ℝ}

theorem operator_bound (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, |y t| < 1) (hne : ∀ t, r t ≠ 0) :
    ∃ C : ℝ, ∀ t n φ, ‖pMatrix n (M+1) (Product.Rational.pt (M+1) (r t) (y t)) φ‖ ≤ C := by
  obtain ⟨B,_,hb⟩ := Product.Rational.compact_operator (M:=M) hr hy h hne
  refine ⟨Fintype.card (Coord (M+1)) * B + 1, fun t n φ => ?_⟩
  have hv : (Product.Rational.pt (M+1) (r t) (y t)).re ≠ 0 := by
    simp [Product.Rational.pt,hne]
  rw [← sub_add_cancel (pMatrix _ _ _ _) 1,trace_error _ hv]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq (by simp))
  intro i _
  rw [norm_smul,norm_coeff,one_mul]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb t n 1 0 0 0 0 i i)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.product_scale
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.quotient_scale
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.trace_error
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.operator_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end

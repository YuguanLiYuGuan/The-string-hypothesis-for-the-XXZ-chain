import AnnalsGibbs.FuseVIIWidth
import AnnalsGibbs.NormScalarTwist
import AnnalsGibbs.EPerResultVII

/-! The two twists on the invariant line have product z^m.
The periodic error is a single trace on the quotient by the scalars. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

def weight (φ : ℝ) (m : ℕ) (i : Fin (m+1)) := Q.twist φ ^ i.val

def T (L m : ℕ) (η v : ℂ) (φ : ℝ) := tauWeight L m η v (weight φ m)

def pMatrix (L m : ℕ) (η v : ℂ) (φ : ℝ) :=
  (Q.twist φ ^ m)⁻¹ • (((Spin.scalar m η v)^L)⁻¹ • (T L m η (v+η) φ * T L m η v φ))

def coeff (φ : ℝ) (m : ℕ) (i : Coord m) :=
  (Q.twist φ ^ m)⁻¹ * (weight φ m i.val.1 * weight φ m i.val.2.rev)

theorem norm_twist (φ : ℝ) : ‖Q.twist φ‖ = 1 := by
  simp [Q.twist,Complex.norm_exp]

theorem norm_coeff (φ : ℝ) (m : ℕ) (i : Coord m) : ‖coeff φ m i‖ = 1 := by
  simp [coeff,weight,norm_pow,norm_twist]

theorem on_line (φ : ℝ) (m : ℕ) (i : Fin (m+1)) :
    weight φ m i * weight φ m i.rev = Q.twist φ ^ m := by
  rw [weight,weight,← pow_add,show i.val + i.rev.val = m by rw [Fin.val_rev]; omega]

variable {L m M : ℕ} {η v : ℂ} {φ : ℝ}

theorem trace_error (hp : Product.ScalarQuotient.Interior m η) (hg : Spin.scalar m η v ≠ 0)
    (φ : ℝ) (L : ℕ) :
    pMatrix L m η v φ - 1 = ∑ i : Coord m, coeff φ m i •
      entry m η v (1 : Equiv.Perm (Fin L)) i i := by
  have h := congrArg (fun A : Product.Physical L => (Q.twist φ ^ m)⁻¹ • A)
    (twisted_error hp v L (on_line φ m))
  have hn : Q.twist φ ≠ 0 := Complex.exp_ne_zero _
  simp only [smul_sub,smul_comm ((Spin.scalar m η v)^L)⁻¹ (Q.twist φ ^ m),
    inv_smul_smul₀ (pow_ne_zero L hg),inv_smul_smul₀ (pow_ne_zero m hn),Finset.smul_sum] at h
  simpa only [coeff,pMatrix,T,smul_smul] using h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {b : Bool} {α r y : X → ℝ}

theorem operator_bound (ha : Continuous α) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0) :
    ∃ C : ℝ, ∀ t L φ, ‖pMatrix L (M+1) (anisotropy (α t))
      (point (M+1) b (α t) (r t) (y t)) φ‖ ≤ C := by
  obtain ⟨B,_,hb⟩ := interior_compact ha hr hy h hne
  refine ⟨Fintype.card (Coord (M+1)) * B + 1, fun t L φ => ?_⟩
  have he := trace_error (Product.Recovery.interior_nonzero (h t).positive)
    (scalar_ne_point _ b _ (y t) (hne t)) φ L
  rw [← sub_add_cancel (pMatrix _ _ _ _ _) 1,he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq (by simp))
  intro i _
  rw [norm_smul,norm_coeff,one_mul]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb t L 1 0 0 0 0 i i)

#print axioms on_line
#print axioms norm_coeff
#print axioms trace_error
#print axioms operator_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end

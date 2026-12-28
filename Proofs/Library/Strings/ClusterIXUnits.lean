import StringsIX.ClusterIXTrace

/-! It suffices to insert a single matrix unit with equal particle
numbers at its two indices. The operators for the other units may be
set to zero. They never enter the spin-trace hypotheses. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E} {r : Bool} {a : ℕ}
open Bethe

def basis (x y : Bits d) : Physical d := Matrix.single x y 1

theorem basis_expansion (X : Physical d) :
    X = ∑ x, ∑ y, X x y • basis x y := by
  simpa only [basis,Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single X

theorem basis_insert (r : Bool) (p q : ℕ) (e : p+d+q=n) (X : Physical d) :
    (e ▸ insertAt r p q X : Physical n) =
      ∑ x, ∑ y, X x y • (e ▸ insertAt r p q (basis x y) : Physical n) := by
  subst n
  change insertHom r p d q X = _
  conv => lhs; rw [basis_expansion X]
  simp only [map_sum,map_smul]
  rfl

theorem attach_expansion (r : Bool) (i : Fin (n-k)) (X : Physical (k+1)) :
    attach r i X = ∑ x, ∑ y, X x y • attach r i (basis x y) :=
  basis_insert r _ _ (insert_length r i) X

theorem coefficient (X : Physical d) (x y : Bits d) : ‖X x y‖ ≤ ‖X‖ := by
  let u : EuclideanSpace ℂ (Bits d) := PiLp.single 2 y 1
  let v := (EuclideanSpace.equiv (Bits d) ℂ).symm (X *ᵥ u)
  have hv : ‖v‖ ≤ ‖X‖ * ‖u‖ := Matrix.l2_opNorm_mulVec X u
  have hu : ‖u‖ = 1 := by simp [u]
  have he : v x = X x y := by
    change (X *ᵥ Pi.single y 1) x = X x y
    rw [mulVec_single_one,col_apply]
  rw [←he]
  exact (PiLp.norm_apply_le v x).trans (hv.trans_eq (by rw [hu,mul_one]))

def assemble (Q : Bits d → Bits d → E →L[ℂ] E) (X : Physical d) : E →L[ℂ] E :=
  ∑ x, ∑ y, X x y • Q x y

theorem assemble_le (hD : 0 ≤ D) {Q : Bits d → Bits d → E →L[ℂ] E}
    (hQ : ∀ x y, numberDown x = numberDown y → ‖Q x y‖ ≤ D^(d+1))
    {X : Physical d} (hX : Preserves X) :
    ‖assemble Q X‖ ≤ (4*D)^(d+1)*‖X‖ := by
  have hs : ∀ x y, ‖X x y • Q x y‖ ≤ D^(d+1)*‖X‖ := by
    intro x y
    by_cases hxy : X x y = 0
    · rw [hxy,zero_smul,norm_zero]
      positivity
    rw [norm_smul,mul_comm]
    exact mul_le_mul (hQ x y (hX x y hxy)) (coefficient X x y) (norm_nonneg _) (by positivity)
  have ht : ‖assemble Q X‖ ≤ ∑ _x : Bits d, ∑ _y : Bits d, D^(d+1)*‖X‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum fun y _ => hs x y))
  refine ht.trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Bits d) = 2^d by simp [Bits],
    Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2 = 4 by norm_num,← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (Nat.le_succ d)) (by positivity)) (norm_nonneg _)

theorem tr_one (H : Product.State) (r : Bool) (i : Fin (n-k)) (X : Physical (k+1)) :
    tr H (attach r i X) = ∑ x, ∑ y, X x y * tr H (attach r i (basis x y)) := by
  rw [attach_expansion r i X]
  simp only [tr,Finset.mul_sum,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem tr_two (H : Product.State) (r : Bool) (i : Fin (n-k)) (j : Fin (n-a))
    (X : Physical (k+1)) (Y : Physical (a+1)) :
    tr H (attach r i X * attach r j Y) =
      ∑ u, ∑ v, Y u v * (∑ x, ∑ y, X x y * tr H (attach r i (basis x y) *
        attach r j (basis u v))) := by
  rw [attach_expansion r i X,attach_expansion r j Y]
  simp only [tr,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem single_expand (F : Transfer E) (p q : ℕ) (Q : Bits d → Bits d → E →L[ℂ] E)
    (X : Physical d) :
    single F p q (assemble Q X) = ∑ x, ∑ y, X x y * single F p q (Q x y) := by
  simp only [single,assemble,_root_.sum_apply,_root_.smul_apply,
    map_sum,map_smul,smul_eq_mul]

theorem double_expand (F : Transfer E) (p m q : ℕ) (Q : Bits d → Bits d → E →L[ℂ] E)
    (U : Bits e → Bits e → E →L[ℂ] E) (X : Physical d) (Y : Physical e) :
    double F p m q (assemble Q X) (assemble U Y) =
      ∑ u, ∑ v, Y u v * (∑ x, ∑ y, X x y * double F p m q (Q x y) (U u v)) := by
  simp only [double,assemble,_root_.sum_apply,_root_.smul_apply,
    map_sum,map_smul,smul_eq_mul]

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.basis_expansion
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.basis_insert
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.attach_expansion
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.coefficient
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.assemble_le
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.tr_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.tr_two
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.single_expand
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.double_expand
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end

import AnnalsGibbs.DVIIIResultLin
import AnnalsGibbs.Reorder

/-! The rational exchange matrix with arbitrary auxiliary dimensions.
Extend DVIIIRatLimit from equal dimensions. The partial transpose is
shown invertible at zero by transposing before restriction. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Linear
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange
open Product.Rational (scaledL scaledL_ne scaledL_zero scaledL_cont)
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1150000
variable {M N n : ℕ} {z v w r : ℂ}

def large (M N : ℕ) (z r : ℂ) : Whole M N :=
  ordered (fun i => scaledL M z (descending I r i)) (List.ofFn id).reverse

def restricted (M N : ℕ) (z r : ℂ) : PairMatrix M N :=
  Matrix.of fun q p => (large M N z r *ᵥ embed (Pi.single p 1)) (q.1,representative q.2)

variable {X : Type} [TopologicalSpace X] {a b : X → ℂ}

theorem ordered_cont {A : X → Fin N → Local M} (h : ∀ i, Continuous fun t => A t i)
    (l : List (Fin N)) : Continuous fun t => ordered (A t) l := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [ordered]
    refine Continuous.mul ?_ ih
    apply continuous_matrix
    intro q u
    simp only [atBit,Matrix.of_apply]
    apply continuous_finsetSum
    intro p _
    split
    · exact (h i).matrix_elem _ _
    · exact continuous_const

theorem restricted_cont (M N : ℕ)
    (h : ∀ i : Fin N, Continuous fun t => scaledL M (a t) (descending I (b t) i)) :
    Continuous fun t => restricted M N (a t) (b t) := by
  have hc : Continuous fun t => large M N (a t) (b t) :=
    ordered_cont (A:=fun t i => scaledL M (a t) (descending I (b t) i)) h _
  apply continuous_matrix
  intro q p
  simp only [restricted,Matrix.of_apply,Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun _ _ => (hc.matrix_elem _ _).mul continuous_const

theorem scale_cont (M N : ℕ) (r : ℂ) :
    Continuous fun z => restricted M N z r :=
  restricted_cont M N (a:=id) (b:=fun _ => r) (fun _ => scaledL_cont M _)

theorem spectral_cont (M N : ℕ) (hb : Continuous b) :
    Continuous fun t => restricted M N 0 (b t) := by
  apply restricted_cont M N (a:=fun _ => 0) (b:=b)
  intro i
  apply continuous_matrix
  intro q p
  simp only [scaledL_zero,Product.Rational.L,Product.Rational.S,Matrix.of_apply,descending]
  fun_prop

theorem ordered_scale (M : ℕ) (l : List (Fin N)) (hz : z ≠ 0) (r : ℂ) :
    ordered (fun i => scaledL M z (descending I r i)) l =
      (z⁻¹ ^ l.length) • ordered (fun i => Spin.L M (z*I) (descending (z*I) (z*r) i)) l := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    have he : z * descending I r i = descending (z*I) (z*r) i := by unfold descending; ring
    have hf (A : Local M) : atBit i (z⁻¹ • A) = z⁻¹ • atBit i A := by
      ext p q
      simp [atBit,mul_ite,Finset.mul_sum]
    rw [ordered,ordered,scaledL_ne M hz,he,hf,ih,smul_mul_assoc,mul_smul_comm,
      smul_smul,List.length_cons,pow_succ']

theorem scales (M N : ℕ) (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (r : ℂ) (F : Pairs M N) :
    large M N z r *ᵥ embed F = embed ((z⁻¹ ^ N • matrix M N (z*I) (z*r)) *ᵥ F) := by
  rw [large,ordered_scale _ _ hz,List.length_reverse,List.length_ofFn,Matrix.smul_mulVec,
    restricts M N he (z*r) F,Matrix.smul_mulVec]
  rfl

theorem restricted_ne (M N : ℕ) (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (r : ℂ) :
    restricted M N z r = z⁻¹ ^ N • matrix M N (z*I) (z*r) := by
  ext q p
  rw [restricted,Matrix.of_apply,scales M N hz he,mulVec_single_one]
  simp [embed]

theorem restricted_zero (M N : ℕ) (r : ℂ) : Restricts (large M N 0 r) (restricted M N 0 r) := by
  have hc : Continuous fun z => large M N z r :=
    ordered_cont (A:=fun z i => scaledL M z (descending I r i)) (fun _ => scaledL_cont M _) _
  intro F
  funext q
  apply Product.Rational.at_zero (f:=fun z => (large M N z r *ᵥ embed F) q)
    (g:=fun z => embed (restricted M N z r *ᵥ F) q)
  · exact continuous_finsetSum _ fun _ _ => (hc.matrix_elem _ _).mul continuous_const
  · exact continuous_finsetSum _ fun _ _ => ((scale_cont M N r).matrix_elem _ _).mul continuous_const
  filter_upwards [Product.Rational.eventual_scale] with y hy
  rw [restricted_ne M N hy.1 hy.2]
  exact congrFun (scales M N hy.1 hy.2 r F) q

theorem spin_cross (v : ℂ) (q r : Spin.State M) :
    transposeSpin (Product.Rational.L M I v) q r =
      Spin.sign q.2 * Product.Rational.L M I (-v-M*I) (Spin.flip M q) (Spin.flip M r) *
        Spin.sign (!r.2) := by
  obtain ⟨⟨k,hk⟩,b⟩ := q
  obtain ⟨⟨l,hl⟩,c⟩ := r
  have he₁ : Product.Rational.S I (-v-M*I) k = -Product.Rational.S I v (M-k) := by
    rw [Product.Rational.S,Product.Rational.S,Nat.cast_sub (by omega : k ≤ M)]
    ring
  have he₂ : Product.Rational.S I (-v-M*I) (M-k) = -Product.Rational.S I v k := by
    rw [Product.Rational.S,Product.Rational.S,Nat.cast_sub (by omega : k ≤ M)]
    ring
  cases b <;> cases c <;>
    simp [transposeSpin,Product.Rational.L,Spin.sign,Spin.flip,depth,opposite,
      show M-(M-k)=k by omega,he₁,he₂] <;> split <;> simp

theorem transpose_action (v : ℂ) (f : Spin.State M → ℂ) :
    transposeSpin (Product.Rational.L M I v) *ᵥ f =
      swing (Product.Rational.L M I (-v-M*I) *ᵥ swing f) := by
  funext q
  simp only [swing,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Fintype.sum_equiv (Spin.flip M) _ _ ?_
  intro r
  rw [spin_cross]
  simp only [Spin.flip,Equiv.coe_fn_mk,Bool.not_not,Prod.mk.eta]
  ring

theorem spin_unit (M : ℕ) (hv : v.re ≠ 0) :
    IsUnit (transposeSpin (Product.Rational.L M I v)) := by
  have hu : IsUnit (Product.Rational.L M I (-v-M*I)) := by
    apply Product.Rational.L_unit <;> intro he <;>
      apply hv <;> simpa [Product.Rational.S] using congrArg Complex.re he
  have hs : Function.Injective (swing (M:=M)) := by
    intro f g h
    have hh := congrArg swing h
    rwa [swing_sq,swing_sq,neg_inj] at hh
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  rw [transpose_action,transpose_action] at h
  exact hs (Matrix.mulVec_injective_iff_isUnit.mpr hu (hs h))

theorem trans_unit (M N : ℕ) (hr : r.re ≠ 0) :
    IsUnit (transposeA (restricted M N 0 r)) := by
  apply (restricted_zero M N r).transpose.unit
  apply ordered_transpose_unit
  · intro i
    rw [scaledL_zero]
    exact spin_unit M (by simp [descending,hr])
  exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.restricted_ne
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.restricted_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.spectral_cont
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.spin_unit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.trans_unit
end XXZ.AnnalsGibbs.Inversion.Reorder.Linear
end

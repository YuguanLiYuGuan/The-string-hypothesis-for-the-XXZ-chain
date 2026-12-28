import ReadRLL

/-! Annals, Lemma 2.5 (i), (iii). Use the restriction of the descending product
also at spin zero. The two unit statements only require the integer translates
of the spectral parameter to avoid the zero set of the weight. -/
noncomputable section
namespace XXZ.Reading.AFE
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open XXZ.Reading.RLL
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w r : ℂ} {φ : ℂ → ℂ}

open AnnalsGibbs.Q.Generic.ABA.Limit (s_ne s_I)

theorem inversion (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M : ℕ) (η v : ℂ) :
    localL φ M η (reflected M η v) * localL φ M η v =
      (-(φ (v + M*η) * φ (v-η))) • (1 : Local M) := by
  rcases hφ with rfl|rfl|rfl
  · exact Spin.L_inverse M η v
  · rw [← s_I, scale_local M I_ne_zero, scale_local M I_ne_zero,
      show I * reflected M η v = reflected M (I*η) (I*v) by unfold reflected; ring,
      smul_mul_assoc, mul_smul_comm, Spin.L_inverse, smul_smul, smul_smul,
      s_ne I_ne_zero, s_ne I_ne_zero]
    unfold Spin.S
    rw [mul_add I v, mul_sub I v, show I * (M*η) = M*(I*η) by ring]
    congr 1
    ring
  · exact AnnalsGibbs.Product.Rational.L_inverse M η v

theorem odd_weight (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (v : ℂ) :
    φ (-v) = -φ v := by
  rcases hφ with rfl|rfl|rfl <;> simp

theorem local_unit (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M : ℕ)
    (h : ∀ k : ℤ, φ (v+k*η) ≠ 0) : IsUnit (localL φ M η v) := by
  have h₁ : φ (v+M*η) ≠ 0 := by simpa using h M
  have h₂ : φ (v-η) ≠ 0 := by simpa [sub_eq_add_neg] using h (-1)
  apply isUnit_of_mul_isUnit_right (x:=localL φ M η (reflected M η v))
  rw [inversion hφ]
  let z := -(φ (v+M*η)*φ (v-η))
  have hz : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h₁ h₂)
  exact ⟨⟨z • 1,z⁻¹ • 1,by rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ hz,one_smul],
    by rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ hz,one_smul]⟩,rfl⟩

theorem spin_cross (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (η v : ℂ) (q r : State M) :
    transposeSpin (localL φ M η v) q r =
      sign q.2 * localL φ M η (-v-M*η) (Spin.flip M q) (Spin.flip M r) * sign (!r.2) := by
  obtain ⟨⟨k,hk⟩,b⟩ := q
  obtain ⟨⟨l,hl⟩,c⟩ := r
  have he₁ : φ (-v-M*η+k*η) = -φ (v+((M-k:ℕ):ℂ)*η) := by
    rw [Nat.cast_sub (by omega : k ≤ M),← odd_weight hφ]; congr 1; ring
  have he₂ : φ (-v-M*η+((M-k:ℕ):ℂ)*η) = -φ (v+k*η) := by
    rw [Nat.cast_sub (by omega : k ≤ M),← odd_weight hφ]; congr 1; ring
  cases b <;> cases c <;>
    simp [transposeSpin,localL,sign,Spin.flip,depth,opposite,show M-(M-k)=k by omega,he₁,he₂] <;>
    split <;> simp

theorem transpose_action (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (η v : ℂ)
    (f : State M → ℂ) :
    transposeSpin (localL φ M η v) *ᵥ f = swing (localL φ M η (-v-M*η) *ᵥ swing f) := by
  funext q
  simp only [swing,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Fintype.sum_equiv (Spin.flip M) _ _ ?_
  intro r
  rw [spin_cross hφ]
  simp only [Spin.flip,Equiv.coe_fn_mk,Bool.not_not,Prod.mk.eta]
  ring

theorem local_transpose_unit (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M : ℕ)
    (h : ∀ k : ℤ, φ (v+k*η) ≠ 0) : IsUnit (transposeSpin (localL φ M η v)) := by
  have hu : IsUnit (localL φ M η (-v-M*η)) := by
    apply local_unit hφ
    intro k
    rw [show -v-M*η+k*η = -(v+((M-k:ℤ):ℂ)*η) by push_cast; ring, odd_weight hφ]
    exact neg_ne_zero.mpr (h _)
  have hs : Function.Injective (swing (M:=M)) := by
    intro f g e
    have hh := congrArg swing e
    rwa [swing_sq,swing_sq,neg_inj] at hh
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g he
  rw [transpose_action hφ,transpose_action hφ] at he
  exact hs (Matrix.mulVec_injective_iff_isUnit.mpr hu (hs he))

def exchangeMatrix (φ : ℂ → ℂ) (M N : ℕ) (η r : ℂ) : PairMatrix M N :=
  entries (fullProduct φ M N η r)

theorem restricts (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η r : ℂ) :
    Restricts (fullProduct φ M N η r) (exchangeMatrix φ M N η r) := by
  simpa only [exchangeMatrix, sub_zero] using (three_weights hφ M N η r 0).1

theorem rll (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η v w : ℂ) :
    liftR (exchangeMatrix φ M N η (v-w)) * liftA N (localL φ M η v) * liftB M (localL φ N η w) =
      liftB M (localL φ N η w) * liftA N (localL φ M η v) *
        liftR (exchangeMatrix φ M N η (v-w)) :=
  (three_weights hφ M N η v w).2

theorem descending_ne (h : ∀ k : ℤ, φ (r+k*η) ≠ 0) (i : Fin N) (k : ℤ) :
    φ (descending η r i + k*η) ≠ 0 := by
  rw [show descending η r i + k*η = r+((k-i.val:ℤ):ℂ)*η by
        unfold descending; push_cast; ring]
  exact h _

theorem matrix_unit (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ)
    (h : ∀ k : ℤ, φ (r+k*η) ≠ 0) : IsUnit (exchangeMatrix φ M N η r) := by
  apply (restricts hφ M N η r).unit
  exact ordered_unit (fun i => local_unit hφ M (descending_ne h i)) _

theorem transpose_unit (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ)
    (h : ∀ k : ℤ, φ (r+k*η) ≠ 0) : IsUnit (transposeA (exchangeMatrix φ M N η r)) := by
  apply (restricts hφ M N η r).transpose.unit
  apply ordered_transpose_unit
  · intro i
    exact local_transpose_unit hφ M (descending_ne h i)
  exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)

#print axioms inversion
#print axioms restricts
#print axioms rll
#print axioms matrix_unit
#print axioms transpose_unit
end XXZ.Reading.AFE
end

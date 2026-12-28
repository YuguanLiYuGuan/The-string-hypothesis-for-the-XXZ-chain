import StringsIX.RatBulkInsert
import AnnalsGibbs.NormScalarDual

/-! Recover the λ-dependent product of the two L operators in the original
auxiliary tensor product by the same pack map as at λ = 0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}
open Product.ScalarQuotient

def shifted (M : ℕ) (η v t : ℂ) (G : Pairs M M) (a b : Bool) : Pairs M M := fun q =>
  ∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η+t/4) (q.1,a) (k,c) *
    ∑ l : Fin (M+1), L M η (v-t/4) (q.2,c) (l,b) * G (k,l)

theorem shifted_zero (M : ℕ) (η v : ℂ) : shifted M η v 0 = coupled M M η v := by
  funext F a b q
  simp [shifted,coupled]

theorem second (hp : Interior M η) (v : ℂ) (c b : Bool) (k j : Fin (M+1)) :
    (∑ l : Fin (M+1), L M η v (j,c) (l,b) *
      ((1 : EndSpace M) k l.rev * wt M η l.rev.val)) =
        -L M η (-v-M*η) (k,c) (j.rev,b) * wt M η j.rev.val := by
  have h := L_dual_interior hp v j k.rev c b
  simp only [Fin.rev_rev] at h
  rw [← Equiv.sum_comp (Fin.revPerm (n:=M+1))]
  simp [Matrix.one_apply]
  simpa [Fin.val_rev,mul_comm] using h

theorem kernel_pack (hp : Interior M η) (v t : ℂ) (a b : Bool) :
    (scalar M η v)⁻¹ • shifted M η v t (pack M η 1) a b =
      pack M η (part (kernel M η v t) a b) := by
  funext q
  obtain ⟨i,j⟩ := q
  change (scalar M η v)⁻¹ * (∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η+t/4) (i,a) (k,c) *
    ∑ l : Fin (M+1), L M η (v-t/4) (j,c) (l,b) * ((1 : EndSpace M) k l.rev * wt M η l.rev.val)) =
      kernel M η v t (i,a) (j.rev,b) * wt M η j.rev.val
  simp only [second hp,show v+η+t/4 = v+t/4+η by ring]
  rw [kernel,Matrix.smul_apply,smul_eq_mul,mul_assoc,Matrix.mul_apply,
    Fintype.sum_prod_type,Finset.sum_comm (f:=fun k c =>
      L M η (v+t/4+η) (i,a) (k,c) * (-L M η (-(v-t/4)-M*η)) (k,c) (j.rev,b))]
  simp only [Matrix.neg_apply,Finset.sum_mul,mul_assoc]

theorem pack_injective (hp : Interior M η) : Function.Injective (pack M η) := by
  intro A B h
  ext i j
  have ht := congrFun h (i,j.rev)
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev] at ht
  exact mul_right_cancel₀ (wt_ne_interior hp (show j.val≤M by omega)) ht

theorem insertion_pack (hp : Interior M η) (v : ℂ) (a b : Bool) (q : Fin (M+1) × Fin (M+1)) :
    deriv (fun t => (scalar M η v)⁻¹ * shifted M η v t (pack M η 1) a b q) 0 =
      pack M η (part (insertion M η v) a b) q := by
  have h (t : ℂ) : (scalar M η v)⁻¹ * shifted M η v t (pack M η 1) a b q =
      kernel M η v t (q.1,a) (q.2.rev,b) * wt M η q.2.rev.val :=
    congrFun (kernel_pack hp v t a b) q
  simp only [h,deriv_mul_const_field]
  rfl

#print axioms XXZ.AnnalsGibbs.BulkTrace.shifted_zero
#print axioms XXZ.AnnalsGibbs.BulkTrace.kernel_pack
#print axioms XXZ.AnnalsGibbs.BulkTrace.pack_injective
#print axioms XXZ.AnnalsGibbs.BulkTrace.insertion_pack
end XXZ.AnnalsGibbs.BulkTrace
end

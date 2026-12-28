import AFGTrace
import AFGBoundary

/-! The scalar matrices at m = 0 without restrictions on the spectral point. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Step61.Site.Fusion.Spin.Pass (Bits)
open Finset
variable {t a b : ℝ} {M L : ℕ} {q : Fin (M+1) → ℂ} {τ s c v : ℂ → ℂ}
  {e : Lim.Ends} {x : State L} {z : ℂ}

open Step61.Site.Fusion.Spin.Pass (words)
open Step61.Site.Fusion.Spin (depth depth_le)

private theorem single_zero (hs : s 0 = 0) (η v : ℂ) (L : ℕ) (x y : Bits L) :
    singleF s 0 η v x y 0 0 = s v ^ L * (if x = y then 1 else 0) := by
  induction L with
  | zero =>
    have h : x = y := Subsingleton.elim _ _
    simp [singleF,h]
  | succ n ih =>
    rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,singleF_cons,Matrix.mul_apply,
      Fin.sum_univ_one,ih]
    have hd : depth (M:=0) (0,x 0) = 0 := Nat.eq_zero_of_le_zero (depth_le _)
    have he : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨h₁,h₂⟩
        rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,h₁,h₂]
    simp only [blockF,locF,Matrix.of_apply,hd,tsub_zero,Nat.cast_zero,zero_mul,add_zero,hs,
      Prod.mk.injEq,true_and,Fin.cons_self_tail,he,pow_succ]
    by_cases h₁ : x 0 = y 0 <;> by_cases h₂ : Fin.tail x = Fin.tail y <;> simp [h₁,h₂]

theorem row_zero (hs : s 0 = 0) (η v : ℂ) (σ : Equiv.Perm (Fin L)) :
    rowF s 0 η v σ 0 0 = s v ^ L • (1 : Product.Physical L) := by
  ext x y
  rw [rowF_entry,single_zero hs,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  simp

theorem periodic_zero (hs : s 0 = 0) (c : ℂ → ℂ) (η : ℂ) (θ : ℝ) (L : ℕ) (i : ℤ) (w : ℂ) :
    (Q.twist θ)^(-i-(0:ℤ)) • traceF s 0 η θ L (u η i w) =
      edge (.per (Q.twist θ) (Bridge.twist_ne θ)) s c η L i w • (1 : Product.Physical L) := by
  rw [sub_zero,traceF,Fin.sum_univ_one,row_zero hs,edge_per]
  simp [Inversion.Reorder.Fusion.Twisted.weight,smul_smul]

theorem open_zero (hs : s 0 = 0) (c : ℂ → ℂ) (η : ℂ) (a b : ℝ) (L : ℕ) (i : ℤ) (w : ℂ) :
    factor (.op a b) s c η i w •
      openF s 0 η L (u η i w) (boundary s c η a b 0 (u η i w)) =
      edge (.op a b) s c η L i w • (1 : Product.Physical L) := by
  rw [openF,Fin.sum_univ_one,Fin.sum_univ_one,row_zero hs,row_zero hs,
    smul_mul_smul_comm,one_mul,smul_smul,smul_smul,edge_op]
  refine congrArg (fun x : ℂ => x • (1 : Product.Physical L)) ?_
  simp [boundary,Kplus,Kminus,show 2*L = L+L by omega,pow_add]
  ring

#print axioms periodic_zero
#print axioms open_zero
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end

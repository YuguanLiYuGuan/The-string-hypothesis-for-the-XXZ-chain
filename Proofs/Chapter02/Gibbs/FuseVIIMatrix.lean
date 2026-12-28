import AnnalsGibbs.FuseVIIEdges

/-! The two diagonal boundary matrices act on the outer and inner
auxiliary indices, respectively. Translation to uᵢ retains rᵢ. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Finset Complex Matrix Q.Generic Q.Generic.ABA.Open
set_option maxHeartbeats 1300000
variable (e : Ends)

def outer (v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.b e.plus (-e.u v (i+(m-l))) / e.b e.plus (e.u v (i+l+1))

def inner (v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.b e.minus (-e.u v (i+l)) / e.b e.minus (e.u v (i+(m-1-l)))

def prefactor (v : ℂ) (i m : ℕ) :=
  e.r v i * sinh (2*e.u v i + m*e.η) *
    (∏ l ∈ range m, e.b e.minus (e.u v (i+l)) * e.b e.plus (e.u v (i+l+1))) /
    ∏ l ∈ range (m+1), e.B (-e.u v (i+l))

def weight (v : ℂ) (i m : ℕ) : Weight m :=
  fun k l => e.prefactor v i m * e.outer v i m k.val * e.inner v i m l.val

def fused (L : ℕ) (v : ℂ) (i m : ℕ) :=
  transfer L e.η (e.u v i) (e.weight v i m)

def basic (L : ℕ) (v : ℂ) :=
  spinMatrix (tau (List.finRange L) e.η 0 (ratio e.α e.plus) (ratio e.α e.minus) v)

def spec (L : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  value (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v)

/-- Ordinary levels and the last level use the same scalar h₀h_D. -/
def data (M N D : ℕ) (v : ℂ) : Data M N :=
  ⟨e.η,v,Step61.Site.Fusion.Spin.scalar (D-1) e.η v,
   (e.coeff v 0 * e.coeff v D)⁻¹,e.weight v 1 M,e.weight v 0 N⟩

theorem product (M N D L : ℕ) (v : ℂ) :
    e.edge L v 0 * e.edge L v (D+1) =
      (e.data M N (D+1) v).c⁻¹ * ((e.data M N (D+1) v).g^L)^2 := by
  simp only [data,edge,e.u_zero,inv_inv,Nat.add_sub_cancel]
  exact edge_product D L e.η v _ _

/-- The matrix recursion after dividing out the scalar normalization.
It makes no reference to eigenvectors, eigenvalues, Q or finite sums. -/
def Step (L : ℕ) (v : ℂ) (i m : ℕ) : Prop :=
  e.lower L v (i+m+1) • e.fused L v i (m+2) =
    e.basic L (e.u v (i+m+1)) * e.fused L v i (m+1) -
      e.upper L v (i+m+1) • e.fused L v i m

def Initial (L : ℕ) (v : ℂ) (i : ℕ) : Prop :=
  e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) ∧
    e.lower L v i • e.fused L v i 1 = e.edge L v i • e.basic L (e.u v i)

def Eigen (L : ℕ) (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ u, e.basic L u *ᵥ x.ofLp = τ u • x.ofLp

variable {L : ℕ} {x : State L} {τ : ℂ → ℂ} {v : ℂ}

theorem basic_eigen (hx : e.Eigen L x τ) (v : ℂ) : op (e.basic L v) x = τ v • x :=
  WithLp.ofLp_injective 2 (hx v)

theorem fused_eigen (hv : v.re ≠ 0) (hx : e.Eigen L x τ) (i m : ℕ)
    (hi : e.Initial L v i) (hs : ∀ j, j+2 ≤ m → e.Step L v i j) :
    op (e.fused L v i m) x = e.spec L τ v i (m+1) • x := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [hi.1,value_one]
    simp only [op,map_smul,map_one,smul_apply]
    rfl
  | one =>
    have hn := e.lower_ne hv L i
    apply smul_right_injective _ hn
    dsimp only
    rw [← smul_apply,show e.lower L v i • op (e.fused L v i 1) =
      e.edge L v i • op (e.basic L (e.u v i)) by simp only [op,← map_smul,hi.2],
      smul_apply,e.basic_eigen hx,value_step,value_one,value_zero,Nat.add_zero,Function.comp_apply,
      mul_zero,sub_zero,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_comm]
  | more m ih ih' =>
    have hn := e.lower_ne hv L (i+m+1)
    have he := hs m le_rfl
    unfold Step at he
    have h : e.lower L v (i+m+1) • op (e.fused L v i (m+2)) =
        op (e.basic L (e.u v (i+m+1))) * op (e.fused L v i (m+1)) -
          e.upper L v (i+m+1) • op (e.fused L v i m) := by
      simp only [op,← map_smul,he,map_sub,map_mul]
    apply smul_right_injective _ hn
    dsimp only
    rw [value_step,← smul_apply,h,_root_.sub_apply,mul_apply_eq_comp,
      smul_apply,ih' (fun j hj => hs j (by omega)),ih (fun j hj => hs j (by omega)),
      map_smul,e.basic_eigen hx,smul_smul,smul_smul,← sub_smul,
      Function.comp_apply,← Nat.add_assoc,smul_smul,mul_div_cancel₀ _ hn,mul_comm]

#print axioms product
#print axioms basic_eigen
#print axioms fused_eigen
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end

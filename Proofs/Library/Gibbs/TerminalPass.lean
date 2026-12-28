import AnnalsGibbs.TerminalStep

/-! On the kernel of the projection the interior term vanishes.
Pass.combined_step and Pass.single_cons extend the identity to all
lengths. We use Fin.prod_univ_succ from mathlib4 v4.36.0 (Apache 2.0),
Algebra/BigOperators/Fin.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 850000

variable {M n : ℕ} {η v : ℂ} {G : Before (M+1)}

theorem kernel_coupled (hs : S η v (M+1) ≠ 0) (h : projection (M+1) η G = 0)
    (a b : Bool) : projection (M+1) η (coupled (M+1) (M+1) η v G a b) = 0 := by
  rw [projection_coupled M η v G a b hs,h,← two_apply,Matrix.mulVec_zero]

theorem read_coupled (h : projection (M+1) η G = 0) (v : ℂ) (e a b : Bool) :
    read e (coupled (M+1) (M+1) η v G a b) =
      factor M η v e b • (block M η (v+η) a b *ᵥ read e G) := by
  funext i
  rw [read_projected]
  simp only [projected,term,h,Pi.zero_apply,ite_self,add_zero,mul_ite,mul_zero,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,block,Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',mem_univ,ite_true,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def weight (M : ℕ) (η v : ℂ) (e : Bool) (y : Bits n) := ∏ i, factor M η v e (y i)

theorem kernel_combined (hs : S η v (M+1) ≠ 0) (h : projection (M+1) η G = 0)
    (x y : Bits n) :
    projection (M+1) η (combined (M+1) (M+1) η v x y *ᵥ G) = 0 := by
  induction n generalizing G with
  | zero => rw [combined_zero,Matrix.one_mulVec,h]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [combined_step]
    exact ih (kernel_coupled hs h a b) x y

theorem read_combined (hs : S η v (M+1) ≠ 0) (h : projection (M+1) η G = 0)
    (e : Bool) (x y : Bits n) :
    read e (combined (M+1) (M+1) η v x y *ᵥ G) =
      weight M η v e y • (Pass.single M η (v+η) x y *ᵥ read e G) := by
  induction n generalizing G with
  | zero => simp [combined_zero,weight,Pass.single]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [combined_step,ih (kernel_coupled hs h a b) x y,read_coupled h,
      Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec,single_cons]
    simp only [weight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [mul_comm]

/-- Both rows of J₀ have the same first auxiliary pass. Their diagonal
factors depend only on the input physical word and the endpoint. -/
theorem J₀_combined (hs : S η v (M+1) ≠ 0) (h : projection (M+1) η G = 0)
    (x y : Bits n) :
    Endpoints.J₀ (fun i j => (combined (M+1) (M+1) η v x y *ᵥ G) (i,j)) =
      (weight M η v false y •
        (Pass.single M η (v+η) x y *ᵥ (Endpoints.J₀ (fun i j => G (i,j))).1),
       weight M η v true y •
        (Pass.single M η (v+η) x y *ᵥ (Endpoints.J₀ (fun i j => G (i,j))).2)) := by
  exact Prod.ext (read_combined hs h false x y) (read_combined hs h true x y)

#print axioms kernel_coupled
#print axioms read_coupled
#print axioms kernel_combined
#print axioms read_combined
#print axioms J₀_combined
end XXZ.AnnalsGibbs.Terminal
end

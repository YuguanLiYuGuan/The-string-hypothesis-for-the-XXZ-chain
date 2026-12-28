import AnnalsGibbs.TerminalEntry

/-! Conservation of the number of down spins for an entry of one row.
It allows the diagonal sign to be moved to the left. The two norms
can then be estimated without a commutation assumption on the state.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Bethe
set_option maxHeartbeats 850000
variable {M n : ℕ} {η v : ℂ} {a b : Bool} {i j : Fin (M+1)} {x y : Bits n}

theorem block_count (h : block M η v a b i j ≠ 0) :
    i.val + a.toNat = j.val + b.toNat := by
  by_cases he : (i,a)=(j,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  have hd : depth (i,a) ≠ 0 := by
    intro hz
    apply h
    simp only [block,L,Matrix.of_apply,ite_eq_right he,hz,p_zero,zero_mul,mul_zero,add_zero]
  have ho : opposite (i,a) = (j,b) := by
    by_contra hn
    apply h
    simp only [block,L,Matrix.of_apply,ite_eq_right he,ite_eq_right hn,mul_zero,add_zero]
  have h₁ := congrArg (fun z : State M => z.1.val) ho
  have h₂ := congrArg Prod.snd ho
  cases a
  · change true = b at h₂
    change i.val - 1 = j.val at h₁
    change i.val ≠ 0 at hd
    rw [← h₂,Bool.toNat_true,Bool.toNat_false]
    omega
  change false = b at h₂
  change min (i.val+1) M = j.val at h₁
  change M - i.val ≠ 0 at hd
  rw [← h₂,Bool.toNat_true,Bool.toNat_false]
  omega

theorem down_cons (a : Bool) (x : Bits n) :
    numberDown (Fin.cons a x : Bits (n+1)) = a.toNat + numberDown x := by
  rw [numberDown,Fin.sum_univ_succ]
  cases a <;> simp [numberDown]

theorem single_count (h : Pass.single M η v x y i j ≠ 0) :
    i.val + numberDown x = j.val + numberDown y := by
  induction n generalizing j with
  | zero =>
    by_cases he : i=j
    · subst j
      simp [numberDown]
    exact False.elim (h (by simp [Pass.single,he]))
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [single_cons,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := ih (j:=k) (x:=x) (y:=y) (left_ne_zero_of_mul hk)
    have h₂ := block_count (right_ne_zero_of_mul hk)
    rw [down_cons,down_cons]
    omega

theorem sign_count (q : ℕ) (x : Bits n) :
    sign q true x = ((-1:ℂ)^q)^(numberDown x) := by
  have hc : (univ.filter fun i => true = x i).card = numberDown x := by
    rw [numberDown,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)
  rw [sign,hc]

def ratio (q : ℕ) (i j : Fin (M+1)) := ((-1:ℂ)^q)^i.val / ((-1:ℂ)^q)^j.val

theorem ratio_norm (q : ℕ) (i j : Fin (M+1)) : ‖ratio q i j‖ = 1 := by
  simp [ratio,norm_pow]

theorem phase_count (q : ℕ) (h : Pass.single M η v x y i j ≠ 0) :
    phase q y = ratio q i j * phase q x := by
  have he := congrArg (fun k : ℕ => ((-1:ℂ)^q)^k) (single_count h)
  simp only [pow_add] at he
  rw [phase,phase,sign_count,sign_count,ratio,div_mul_eq_mul_div,eq_div_iff (by simp)]
  linear_combination -((((-1:ℂ)^q)^n)⁻¹) * he

theorem row_phase (q : ℕ) (η v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)) (c : ℂ) :
    (c • Pass.row M η v σ i j) * diagonal q σ =
      Matrix.diagonal (fun x => ratio q i j * phase q (words σ x)) * (c • Pass.row M η v σ i j) := by
  ext x y
  rw [diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,row_entry]
  by_cases h : Pass.single M η v (words σ x) (words σ y) i j = 0
  · rw [h,mul_zero,zero_mul,mul_zero]
  rw [phase_count q h,mul_comm]

#print axioms block_count
#print axioms down_cons
#print axioms single_count
#print axioms sign_count
#print axioms ratio_norm
#print axioms phase_count
#print axioms row_phase
end XXZ.AnnalsGibbs.Terminal
end

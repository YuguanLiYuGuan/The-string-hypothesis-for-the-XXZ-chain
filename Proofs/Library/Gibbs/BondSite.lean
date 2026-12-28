import AnnalsGibbs.GibbsChain
import AnnalsGibbs.GibbsTensor

/-! Matrix units on the spin space of Product.join. The product over
the intermediate spins factors by Mathlib's Fintype.prod_sum. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

abbrev Two := Matrix Bool Bool ℂ

def tensor (A : Fin n → Two) : Physical n :=
  Matrix.of fun x y => ∏ k, A k (x k) (y k)

theorem tensor_mul (A B : Fin n → Two) :
    tensor A * tensor B = tensor (fun k => A k * B k) := by
  ext x y
  simp only [tensor, of_apply, Matrix.mul_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (j : Bool) => A i (x i) j * B i j (y i))).symm

theorem tensor_one (n : ℕ) : tensor (fun _ : Fin n => 1) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensor,Matrix.one_apply]
  rw [Matrix.one_apply_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

/-- Site numbering starts at 0. Only indices below n are used in the chain. -/
def E (n i : ℕ) (a b : Bool) : Physical n :=
  tensor (fun k => if k.val = i then Matrix.single a b 1 else 1)

theorem E_mul (n i : ℕ) (a b c : Bool) : E n i a b * E n i b c = E n i a c := by
  unfold E
  rw [tensor_mul]
  congr 1
  funext k
  split <;> simp

theorem E_star (n i : ℕ) (a b : Bool) : star (E n i a b) = E n i b a := by
  change (E n i a b)ᴴ = _
  ext x y
  simp only [E,tensor,conjTranspose_apply,of_apply,star_prod]
  refine prod_congr rfl fun k _ => ?_
  split <;> rw [← conjTranspose_apply] <;> simp only [conjTranspose_single,star_one,conjTranspose_one]

theorem E_commute {i j : ℕ} (h : i ≠ j) (a b c e : Bool) :
    Commute (E n i a b) (E n j c e) := by
  unfold Commute SemiconjBy E
  rw [tensor_mul,tensor_mul]
  congr 1
  funext k
  by_cases hi : k.val = i
  · simp [hi,h]
  · simp [hi]

theorem E_norm (n i : ℕ) (a b : Bool) : ‖E n i a b‖ ≤ 1 := by
  have he (p : Bool) : ‖E n i p b‖ * ‖E n i p b‖ = ‖E n i b b‖ := by
    rw [← CStarRing.norm_star_mul_self,E_star,E_mul]
  have hb : ‖E n i b b‖ ≤ 1 := by nlinarith [he b]
  nlinarith [he a]

def leftStart (o : Bool) (d : ℕ) := if o then d else 0
def rightStart (o : Bool) (n : ℕ) := if o then 0 else n

theorem join_tensor (o : Bool) (A : Fin n → Two) (B : Fin d → Two)
    (C : Fin (n+d) → Two)
    (hl : ∀ i : Fin n, C (order o (n+d) (i.castAdd d)) = A (order o n i))
    (hr : ∀ i : Fin d, C (order o (n+d) (i.natAdd n)) = B (order o d i)) :
    join o (tensor A) (tensor B) = tensor C := by
  ext x y
  simp only [join,tensor,of_apply]
  rw [← Equiv.prod_comp (order o n), ← Equiv.prod_comp (order o d)
      (fun i => B i (last o n d x i) (last o n d y i)),
      ← Equiv.prod_comp (order o (n+d)) (fun i => C i (x i) (y i)), Fin.prod_univ_add]
  simp [hl,hr,first,last,words]

theorem left_E (o : Bool) (d : ℕ) {i : ℕ} (hi : i < n) (a b : Bool) :
    leftPart o n d (E n i a b) = E (n+d) (leftStart o d+i) a b := by
  change join o _ (1 : Physical d) = _
  rw [← tensor_one d]
  apply join_tensor
  · intro k
    cases o
    · simp [order,leftStart]
    · change (if (k.castAdd d).rev.val = d+i then _ else _) =
        (if k.rev.val = i then _ else _)
      have he : (k.castAdd d).rev.val = d + k.rev.val := by
        simp only [Fin.val_rev,Fin.val_castAdd]
        omega
      rw [he]; simp
  · intro k
    refine ite_eq_right ?_
    cases o
    · change n + k.val ≠ 0+i
      omega
    · change (k.natAdd n).rev.val ≠ d+i
      simp only [Fin.val_rev,Fin.val_natAdd]
      omega

theorem right_E (o : Bool) (n : ℕ) {i : ℕ} (hi : i < d) (a b : Bool) :
    rightPart o n d (E d i a b) = E (n+d) (rightStart o n+i) a b := by
  change join o (1 : Physical n) _ = _
  rw [← tensor_one n]
  apply join_tensor
  · intro k
    refine ite_eq_right ?_
    cases o
    · change k.val ≠ n+i
      omega
    · change (k.castAdd d).rev.val ≠ 0+i
      simp only [Fin.val_rev,Fin.val_castAdd]
      omega
  · intro k
    cases o
    · change (if n + k.val = n+i then _ else _) = (if k.val = i then _ else _)
      simp
    · change (if (k.natAdd n).rev.val = 0+i then _ else _) = (if k.rev.val = i then _ else _)
      have he : (k.natAdd n).rev.val = k.rev.val := by
        simp only [Fin.val_rev,Fin.val_natAdd]
        omega
      rw [he]; simp

#print axioms E_norm
#print axioms E_commute
#print axioms left_E
#print axioms right_E
end XXZ.AnnalsGibbs.Gibbs.Bond
end

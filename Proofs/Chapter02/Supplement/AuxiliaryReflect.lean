import AFGOpen

/-! Site reversal on the homogeneous fundamental and fused rows.
Both transfer matrices acquire exactly the same change of coordinates. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Matrix
variable {L M : ℕ}

def mirror (L : ℕ) := words (Fin.revPerm (n:=L))

theorem mirror_twice (x : Bits L) : mirror L (mirror L x) = x := by
  funext i
  change x i.rev.rev = x i
  rw [Fin.rev_rev]

def reflect (A : Product.Physical L) := A.submatrix (mirror L) (mirror L)

theorem reflect_mul (A B : Product.Physical L) :
    reflect (A * B) = reflect A * reflect B :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem reflect_add (A B : Product.Physical L) :
    reflect (A + B) = reflect A + reflect B := rfl

theorem reflect_smul (a : ℂ) (A : Product.Physical L) :
    reflect (a • A) = a • reflect A := rfl

open Step33.WallCount (bits)
private def perm (L : ℕ) : Equiv.Perm (Finset (Fin L)) :=
  ((bits L).trans (mirror L)).trans (bits L).symm

private theorem mem_perm (i : Fin L) (s : Finset (Fin L)) :
    i ∈ perm L s ↔ i.rev ∈ s := by
  change i ∈ (bits L).symm (fun j => decide (j.rev ∈ s)) ↔ _
  simp [bits]

private theorem perm_insert (i : Fin L) (s : Finset (Fin L)) :
    perm L (insert i.rev s) = insert i (perm L s) := by
  ext j
  simp only [mem_perm,Finset.mem_insert]
  rw [show j.rev = i.rev ↔ j = i from Fin.rev_injective.eq_iff]

private theorem lower_perm (i : Fin L) (s t : Finset (Fin L)) :
    lower i (perm L s) (perm L t) = lower i.rev s t := by
  simp only [lower,Matrix.of_apply,mem_perm,Pi.single_apply,← perm_insert,(perm L).injective.eq_iff]

private theorem reflect_site (i : Fin L) (z η v : ℂ) (a d : Bool) :
    reflect (spinMatrix (Limit.site i z η v a d)) =
      spinMatrix (Limit.site i.rev z η v a d) := by
  ext x y
  obtain ⟨s,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  change Limit.site i z η v a d (perm L s) (perm L t) = _
  rw [spinMatrix_apply]
  cases a <;> cases d <;>
    simp only [Limit.site,Block.full,Matrix.of_apply,Bool.false_eq_true,ite_false,ite_true,
      Matrix.diagonal_apply,(perm L).injective.eq_iff,mem_perm,Matrix.smul_apply,
      Matrix.transpose_apply,lower_perm]

open Energy (spin_mul spin_smul spin_add spin_one)

private theorem reflect_row (l : List (Fin L)) (z η v : ℂ) (a d : Bool) :
    reflect (spinMatrix (Limit.row l z η v a d)) =
      spinMatrix (Limit.row (l.map Fin.rev) z η v a d) := by
  induction l generalizing a with
  | nil =>
    by_cases h : a = d
    · simp only [List.map_nil,Limit.row,List.prod_nil,Matrix.one_apply,h,ite_true,spin_one]
      exact Matrix.submatrix_one_equiv _
    · simp only [List.map_nil,Limit.row,List.prod_nil,Matrix.one_apply,h,ite_false]
      rfl
  | cons i l ih =>
    have hc (i : Fin L) (l : List (Fin L)) :
        Limit.row (i::l) z η v = Limit.site i z η v * Limit.row l z η v := by
      simp [Limit.row]
    simp only [List.map_cons,hc,Matrix.mul_apply,Fintype.sum_bool,spin_add,spin_mul,
      reflect_add,reflect_mul,reflect_site,ih]

theorem reflect_open (z η p q v : ℂ) :
    reflect (spinMatrix (Limit.opFull (List.finRange L) z η p q v)) =
      spinMatrix (Limit.opFull (Energy.chain L) z η p q v) := by
  have h : (List.finRange L).map Fin.rev = Energy.chain L := by
    rw [← List.ofFn_id,List.map_ofFn]
    have hh := congrArg List.reverse (Step61.Site.Fusion.Spin.Pass.reversed L)
    rw [List.reverse_reverse,List.ofFn_id] at hh
    exact hh
  simp only [Limit.opFull,Limit.diag,spin_smul,spin_add,spin_mul,reflect_smul,reflect_add,
    reflect_mul,reflect_row,List.map_reverse,h]

/-- The matrix with the descending pass on the left of K⁻
and the ascending pass on its right, in the order of the paper. -/
def paperOpen (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (m L : ℕ) (v : ℂ) : Product.Physical L :=
  ∑ i, ∑ j, boundary s c η b g m v i j •
    (rowF s m η v 1 i j * rowF s m η v Fin.revPerm j i)

theorem reflect_fused (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (m L : ℕ) (v : ℂ) :
    reflect (openTransfer s c η b g m L v) = paperOpen s c η b g m L v := by
  ext x y
  simp only [reflect,openTransfer,openF,paperOpen,Matrix.submatrix_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (mirror L)]
  have h (x : Bits L) : words Fin.revPerm (mirror L x) = words 1 x := mirror_twice x
  simp only [rowF_entry,h]
  rfl

def flipState (x : State L) : State L := WithLp.toLp 2 (fun i => x.ofLp (mirror L i))

theorem flipState_twice (x : State L) : flipState (flipState x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  change x.ofLp (mirror L (mirror L i)) = _
  rw [mirror_twice]

theorem flip_action {A : Product.Physical L} {x : State L} {a : ℂ}
    (h : A *ᵥ x.ofLp = a • x.ofLp) :
    reflect A *ᵥ (flipState x).ofLp = a • (flipState x).ofLp := by
  funext i
  have hh := congrFun h (mirror L i)
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp (mirror L)] at hh
  exact hh

theorem unflip_action {A : Product.Physical L} {x : State L} {a : ℂ}
    (h : reflect A *ᵥ x.ofLp = a • x.ofLp) :
    A *ᵥ (flipState x).ofLp = a • (flipState x).ofLp := by
  have hh := flip_action h
  rwa [show reflect (reflect A) = A by ext; simp only [reflect,Matrix.submatrix_apply,
    mirror_twice]] at hh

theorem flip_fused {A : Product.Physical L} {x : State L} {a : ℂ}
    (h : op A (flipState x) = a • flipState x) : op (reflect A) x = a • x := by
  have hh := flip_action (A:=A) (x:=flipState x) (a:=a) (congrArg WithLp.ofLp h)
  rw [flipState_twice] at hh
  exact WithLp.ofLp_injective 2 hh

#print axioms reflect_open
#print axioms reflect_fused
#print axioms unflip_action
#print axioms flip_fused
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end

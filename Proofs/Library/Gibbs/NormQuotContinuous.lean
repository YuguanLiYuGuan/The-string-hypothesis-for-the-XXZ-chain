import AnnalsGibbs.NormQuotBound

/-! At a fixed length the state enters only through the density matrix.
No regularity of a chosen square root is needed. We use the continuous
local L-matrix and Mathlib's continuity of matrix operations.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

open scoped Matrix.Norms.L2Operator
variable {M n : ℕ} {T : Type*} [TopologicalSpace T] {s : T} {η v : T → ℂ}

theorem single_joint (M : ℕ) (x y : Bits n) (i j : Fin (M+1)) :
    Continuous (fun z : ℂ × ℂ => Pass.single M z.1 z.2 x y i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [Pass.single,List.ofFn_zero,List.reverse_nil,List.prod_nil]
    exact continuous_const
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    simp only [single_cons,Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (ih x y i k).mul
      (L_continuous continuous_fst continuous_snd (k,a) (j,b))

theorem row_continuousAt (hη : ContinuousAt η s) (hv : ContinuousAt v s)
    (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) :
    ContinuousAt (fun z => Pass.row M (η z) (v z) p i j) s := by
  have h : Continuous (fun z : ℂ × ℂ => Pass.row M z.1 z.2 p i j) := by
    apply continuous_matrix
    intro x y
    simp only [row_entry]
    exact single_joint M _ _ _ _
  have g := h.continuousAt.comp (hη.prodMk hv)
  exact g

theorem entry_continuousAt (hη : ContinuousAt η s) (hv : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0)
    (p : Equiv.Perm (Fin n)) (i j : Index M) :
    ContinuousAt (fun z => entry M (η z) (v z) p i j) s := by
  have f : Continuous (fun z : ℂ × ℂ => Spin.scalar (M+1) z.1 z.2) := by
    unfold Spin.scalar S
    fun_prop
  have g := f.continuousAt.comp (hη.prodMk hv)
  have h : ContinuousAt (fun z => Spin.scalar (M+1) (η z) (v z)) s := g
  have he := ((h.pow n).inv₀ (pow_ne_zero _ hg)).smul
    ((row_continuousAt (M:=M) hη (hv.add hη) p i.1 j.1).mul
      (row_continuousAt (M:=M+2) hη hv p i.2 j.2))
  exact he

theorem W_continuousAt (hη : ContinuousAt η s) (hv : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0)
    (r adj : Bool) (n : ℕ) (i j : Index M) :
    ContinuousAt (fun z => W M (η z) (v z) r adj n i j) s := by
  have he := entry_continuousAt hη hv hg (order r n) i j
  cases adj
  · exact he
  · exact he.star

theorem weighted_continuousAt {ρ A : T → Physical n}
    (hρ : ContinuousAt (fun z => ρ z * (ρ z)ᴴ) s) (hA : ContinuousAt A s) :
    ContinuousAt (fun z => weighted (ρ z) (A z)) s := by
  simp only [weighted_trace]
  have h : Continuous (fun B : Physical n => B.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact h.continuousAt.comp (hρ.mul (hA.star.mul hA))

#print axioms single_joint
#print axioms row_continuousAt
#print axioms entry_continuousAt
#print axioms W_continuousAt
#print axioms weighted_continuousAt
end XXZ.AnnalsGibbs.Product
end

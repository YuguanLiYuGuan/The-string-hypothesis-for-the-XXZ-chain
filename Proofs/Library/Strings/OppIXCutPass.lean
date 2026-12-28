import StringsIX.OppIXOpenPair
import AnnalsGibbs.ProductCut

/-! A cut of the physical pair in eq:K at arbitrary displacement.
Pass.combined and Product.split use adjacent spectral arguments.
Here each local L operator has its own argument. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset
set_option maxHeartbeats 630000

def P (M n : ℕ) (η u G z : ℂ) (r : Bool) (i j : DoubleIndex M M) : Physical n :=
  Opp.pair M n η u G z (Product.order r n) i j

def transport {m n : ℕ} (h : m = n) (A : Physical m) : Physical n := h ▸ A

def atCut {n : ℕ} (r : Bool) (x : Fin n) (A : Physical x.val) (B : Physical 1)
    (C : Physical (n-x.val-1)) : Physical n :=
  transport (by omega) (Product.join r (Product.join r A B) C)

def site (M n : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M) (x : Fin n) :
    Physical n :=
  ∑ a, ∑ b, atCut r x (P M x.val η u G 0 r a j)
    (Opp.error M 1 η u G d (Product.order r 1) b a) (P M (n-x.val-1) η u G 0 r i b)

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

/-- The first site in the list acts first on the input vector. -/
def chainK (H : α → ℂ → Matrix ι ι ℂ) (w : List α) (z : ℂ) :=
  Returns.product H w.reverse z

theorem chainK_nil (H : α → ℂ → Matrix ι ι ℂ) (z : ℂ) : chainK H [] z = 1 := rfl

theorem chainK_append (H : α → ℂ → Matrix ι ι ℂ) (w v : List α) (z : ℂ) :
    chainK H (w++v) z = chainK H v z * chainK H w z := by
  simp [chainK,Returns.product,Returns.run]

theorem chainK_singleton (H : α → ℂ → Matrix ι ι ℂ) (a : α) (z : ℂ) :
    chainK H [a] z = H a z := by simp [chainK,Returns.product,Returns.run]

theorem chainK_cons (H : α → ℂ → Matrix ι ι ℂ) (a : α) (w : List α) (z : ℂ) :
    chainK H (a::w) z = chainK H w z * H a z := by
  rw [← List.singleton_append,chainK_append,chainK_singleton]

variable {M n m : ℕ}

abbrev AuxMat (M : ℕ) := Matrix (DoubleIndex M M) (DoubleIndex M M) ℂ

def twoRows (M : ℕ) (η v w : ℂ) (x y : Bits n) : AuxMat M :=
  ∑ e : Bits n, Pass.pair (single M η v x e) (single M η w e y)

def localK (M : ℕ) (η u G : ℂ) (a : Model.Letter) (z : ℂ) : AuxMat M :=
  G⁻¹ • ∑ e : Bool, Pass.pair (block M η (u+η+z/4) a.1 e) (block M η (u-z/4) e a.2)

def line (x y : Bits n) : List Model.Letter := List.ofFn (fun k => (x k,y k))

def path (r : Bool) (x y : Bits n) :=
  line (words (Product.order r n) x) (words (Product.order r n) y)

theorem path_length (r : Bool) (x y : Bits n) : (path r x y).length = n := by
  simp [path,line]

theorem path_join (r : Bool) (x y : Bits (n+m)) :
    path r x y = path r (Product.first r n m x) (Product.first r n m y) ++
      path r (Product.last r n m x) (Product.last r n m y) := by
  simp only [path,line,Product.first,Product.last,Equiv.apply_symm_apply]
  rw [List.ofFn_add]
  rfl

theorem twoRows_cons (M : ℕ) (η v w : ℂ) (x y : Bits n) (a b : Bool) :
    twoRows M η v w (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      twoRows M η v w x y *
        ∑ e : Bool, Pass.pair (block M η v a e) (block M η w e b) := by
  rw [twoRows,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),
    Fintype.sum_prod_type,twoRows,Finset.mul_sum]
  simp only [Fin.consEquiv_apply,single_cons,pair_mul,Finset.sum_mul]

theorem twoRows_chain (M : ℕ) (η u G z : ℂ) (x y : Bits n) :
    (G^n)⁻¹ • twoRows M η (u+η+z/4) (u-z/4) x y =
      chainK (localK M η u G) (line x y) z := by
  induction n with
  | zero => simp [twoRows,Pass.single,Pass.pair_one,line,chainK_nil]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    have hw : line (Fin.cons a x : Bits (n+1)) (Fin.cons b y) = (a,b)::line x y := by
      simp [line,List.ofFn_succ]
    rw [hw,chainK_cons,← ih,twoRows_cons,pow_succ,mul_inv,localK,
      smul_mul_assoc,mul_smul_comm,smul_smul]

theorem twoRows_entry (η v w : ℂ) (σ : Equiv.Perm (Fin n))
    (i j : DoubleIndex M M) (x y : Bits n) :
    (row M η v σ i.1 j.1 * row M η w σ i.2 j.2) x y =
      twoRows M η v w (words σ x) (words σ y) i j := by
  rw [Matrix.mul_apply,twoRows,Matrix.sum_apply]
  refine Fintype.sum_equiv (words σ) _ _ ?_
  intro e
  rw [row_entry,row_entry]
  rfl

theorem P_entry (M n : ℕ) (η u G z : ℂ) (r : Bool) (i j : DoubleIndex M M)
    (x y : Bits n) :
    P M n η u G z r i j x y = chainK (localK M η u G) (path r x y) z i j := by
  rw [P,Opp.pair,Matrix.smul_apply,twoRows_entry,path,← twoRows_chain]
  rfl

theorem split (M n m : ℕ) (η u G z : ℂ) (r : Bool) (i j : DoubleIndex M M) :
    P M (n+m) η u G z r i j =
      ∑ k, Product.join r (P M n η u G z r k j) (P M m η u G z r i k) := by
  ext x y
  simp only [Matrix.sum_apply,Product.join,Matrix.of_apply,P_entry]
  rw [path_join,chainK_append,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

#print axioms XXZ.StringsIX.Resonance.Opp.chainK_append
#print axioms XXZ.StringsIX.Resonance.Opp.path_join
#print axioms XXZ.StringsIX.Resonance.Opp.twoRows_cons
#print axioms XXZ.StringsIX.Resonance.Opp.twoRows_chain
#print axioms XXZ.StringsIX.Resonance.Opp.P_entry
#print axioms XXZ.StringsIX.Resonance.Opp.split
end XXZ.StringsIX.Resonance.Opp
end

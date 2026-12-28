import AFEReflected
import XXZ.PhaseFourSiteStripOpposite

/-! Lemma 2.5 (iv). The one-site equality suffices for the two ordered
rows. Read their entries as matrices on the physical spins. -/
noncomputable section
namespace XXZ.Reading.AFE
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open XXZ.Reading.RLL
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w r : ℂ} {φ : ℂ → ℂ}

open Pass (Bits auxA_prod auxB_prod aux_comm sandwich_left sandwich_right)
variable {n : ℕ} {A : Local M} {B : Local N} {R : PairMatrix M N}

def blockAt (A : Local M) (a b : Bool) : EndSpace M :=
  Matrix.of fun i j => A (i,a) (j,b)

def forward (A : Local M) (x y : Bits n) : EndSpace M :=
  (List.ofFn fun i : Fin n => blockAt A (x i) (y i)).reverse.prod

def reverseRow (A : Local M) (x y : Bits n) : EndSpace M :=
  (List.ofFn fun i : Fin n => blockAt A (x i) (y i)).prod

theorem forward_cons (A : Local M) (x y : Bits n) (a b : Bool) :
    forward A (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      forward A x y * blockAt A a b := by
  simp [forward,List.ofFn_succ]

theorem reverseRow_cons (A : Local M) (x y : Bits n) (a b : Bool) :
    reverseRow A (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      blockAt A a b * reverseRow A x y := by
  simp [reverseRow,List.ofFn_succ]

theorem crossing_block (h : liftA N A * liftR R * liftB M B = liftB M B * liftR R * liftA N A)
    (a b : Bool) :
    (∑ c : Bool, auxA N (blockAt A a c) * R * auxB M (blockAt B c b)) =
      ∑ c : Bool, auxB M (blockAt B a c) * R * auxA N (blockAt A c b) := by
  have he := congrArg (fun Z => part Z a b) h
  simp only [part_mul _ (liftA _ _),part_mul _ (liftB _ _),part_mul_right] at he
  exact he

theorem opposite_pass (h : liftA N A * liftR R * liftB M B = liftB M B * liftR R * liftA N A)
    (x y : Bits n) :
    (∑ z : Bits n, auxA N (forward A x z) * R * auxB M (reverseRow B z y)) =
      ∑ z : Bits n, auxB M (reverseRow B x z) * R * auxA N (forward A z y) := by
  induction n with
  | zero =>
    have ha : auxA N (1:EndSpace M) = 1 := by
      ext q r
      by_cases h : q.2=r.2 <;> simp [auxA,Matrix.one_apply,Prod.ext_iff,h]
    have hb : auxB M (1:EndSpace N) = 1 := by
      ext q r
      by_cases h : q.1=r.1 <;> simp [auxB,Matrix.one_apply,Prod.ext_iff,h]
    simp [forward,reverseRow,ha,hb]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective y
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type,←Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [e,Fin.consEquiv_apply,forward_cons,reverseRow_cons,auxA_prod,auxB_prod]
    rw [Finset.sum_comm]
    calc
      _ = ∑ z : Bits n, auxA N (forward A x z) *
          (∑ c : Bool, auxA N (blockAt A a c)*R*auxB M (blockAt B c b)) *
            auxB M (reverseRow B z y) := by
        simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
      _ = ∑ c : Bool, auxB M (blockAt B a c) *
          (∑ z : Bits n, auxA N (forward A x z)*R*auxB M (reverseRow B z y)) *
            auxA N (blockAt A c b) := by
        simp only [crossing_block h,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun z _ => ?_
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc,aux_comm,Matrix.mul_assoc,
          aux_comm (blockAt A c b) (reverseRow B z y)]
      _ = _ := by
        simp only [ih x y]
        simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

theorem opposite_rows (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η v w : ℂ)
    (x y : Bits n) :
    let X := crossed φ M N η v w
    let A := localL φ M η v
    let B := localL φ N η w
    (∑ z : Bits n, auxA N (forward A x z) * X * auxB M (reverseRow B z y)) =
      ∑ z : Bits n, auxB M (reverseRow B x z) * X * auxA N (forward A z y) :=
  opposite_pass (crossing hφ M N η v w) x y

def row (A : Local M) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) :
    Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => ordered (fun _ => A) (List.ofFn p).reverse (i,x) (j,y)

theorem forward_entry (A : Local M) (i j : Fin (M+1)) (x y : Bits n) :
    row A 1 i j x y = forward A x y i j := by
  have hn : (List.ofFn (id : Fin n → Fin n)).reverse.Nodup :=
    List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)
  have ho : Outside (List.ofFn id).reverse x y := by
    intro l h
    exact (h (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨l,rfl⟩))).elim
  change ordered (fun _ => A) (List.ofFn id).reverse (i,x) (j,y) = _
  rw [ordered_entry _ _ hn,ite_eq_left ho,blocks,List.map_reverse,List.map_ofFn]
  rfl

theorem reverse_entry (A : Local M) (i j : Fin (M+1)) (x y : Bits n) :
    row A Fin.revPerm i j x y = reverseRow A x y i j := by
  have hn : (List.ofFn (id : Fin n → Fin n)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have ho : Outside (List.ofFn id) x y := by
    intro l h
    exact (h (List.mem_ofFn.mpr ⟨l,rfl⟩)).elim
  rw [row,Matrix.of_apply,Pass.reversed,ordered_entry _ _ hn,ite_eq_left ho,blocks,List.map_ofFn]
  rfl

theorem resolved_block (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (η v w : ℂ)
    (x y : Bits n) (i : Fin (M+1)) (l : Fin (N+1)) :
    let X := crossed φ M N η v w
    let A := localL φ M η v
    let B := localL φ N η w
    transposeA X *ᵥ (fun p =>
        (row A 1 i p.1 * row B Fin.revPerm p.2 l : Matrix (Bits n) (Bits n) ℂ) x y) =
      fun q => ∑ p : DoubleIndex M N, X (i,p.2) (p.1,l) *
        (row B Fin.revPerm q.2 p.2 * row A 1 p.1 q.1 : Matrix (Bits n) (Bits n) ℂ) x y := by
  dsimp only
  funext q
  have e := congrArg (fun Z : PairMatrix M N => Z (i,q.2) (q.1,l))
    (opposite_pass (crossing hφ M N η v w) x y)
  simp only [Matrix.sum_apply,sandwich_left,sandwich_right] at e
  rw [Finset.sum_comm] at e
  simp only [Matrix.mulVec,dotProduct,transposeA,Matrix.of_apply,Matrix.mul_apply,
    Finset.mul_sum,forward_entry,reverse_entry]
  exact e.trans Finset.sum_comm

theorem coefficient (X : PairMatrix M N) (k p : Fin (M+1)) (j q : Fin (N+1)) :
    transposeA X (k,j) (p,q) = X (p,j) (k,q) := rfl

#print axioms opposite_rows
#print axioms resolved_block
#print axioms coefficient
end XXZ.Reading.AFE
end

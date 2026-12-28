import AnnalsGibbs.ProductPass

/-! A cut in a normalized quotient pass. Site order is retained in
each subinterval. The second Boolean coordinate chooses W or its adjoint.
An arbitrary matrix S represents the positive weight S S†.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 800000

variable {M n d : ℕ} {η v : ℂ}

def order (r : Bool) (n : ℕ) : Equiv.Perm (Fin n) := if r then Fin.revPerm else 1

def first (r : Bool) (n d : ℕ) (x : Bits (n+d)) : Bits n :=
  (words (order r n)).symm (fun i => words (order r (n+d)) x (i.castAdd d))

def last (r : Bool) (n d : ℕ) (x : Bits (n+d)) : Bits d :=
  (words (order r d)).symm (fun i => words (order r (n+d)) x (i.natAdd n))

def join (r : Bool) (A : Physical n) (B : Physical d) : Physical (n+d) :=
  Matrix.of fun x y => A (first r n d x) (first r n d y) * B (last r n d x) (last r n d y)

theorem join_adjoint (r : Bool) (A : Physical n) (B : Physical d) :
    (join r A B)ᴴ = join r Aᴴ Bᴴ := by
  ext i j
  simp [join]

theorem combined_prod (M N : ℕ) (η v : ℂ) (x y : Bits n) :
    combined M N η v x y =
      (List.ofFn (fun i => two M N η v (x i) (y i))).reverse.prod := by
  induction n with
  | zero => simp [combined_zero]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [combined_cons,ih,List.ofFn_succ]
    simp

theorem combined_cut (M N : ℕ) (η v : ℂ) (x y : Bits (n+d)) :
    combined M N η v x y =
      combined M N η v (fun i : Fin d => x (i.natAdd n)) (fun i => y (i.natAdd n)) *
      combined M N η v (fun i : Fin n => x (i.castAdd d)) (fun i => y (i.castAdd d)) := by
  rw [combined_prod,combined_prod,combined_prod,List.ofFn_add,List.reverse_append,List.prod_append]
  rfl

def W (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Index M) : Physical n :=
  let A := entry M η v (order r n) i j
  if adj then Aᴴ else A

theorem split (M : ℕ) (η v : ℂ) (r adj : Bool) (n d : ℕ) (i j : Index M) :
    W M η v r adj (n+d) i j =
      ∑ k, join r (W M η v r adj n k j) (W M η v r adj d i k) := by
  have he : entry M η v (order r (n+d)) i j =
      ∑ k, join r (entry M η v (order r n) k j) (entry M η v (order r d) i k) := by
    ext x y
    simp only [entry,Matrix.smul_apply,Matrix.sum_apply,join,Matrix.of_apply,smul_eq_mul,
      paired,first,last,Equiv.apply_symm_apply]
    rw [combined_cut (n:=n) (d:=d),Matrix.mul_apply,Finset.mul_sum,pow_add,_root_.mul_inv_rev]
    refine sum_congr rfl fun k _ => ?_
    ring
  cases adj
  · exact he
  simp only [W,ite_true,he,conjTranspose_sum,join_adjoint]

/-- If S is the positive square root of the density matrix, this
is the squared free-end norm. -/
def weighted (S A : Physical n) := square (A*S)

theorem weighted_trace (S A : Physical n) :
    weighted S A = (S * Sᴴ * (Aᴴ * A)).trace.re := by
  rw [weighted,square_trace,conjTranspose_mul,Matrix.mul_assoc A S,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem weighted_nonneg (S A : Physical n) : 0 ≤ weighted S A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_sum {ι : Type} [Fintype ι] (S : Physical n) (A : ι → Physical n)
    {B : ℝ} (h : ∀ i, weighted S (A i) ≤ B) :
    weighted S (∑ i, A i) ≤ (Fintype.card ι:ℝ)^2 * B := by
  have hc (x y : Bits n) :
      ‖∑ i, (A i * S) x y‖^2 ≤ (Fintype.card ι:ℝ) * ∑ i, ‖(A i * S) x y‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
      (fun i => ‖(A i * S) x y‖)
  simp only [weighted,Finset.sum_mul, square, Matrix.sum_apply]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hc x y).trans ?_
  simp only [← Finset.mul_sum]
  have he : (∑ x, ∑ y, ∑ i, ‖(A i * S) x y‖^2) = ∑ i, weighted S (A i) := by
    simp only [weighted,square]
    rw [Finset.sum_comm (f:=fun i x => ∑ y, ‖(A i * S) x y‖^2)]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

#print axioms join_adjoint
#print axioms combined_prod
#print axioms combined_cut
#print axioms split
#print axioms weighted_trace
#print axioms weighted_nonneg
#print axioms weighted_sum
end XXZ.AnnalsGibbs.Product
end

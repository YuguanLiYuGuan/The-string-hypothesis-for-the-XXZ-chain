import XXZ.PhaseThreeFreeSpan

/-! Step 60, free point §5, equation (8). Build the test matrices
from the gates over the ring of integers. Both evaluation and
differentiation in the spectral parameter preserve membership in
the scalar extension of the saturated order. -/
noncomputable section
open Matrix Finset Polynomial NumberField
namespace XXZ.Step60.Free
open Step33 Step37

variable {n c : ℕ} {K : Type} [Field K] [NumberField K]

/-- The polynomial transfer matrix with coefficient ring R in place of ℚ. -/
def transferOver (n : ℕ) (R : Type) [CommRing R] :
    Matrix (Word n) (Word n) R[X][X] :=
  (transfer (L := 2*n) (M := n) (1:R[X][X][X]) (C X) X).map fun q =>
    (Polynomial.contract 2 q).eval (1 - C X * X + X^2)

theorem transferOver_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : Word n) :
    (transferOver n R i j).map (mapRingHom f) = transferOver n S i j := by
  let g := mapRingHom (mapRingHom f)
  let h := mapRingHom g
  let U := transfer (L := 2*n) (M := n) (1:R[X][X][X]) (C X) X
  have hu : U.map h = transfer (L := 2*n) (M := n) (1:S[X][X][X]) (C X) X := by
    simpa only [U,h,g,coe_mapRingHom,map_one,map_C,map_X] using!
      (transfer_map (R := R[X][X][X]) (S := S[X][X][X]) (L := 2*n) (M := n) h 1 (C X) X)
  have hk : g (1-C X*X+X^2) = 1-C X*X+X^2 := by simp [g]
  unfold transferOver
  rw [←hu, Matrix.map_apply,Matrix.map_apply,Matrix.map_apply]
  change g ((Polynomial.contract 2 (U i j)).eval _) = _
  rw [← eval_map_apply, hk,map_contract (show 2 ≠ (0:ℕ) by decide)]
  rfl

theorem coeff_mem (j : ℕ) :
    extendTest K ((transferOver n (𝓞 K)).map (fun p => p.coeff j)) ∈ orderSpan n K := by
  have h : extendTest K ((transferOver n (𝓞 K)).map (fun p => p.coeff j)) =
      (transferCoeff n j).map (mapRingHom (algebraMap ℚ K)) := by
    apply Matrix.ext
    intro i k
    change ((transferOver n (𝓞 K) i k).coeff j).map (algebraMap (𝓞 K) K) =
      ((transferOver n ℚ i k).coeff j).map (algebraMap ℚ K)
    have he := congrArg (fun p : K[X][X] => p.coeff j)
      ((transferOver_map (algebraMap (𝓞 K) K) i k).trans
        (transferOver_map (algebraMap ℚ K) i k).symm)
    simpa only [coeff_map,coe_mapRingHom] using he
  rw [h]
  exact map_mem_orderSpan (transferCoeff_mem_order n j)

private theorem smul_mem {U : Square n (𝓞 K)} (x : (𝓞 K)[X])
    (h : extendTest K U ∈ orderSpan n K) : extendTest K (x • U) ∈ orderSpan n K := by
  have he : extendTest K (x • U) = x.map (algebraMap (𝓞 K) K) • extendTest K U := by
    apply Matrix.ext
    intro i j
    simp [extendTest]
  rw [he]
  exact Submodule.smul_mem _ _ h

private theorem eval_mem (P : Matrix (Word n) (Word n) (𝓞 K)[X][X])
    (h : ∀ j, extendTest K (P.map fun q => q.coeff j) ∈ orderSpan n K)
    (x : 𝓞 K) : extendTest K (P.map (eval (C x))) ∈ orderSpan n K := by
  let g := fun p : Word n × Word n => (P p.1 p.2).natDegree
  let M := univ.sup g + 1
  have he : P.map (eval (C x)) =
      ∑ j ∈ range M, ((C x)^j) • P.map (fun q => q.coeff j) := by
    apply Matrix.ext
    intro i k
    have hd : (P i k).natDegree < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := g) (mem_univ (i,k)))
    rw [Matrix.map_apply,eval_eq_sum_range' hd,Matrix.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm]
  rw [he,map_sum]
  exact Submodule.sum_mem _ fun j _ => smul_mem _ (h j)

/-- Value and first derivative with respect to p. -/
def A (n : ℕ) (x : 𝓞 K) : Square n (𝓞 K) := (transferOver n (𝓞 K)).map (eval (C x))
def dA (n : ℕ) (x : 𝓞 K) : Square n (𝓞 K) :=
  ((transferOver n (𝓞 K)).map derivative).map (eval (C x))

theorem A_mem (x : 𝓞 K) : extendTest K (A n x) ∈ orderSpan n K :=
  eval_mem _ coeff_mem x

theorem dA_mem (x : 𝓞 K) : extendTest K (dA n x) ∈ orderSpan n K := by
  apply eval_mem
  intro j
  have he : ((transferOver n (𝓞 K)).map derivative).map (fun q => q.coeff j) =
      ((j : (𝓞 K)[X]) + 1) • (transferOver n (𝓞 K)).map (fun q => q.coeff (j+1)) := by
    apply Matrix.ext
    intro i k
    rw [Matrix.map_apply,Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,
      coeff_derivative,smul_eq_mul,mul_comm]
  rw [he]
  exact smul_mem _ (coeff_mem _)

private theorem prod_mem (f : 𝓞 K → Square n (𝓞 K))
    (hf : ∀ x, extendTest K (f x) ∈ orderSpan n K) (l : List (𝓞 K)) :
    extendTest K (l.map f).prod ∈ orderSpan n K := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,map_one]; exact one_mem_orderSpan
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,map_mul]
    exact mul_mem_orderSpan (hf _) ih

/-- Equation (8), written with lists to fix an order of matrix products.
The first list contains the signed spectral parameters for single modes,
the second contains p_j for j ∈ B and the third p_j for j ∈ I. -/
def test (n : ℕ) (singles pairs selected : List (𝓞 K)) : Square n (𝓞 K) :=
  (singles.map fun x => (A n x)^2).prod *
    (pairs.map fun x => (dA n x * dA n (-x))^2).prod *
    (selected.map (A n)).prod

theorem test_mem (s b t : List (𝓞 K)) :
    extendTest K (test n s b t) ∈ orderSpan n K := by
  rw [test,map_mul,map_mul]
  refine mul_mem_orderSpan (mul_mem_orderSpan (prod_mem _ ?_ _) (prod_mem _ ?_ _))
    (prod_mem _ A_mem _)
  · intro x
    rw [sq,map_mul]
    exact mul_mem_orderSpan (A_mem _) (A_mem _)
  · intro x
    rw [sq,map_mul,map_mul]
    exact mul_mem_orderSpan (mul_mem_orderSpan (dA_mem _) (dA_mem _))
      (mul_mem_orderSpan (dA_mem _) (dA_mem _))

def testGram (s b t : Word n → List (𝓞 K)) :=
  traceGram (fun i => extendTest K (test n (s i) (b i) (t i)))

theorem productAt_of_test (s b t : Word n → List (𝓞 K))
    (hne : testGram s b t ≠ 0) (hp : ∀ σ : K →+* ℂ,
      Tables n c (σ (testGram s b t).trailingCoeff)) : ProductAt n c :=
  productAt_of_family (fun i => test n (s i) (b i) (t i))
    (fun _ => test_mem _ _ _) hne hp

end XXZ.Step60.Free

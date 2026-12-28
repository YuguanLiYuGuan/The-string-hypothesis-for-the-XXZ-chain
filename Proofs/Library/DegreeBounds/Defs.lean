import Mathlib
import XXZ.Step36SlaterData

/-! Step 37. Shared definitions for the lower bound on the degree of the joint trace
determinant (manuscript v3, section 11, first half).

Nothing is proved here beyond closure properties needed to state the definitions.

* Words: `posSum`, `ascents`, `startOcc`, `endOcc`, `runBound`, `ascBound`, `hopQ`.
* Mode words and pairs: `partner`, `pairOf`, `singles`, `doubles`, `freePairs`, the ranks,
  `rowDeg`, `degSum`, `node`, `lead`, `Rpoly`, `rowPoly`, `gvDet`.
* The double-row transfer matrix in gate form over any commutative ring: `Conf`, `bondFlip`,
  `gate`, `row`, `doubleRow`, `lift`, `transfer`; its one-particle counterparts `C1`, `G1`, `V1`,
  and `wedge`.
* The transfer matrix of the paper with local weights `1, t, c`, `c² = 1 - x t + t²`, as a matrix
  of polynomials in `t` over `ℚ[x]`: `transferPoly`, with coefficient matrices `transferCoeff`
  (the matrices `A_j` of the paper, `x = 2Δ`).
* The generic joint algebra over `ℚ(x)`, its saturated order over `ℚ[x]`, the trace determinant
  and its degree `M`.
* The two halves of the finite-chain fact of the paper, as propositions: `CoeffCommute`,
  `FullRank`. They are hypotheses of the final theorem, not axioms. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Site words -/

/-- Sum of the occupied positions `0, …, 2n-1`. The number of inversions of the word, that is
the number of pairs (empty site, occupied site) with the empty site on the left, is
`posSum s - n(n-1)/2`. -/
def posSum (s : Word n) : ℕ := ∑ a ∈ s.val, a.val

/-- The first site is occupied. -/
def startOcc (s : Word n) : Prop := ∃ a ∈ s.val, a.val = 0

/-- The last site is occupied. -/
def endOcc (s : Word n) : Prop := ∃ a ∈ s.val, a.val + 1 = 2*n

instance (s : Word n) : Decidable (startOcc s) := by unfold startOcc; infer_instance
instance (s : Word n) : Decidable (endOcc s) := by unfold endOcc; infer_instance

/-- The bonds with an empty site on the left and an occupied site on the right. -/
def ascents (s : Word n) : Finset (Fin (2*n-1)) :=
  univ.filter fun j => left j ∉ s.val ∧ right j ∈ s.val

/-- The least number of inversions of a word with `k` domain walls (`H(k)` of the paper):
`q(q+1)/2`, plus `n - q` when `k` is even, where `q = ⌊k/2⌋`. -/
def runBound (n k : ℕ) : ℕ := (k/2) * (k/2+1) / 2 + if k % 2 = 0 then n - k/2 else 0

/-- `runBound n (domainWallCount s)` written with the ascents and the two end sites. -/
def ascBound (s : Word n) : ℤ :=
  (((ascents s).card * ((ascents s).card + 1) / 2 : ℕ) : ℤ)
    + (if (startOcc s ↔ endOcc s) then (n : ℤ) - (ascents s).card else 0)
    - (if ¬ startOcc s ∧ endOcc s then ((ascents s).card : ℤ) else 0)

/-- The hopping matrix with rational entries: minus the number of bonds whose exchange maps
`s` to `s'`. It is the matrix `K` of the paper (`H = K + (x/2) W`). -/
def hopQ (n : ℕ) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun s s' => -((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : ℚ)

/-! ### Mode words: pairs, singles, doubles

A word is also read as a set of mode labels. For a pairing `p`, the labels `p (i, true)` and
`p (i, false)` carry the modes `i+1` and `2n-i`; their nodes `2 cos` are opposite. -/

/-- The other label of the same pair. -/
def partner (p : Pairing n) (a : Fin (2*n)) : Fin (2*n) := p ((p.symm a).1, !(p.symm a).2)

/-- The pair of a label. -/
def pairOf (p : Pairing n) (a : Fin (2*n)) : Fin n := (p.symm a).1

/-- The labels of `w` whose partner is not in `w`. -/
def singles (p : Pairing n) (w : Word n) : Finset (Fin (2*n)) :=
  w.val.filter fun a => partner p a ∉ w.val

/-- The pairs with both labels in `w`. -/
def doubles (p : Pairing n) (w : Word n) : Finset (Fin n) :=
  univ.filter fun i => p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val

/-- The pairs with both labels or no label in `w`. -/
def freePairs (p : Pairing n) (w : Word n) : Finset (Fin n) :=
  univ.filter fun i => (p (i, true) ∈ w.val ↔ p (i, false) ∈ w.val)

/-- Rank of a pair among the free pairs of `w`. -/
def freeRank (p : Pairing n) (w : Word n) (i : Fin n) : ℕ := ((freePairs p w).filter (· < i)).card

/-- Rank of a pair among the doubles of `w`. -/
def dblRank (p : Pairing n) (w : Word n) (i : Fin n) : ℕ := ((doubles p w).filter (· < i)).card

/-- Rank of a label among the singles of `w`. -/
def sglRank (p : Pairing n) (w : Word n) (a : Fin (2*n)) : ℕ := ((singles p w).filter (· < a)).card

/-- The degree attached to the label `a` of the word `w`: the rank for a single; for a double
pair, `k + 2 (rank among the free pairs)` on its first label and `k + 2 (rank among the doubles)
+ 1` on its second label, where `k` is the number of singles. -/
def rowDeg (p : Pairing n) (w : Word n) (a : Fin (2*n)) : ℕ :=
  if partner p a ∈ w.val then
    (singles p w).card +
      (if (p.symm a).2 then 2 * freeRank p w (pairOf p a) else 2 * dblRank p w (pairOf p a) + 1)
  else sglRank p w a

/-- The total degree of the word. With `b` doubles its mean over a group is
`b² + n(n-1)/2`. -/
def degSum (p : Pairing n) (w : Word n) : ℕ := ∑ a ∈ w.val, rowDeg p w a

/-- The node `2 cos` of a mode label. -/
def node (p : Pairing n) (a : Fin (2*n)) : ℝ := 2 * cos (phase (2*n+1) (number p a))

/-- The value of the mode at the first site. -/
def lead (p : Pairing n) (a : Fin (2*n)) : ℝ := wave (2*n+1) (number p a) 1

/-- The polynomial vanishing at the nodes of the singles. -/
def Rpoly (p : Pairing n) (w : Word n) : ℝ[X] := ∏ a ∈ singles p w, (X - C (node p a))

/-- The polynomial attached to the label `a` of `w`: `X ^ rank` for a single,
`R X^(2 rank)` and `R X^(2 rank + 1)` on the two labels of a double pair. -/
def rowPoly (p : Pairing n) (w : Word n) (a : Fin (2*n)) : ℝ[X] :=
  if partner p a ∈ w.val then Rpoly p w * X ^ (rowDeg p w a - (singles p w).card)
  else X ^ rowDeg p w a

/-- A generalized Vandermonde minor: exponents `e i`, `i ∈ I`, in the rows and nodes `x j`,
`j ∈ J`, in the columns, both listed in increasing order of their labels. It is `0` when the two
sets have different sizes. -/
def gvDet {κ : Type*} [LinearOrder κ] (x : κ → ℝ) (e : κ → ℕ) (I J : Finset κ) : ℝ :=
  if h : J.card = I.card then
    (Matrix.of fun r l : Fin I.card => x (J.orderEmbOfFin h l) ^ e (I.orderEmbOfFin rfl r)).det
  else 0

/-! ### The transfer matrix in gate form -/

section gates
variable {R : Type*} [CommRing R] {L : ℕ}

/-- Configurations of the auxiliary site `0` and the chain sites `1, …, L`: the set of
occupied sites. -/
abbrev Conf (L : ℕ) := Finset (Fin (L+1))

/-- Exchange the contents of the sites `j` and `j+1`. -/
def bondFlip (j : Fin L) (S : Conf L) : Conf L :=
  S.map (Equiv.swap j.castSucc j.succ).toEmbedding

/-- The gate on the bond `(j, j+1)`: weight `a` on a parallel pair; an antiparallel pair stays
with weight `c` and is exchanged with weight `b`. -/
def gate (a b c : R) (j : Fin L) : Matrix (Conf L) (Conf L) R :=
  Matrix.of fun S' S =>
    if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then a else c)
    else if S' = bondFlip j S then b else 0

/-- The product of the gates along the chain, the gate of the bond `(0, 1)` first. -/
def row (a b c : R) : Matrix (Conf L) (Conf L) R := (List.ofFn fun j : Fin L => gate a b c j).prod

/-- The double row: the row followed by its transpose. -/
def doubleRow (a b c : R) : Matrix (Conf L) (Conf L) R := row a b c * (row a b c).transpose

/-- A chain configuration, with the auxiliary site empty. -/
def lift {M : ℕ} (s : Sector L M) : Conf L := s.val.map (Fin.succEmb L)

/-- The double-row transfer matrix: the partial trace of the double row over the auxiliary
site, restricted to a sector. With `a = 1`, `b = t` and `c² = 1 - x t + t²` it is the matrix
`A(t)` of the paper. -/
def transfer {M : ℕ} (a b c : R) : Matrix (Sector L M) (Sector L M) R :=
  Matrix.of fun s' s => doubleRow a b c (lift s') (lift s)
    + doubleRow a b c (insert 0 (lift s')) (insert 0 (lift s))

/-- The one-particle matrix of a gate. -/
def C1 (b c : R) (j : Fin L) : Matrix (Fin (L+1)) (Fin (L+1)) R :=
  Matrix.of fun r r' =>
    if r = r' then (if r = j.castSucc ∨ r = j.succ then c else 1)
    else if (r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc) then b else 0

/-- The one-particle matrix of the row. -/
def G1 (b c : R) : Matrix (Fin (L+1)) (Fin (L+1)) R := (List.ofFn fun j : Fin L => C1 b c j).prod

/-- The one-particle matrix of the double row. -/
def V1 (b c : R) : Matrix (Fin (L+1)) (Fin (L+1)) R := G1 b c * (G1 b c).transpose

/-- The exterior product of the columns of `Ξ`, as a function on configurations: the minor of
`Ξ` on the rows of `S`, and `0` unless `S` has as many sites as `Ξ` has columns. -/
def wedge {m : ℕ} (Ξ : Matrix (Fin (L+1)) (Fin m) R) (S : Conf L) : R :=
  if h : S.card = m then (Ξ.submatrix (S.orderEmbOfFin h) id).det else 0

end gates

/-! ### The transfer matrix of the paper and its coefficients -/

/-- `κ = 1 - x t + t²` in `ℚ[x][t]`: the value of `c²`. -/
def kappa : ℚ[X][X] := 1 - C X * X + X ^ 2

/-- The transfer matrix with weights `1, t, c` over `ℚ[x][t][c]`. -/
def transferUniv (n : ℕ) : Matrix (Word n) (Word n) ℚ[X][X][X] :=
  transfer (L := 2*n) (M := n) 1 (C X) X

/-- The transfer matrix of the paper: `c` is eliminated with `c² = κ` (the entries of
`transferUniv` are even in `c`). Entries are polynomials in `t` over `ℚ[x]`, `x = 2Δ`. -/
def transferPoly (n : ℕ) : Matrix (Word n) (Word n) ℚ[X][X] :=
  (transferUniv n).map fun q => (Polynomial.contract 2 q).eval kappa

/-- The coefficient matrices `A_j` of the paper: `A(t) = ∑ A_j t^j`. -/
def transferCoeff (n j : ℕ) : Matrix (Word n) (Word n) ℚ[X] :=
  (transferPoly n).map fun q => q.coeff j

/-! ### The joint algebra, its saturated order, and `M` -/

section order
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial matrices lying in a subalgebra of matrices over `ℚ(x)`: the intersection of
the subalgebra with the matrices over `ℚ[x]`. -/
def orderOf (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ))) :
    Submodule ℚ[X] (Matrix ι ι ℚ[X]) where
  carrier := {B | B.map (algebraMap ℚ[X] (RatFunc ℚ)) ∈ A}
  add_mem' := by
    intro B B' hB hB'
    have h : (B + B').map (algebraMap ℚ[X] (RatFunc ℚ)) =
        B.map (algebraMap ℚ[X] (RatFunc ℚ)) + B'.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
      ext i j
      simp
    simpa [h] using A.add_mem hB hB'
  zero_mem' := by
    have h : (0 : Matrix ι ι ℚ[X]).map (algebraMap ℚ[X] (RatFunc ℚ)) = 0 := by
      ext i j
      simp
    simpa [h] using A.zero_mem
  smul_mem' := by
    intro q B hB
    have h : (q • B).map (algebraMap ℚ[X] (RatFunc ℚ)) =
        (algebraMap ℚ[X] (RatFunc ℚ) q) • B.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
      ext i j
      simp
    simpa [h] using A.smul_mem hB (algebraMap ℚ[X] (RatFunc ℚ) q)

/-- The determinant of the trace form on a family of matrices. -/
def traceGram {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Type*} [CommRing S]
    (B : κ → Matrix ι ι S) : S :=
  (Matrix.of fun i j => (B i * B j).trace).det

end order

/-- The generic joint algebra: the algebra over `ℚ(x)` generated by the coefficient matrices
of the transfer matrix. -/
def jointAlgebra (n : ℕ) : Subalgebra (RatFunc ℚ) (Matrix (Word n) (Word n) (RatFunc ℚ)) :=
  Algebra.adjoin (RatFunc ℚ)
    (Set.range fun j : ℕ => (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)))

/-- The saturated order: the polynomial matrices over `ℚ[x]` in the generic joint algebra. -/
def order (n : ℕ) : Submodule ℚ[X] (Matrix (Word n) (Word n) ℚ[X]) := orderOf (jointAlgebra n)

/-- A basis of the saturated order over the principal ideal domain `ℚ[x]`. -/
def orderBasis (n : ℕ) :
    Σ m : ℕ, Module.Basis (Fin m) ℚ[X] (order n) :=
  Submodule.basisOfPid (Matrix.stdBasis ℚ[X] (Word n) (Word n)) (order n)

/-- The trace determinant of the saturated order, for the chosen basis. -/
def tracePoly (n : ℕ) : ℚ[X] :=
  traceGram fun i => (((orderBasis n).2 i : order n) : Matrix (Word n) (Word n) ℚ[X])

/-- `M`: the degree of the trace determinant of the saturated order. -/
def M (n : ℕ) : ℕ := (tracePoly n).natDegree

/-- First half of the finite-chain fact of the paper: the coefficient matrices commute. -/
def CoeffCommute (n : ℕ) : Prop :=
  ∀ i j : ℕ, Commute (transferCoeff n i) (transferCoeff n j)

/-- Second half: the generic joint algebra has dimension `D` over `ℚ(x)`, that is, the
transfer matrices have `D` distinct joint characters generically. -/
def FullRank (n : ℕ) : Prop :=
  Module.finrank (RatFunc ℚ) (jointAlgebra n) = (2*n).choose n

/-! ### The free point -/

/-- `s = t/(1+t²)`. -/
def sOf (t : ℝ) : ℝ := t / (1 + t ^ 2)

/-- The one-mode factor of the transfer matrix at the free point. -/
def mu (t y : ℝ) : ℝ := (1 + sOf t * y) / (1 - sOf t * y)

end XXZ.Step37

import Mathlib
import XXZ.Step37Defs
import XXZ.Step37RealBasis
import XXZ.Step37Observe
import XXZ.Step37Degree
import XXZ.Step37FreePoint
import XXZ.Step37Group

/-! Step 37. Assembling the degree bound.

`M_ge_observed`: under the two finite-chain hypotheses, for every pairing `p` and every function
`Hh` with `Hh (domainWallCount s) ≤ posSum s` there is a choice `τ` of observed words, of total
position sum at most `∑ q, degSum p q`, such that
`2 * (∑ s, Hh (domainWallCount s) - ∑ i, posSum (τ i)) ≤ M n`.

The proof composes
* `exists_real_family` (the real basis of the saturated order),
* `exists_free_point` and `order_commute_transfer` (the transfer matrix at the free point is
  diagonal in the Slater frame and commutes with the values at `x = 0` of the basis),
* `group_rank` (the key rank theorem),
* `exists_observation` (the choice of the observed words),
* `natDegree_traceGram_ge` (the abstract degree theorem). -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-- The values at `x = 0` of a family of symmetric polynomial matrices are symmetric. -/
theorem asm_eval_transpose {ι : Type*} (B : ι → Matrix ι ι ℝ[X])
    (sym : ∀ j, (B j).transpose = B j) (j : ι) :
    ((B j).map (Polynomial.eval (0 : ℝ))).transpose = (B j).map (Polynomial.eval (0 : ℝ)) := by
  rw [← Matrix.transpose_map, sym j]

/-- The values at `x = 0` of a commuting family of polynomial matrices commute. -/
theorem asm_eval_comm {ι : Type*} [Fintype ι] (B : ι → Matrix ι ι ℝ[X])
    (comm : ∀ i j, B i * B j = B j * B i) (i j : ι) :
    (B i).map (Polynomial.eval (0 : ℝ)) * (B j).map (Polynomial.eval (0 : ℝ))
      = (B j).map (Polynomial.eval (0 : ℝ)) * (B i).map (Polynomial.eval (0 : ℝ)) := by
  rw [← deg_map_mul, ← deg_map_mul, comm i j]

/-- The polynomial determinant of the observations does not vanish when its value at `0` does
not. -/
theorem asm_obs_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Matrix ι ι ℝ[X])
    (y : ι → ι → ℝ) (τ : ι → ι)
    (h : (Matrix.of fun i j => ∑ s, ((B j).map (Polynomial.eval (0 : ℝ))) (τ i) s * y i s :
        Matrix ι ι ℝ).det ≠ 0) :
    (Matrix.of fun i j => ∑ s, B j (τ i) s * C (y i s) : Matrix ι ι ℝ[X]).det ≠ 0 := by
  intro h0
  apply h
  rw [← deg_eval_obs B y τ 0, h0, Polynomial.eval_zero]

/-- **The degree of the trace determinant is bounded below by the observed count.** -/
theorem M_ge_observed (n : ℕ) (hn : 1 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) (p : Pairing n)
    (Hh : ℕ → ℕ) (run : ∀ s : Word n, Hh (domainWallCount s) ≤ posSum s) :
    ∃ τ : Word n → Word n, (∑ i, posSum (τ i) ≤ ∑ q : Word n, degSum p q) ∧
      2 * ((∑ s : Word n, Hh (domainWallCount s)) - ∑ i, posSum (τ i)) ≤ M n := by
  -- the real family
  obtain ⟨Bq, hmem, hsym, hcomm, hH, hdeg, hgram⟩ := exists_real_family n hn h1 h2
  -- the free point
  obtain ⟨t, c, lam, hc, hTΦ, hsep⟩ := exists_free_point p
  -- the key rank theorem
  obtain ⟨e, he, hZ⟩ := group_rank p
  -- the observed words
  obtain ⟨y, τ, hdet, hsum⟩ := exists_observation
    (fun j : Word n => ((Bq j).map realMap).map (Polynomial.eval (0 : ℝ)))
    (asm_eval_transpose (fun j : Word n => (Bq j).map realMap) hsym)
    (asm_eval_comm (fun j : Word n => (Bq j).map realMap) hcomm) hgram
    (slaterMatrix p)
    (transfer (L := 2*n) (M := n) 1 (t : ℝ) c : Matrix (Word n) (Word n) ℝ)
    (slater_orthogonal p)
    (fun j => order_commute_transfer n h1 (hmem j) (t : ℝ) c hc)
    lam hTΦ (singles p) hsep posSum (degSum p) e he hZ
  refine ⟨τ, hsum, ?_⟩
  -- the abstract degree theorem
  have key := natDegree_traceGram_ge (realK n) (fun s : Word n => domainWallCount s) posSum Hh
    (fun j : Word n => (Bq j).map realMap) y τ (fun s s' h => realK_hop n h) run hsym hcomm hH
    (asm_obs_ne_zero (fun j : Word n => (Bq j).map realMap) y τ hdet)
  exact key.trans_eq hdeg

end XXZ.Step37

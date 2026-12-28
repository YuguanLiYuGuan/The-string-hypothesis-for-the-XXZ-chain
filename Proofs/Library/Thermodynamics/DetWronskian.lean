import XXZ.PhaseFourDetArguments

/-! Step 65 (1). The identity for the two columns is polynomial in the
free coefficients, so it also holds off the homogeneous fibre. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Det
open Step37.FcWronskian
open Polynomial (aeval aeval_X aeval_C)
variable {z : ℂ} {Y a b : S}

theorem reduce_aeval (hs : aeval Y (argSum z) = a + b)
    (hp : aeval Y (argProd z) = a * b) (n : ℕ) (c : ℂ) (u : Fin n → ℂ) :
    aeval a (input n c u) =
      aeval Y (reduce z n c u).1 * a + aeval Y (reduce z n c u).2 := by
  induction n with
  | zero => simp [input,reduce]
  | succ n ih =>
    simp only [input,reduce,map_add,map_mul,map_sub,aeval_C,aeval_X,hs,hp,
      ih (fun i => u i.succ)]
    ring

theorem wron (hs : aeval Y (argSum z) = a + b)
    (hp : aeval Y (argProd z) = a * b)
    {M : S} (hd : a - b = 2 * M * (1 + Y)) (n : ℕ) (x : Index n → ℂ) :
    Odd.bracket (aeval b (Q n x)) (aeval b (T n x) - M * aeval b (Q n x))
      (aeval a (Q n x)) (aeval a (T n x) + M * aeval a (Q n x)) =
        2 * M * aeval Y (site n z x) := by
  have hs' := hs.trans (add_comm _ _)
  have hp' := hp.trans (mul_comm _ _)
  let q := reduce z n 1 (x ∘ Sum.inl)
  let t := reduce z n 0 (x ∘ Sum.inr)
  have pq : aeval Y (product z q) = aeval a (Q n x) * aeval b (Q n x) := by
    simp only [product,map_add,map_mul,map_pow,hs,hp,Q,reduce_aeval hs hp,reduce_aeval hs' hp',q]
    ring
  have pt : (a-b) * aeval Y (divided t q) =
      aeval b (Q n x) * aeval a (T n x) - aeval b (T n x) * aeval a (Q n x) := by
    simp only [T,Q,reduce_aeval hs hp,reduce_aeval hs' hp',divided,t,q,map_sub,map_mul]
    ring
  rw [hd] at pt
  change _ = 2*M*aeval Y (product z q + (1 + Polynomial.X)*divided t q)
  rw [map_add,pq,map_mul,map_add,map_one,aeval_X,Odd.bracket]
  linear_combination -pt

variable (z) {n : ℕ}
def P (x : Index n → ℂ) := aeval (plus z) (Q n x)
def R (x : Index n → ℂ) := aeval (plus z) (T n x) + m z * P z x

theorem flip_P (x : Index n → ℂ) : Odd.flip (P z x) = aeval (Odd.flip (plus z)) (Q n x) :=
  flip_aeval _ _

theorem flip_R (x : Index n → ℂ) :
    Odd.flip (R z x) = aeval (Odd.flip (plus z)) (T n x) -
        m z * aeval (Odd.flip (plus z)) (Q n x) := by
  rw [R,map_add,flip_aeval,map_mul,flip_P,m,map_mul,flip_C,flip_X,mul_neg,neg_mul,sub_eq_add_neg]

theorem column (x : Index n → ℂ) :
    Odd.bracket (Odd.flip (P z x)) (Odd.flip (R z x)) (P z x) (R z x) =
      2 * m z * aeval (y z) (site n z x) := by
  rw [flip_P,flip_R]
  exact wron (shifted_sum z) (shifted_prod z) (shifted_diff z) n x

end XXZ.Step65.Det

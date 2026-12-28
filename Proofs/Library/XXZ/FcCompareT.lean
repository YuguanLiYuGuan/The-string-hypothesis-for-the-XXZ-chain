import XXZ.FcRecovery
import XXZ.FcWronskianExpr

/-! The descending comparison in (F). At stage j subtract the site
polynomial computed from Q and the already known coefficients of T.
Only one coefficient of the difference is needed. -/
noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

variable {n : ℕ}

theorem reduce_sub (z : ℂ) (n : ℕ) (u v : Fin n → ℂ) :
    reduce z n 0 u - reduce z n 0 v = reduce z n 0 (u-v) := by
  induction n with
  | zero => simp [reduce]; rfl
  | succ n ih =>
    have he := ih (fun k => u k.succ) (fun k => v k.succ)
    change _ = reduce z n 0 (fun k => (u-v) k.succ) at he
    rw [reduce, reduce, reduce, ← he]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub] <;> ring

/-- Keep all of Q and just the part of T above j. -/
def above (j : Fin n) (w : Index n → ℂ) : Index n → ℂ :=
  Sum.elim (w ∘ Sum.inl) (fun k => if j < k then w (.inr k) else 0)

def remainderT (j : Fin n) (w : Index n → ℂ) : Fin n → ℂ :=
  (w ∘ Sum.inr) - (above j w ∘ Sum.inr)

theorem remainderT_high (j : Fin n) (w : Index n → ℂ) (k : Fin n) (h : j < k) :
    remainderT j w k = 0 := by simp [remainderT, above, h]

theorem remainderT_at (j : Fin n) (w : Index n → ℂ) :
    remainderT j w j = w (.inr j) := by simp [remainderT, above]

theorem site_sub_above (z : ℂ) (j : Fin n) (w : Index n → ℂ) :
    site n z w - site n z (above j w) =
      (1+X) * divided (reduce z n 0 (remainderT j w)) (reduce z n 1 (w ∘ Sum.inl)) := by
  have he : above j w ∘ Sum.inl = w ∘ Sum.inl := rfl
  simp only [site, he, remainderT, ← reduce_sub, divided, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Input variables are site coefficients, transfer values, Q and the
higher coefficients of T, in this order. -/
abbrev TArgs (β : Type*) (j : Fin n) :=
  ((Index n ⊕ β) ⊕ Fin n) ⊕ {k : Fin n // j < k}

def aboveExpr {β : Type*} (j : Fin n) : Index n → FcExpr (TArgs β j) :=
  Sum.elim (fun i => .var (.inl (.inr i)))
    (fun k => if h : j < k then .var (.inr ⟨k,h⟩) else .const 0)

def tExpr {β : Type*} (z : ℂ) (j : Fin n) : FcExpr (TArgs β j) :=
  .add (.var (.inl (.inl (.inl (.inr j)))))
    (.mul (.const (-1)) ((expressions n z (.inr j)).subst (aboveExpr j)))

theorem tExpr_eval {β : Type*} (z : ℂ) (j : Fin n) (w : Index n → ℂ)
    (y : Index n → ℂ) (τ : β → ℂ) (he : mapCoeff n z w = y) :
    (tExpr z j).eval (Sum.elim (Sum.elim (Sum.elim y τ) (fun k => w (.inl k)))
      (fun k => w (.inr k.val))) =
      ((1+X) * divided (reduce z n 0 (remainderT j w))
        (reduce z n 1 (w ∘ Sum.inl))).coeff (n+j.val) := by
  let b : TArgs β j → ℂ := Sum.elim (Sum.elim (Sum.elim y τ) (fun k => w (.inl k)))
    (fun k => w (.inr k.val))
  have ha : (fun i => (aboveExpr j i).eval b) = above j w := by
    funext i
    rcases i with i | k
    · rfl
    · by_cases hk : j < k <;> simp [aboveExpr, above, hk, FcExpr.eval, b]
  change (tExpr z j).eval b = _
  rw [← site_sub_above, coeff_sub, tExpr, FcExpr.eval, FcExpr.eval, FcExpr.eval,
    FcExpr.eval, FcExpr.eval_subst, ha, ← mapCoeff_eq]
  change y (.inr j) + (-1) * mapCoeff n z (above j w) (.inr j) = _
  rw [← he, neg_one_mul, ← sub_eq_add_neg]
  rfl

end XXZ.Step37.FcWronskian

import XXZ.FcPivots
import XXZ.FcDifferential

/-! Descending coefficient recovery in the transfer relation and (F)
(finite.tex, line 56). Both polynomial recursions remain hypotheses.
The resulting expressions are uniform over all the given scalar inputs. -/
noncomputable section
namespace XXZ.Step37

variable {n : ℕ} {σ α β : Type*}

/-- A polynomial expression in polynomials is again a polynomial expression.
The ordering of the factors is retained. -/
def FcExpr.subst (p : FcExpr β) (f : β → FcExpr α) : FcExpr α :=
  match p with
  | .const a => .const a
  | .var i => f i
  | .add q r => .add (q.subst f) (r.subst f)
  | .mul q r => .mul (q.subst f) (r.subst f)

theorem FcExpr.eval_subst (p : FcExpr β) (f : β → FcExpr α) (a : α → ℂ) :
    (p.subst f).eval a = p.eval (fun i => (f i).eval a) := by
  induction p <;> simp_all only [FcExpr.subst, FcExpr.eval]

/-- The data b may include both site coefficients and transfer values.
In the second recursion all of Q is already known. -/
structure FcRecursions (η : ℝ) (b : σ → α → ℂ) (x : σ → Fin n ⊕ Fin n → ℂ) : Prop where
  q : ∀ j : Fin n, ∃ p : FcExpr (α ⊕ {k : Fin n // j < k}), ∀ y,
    p.eval (Sum.elim (b y) (fun k => x y (.inl k.val))) =
      (fcQPivot (Real.exp η) j : ℂ) * x y (.inl j)
  t : ∀ j : Fin n, ∃ p : FcExpr ((α ⊕ Fin n) ⊕ {k : Fin n // j < k}), ∀ y,
    p.eval (Sum.elim (Sum.elim (b y) (fun i => x y (.inl i))) (fun k => x y (.inr k.val))) =
      (fcTPivot (Real.exp η) j : ℂ) * x y (.inr j)

private theorem fc_recover_desc (b : σ → α → ℂ) (c : σ → β → ℂ)
    (v : σ → Fin n → ℂ) (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0)
    (f : β → FcExpr α) (hf : ∀ y i, (f i).eval (b y) = c y i)
    (h : ∀ j : Fin n, ∃ p : FcExpr (β ⊕ {k : Fin n // j < k}), ∀ y,
      p.eval (Sum.elim (c y) (fun k => v y k.val)) = (d j : ℂ) * v y j) :
    ∀ j, ∃ p : FcExpr α, ∀ y, p.eval (b y) = v y j := by
  intro j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    choose g hg using fun k : {k : Fin n // j < k} => ih k.val k.property
    obtain ⟨p,hp⟩ := h j
    refine ⟨.mul (.const (d j : ℂ)⁻¹) (p.subst (Sum.elim f g)), ?_⟩
    intro y
    have he : (fun i => (Sum.elim f g i).eval (b y)) =
        Sum.elim (c y) (fun k => v y k.val) := by
      funext i
      cases i with
      | inl i => exact hf y i
      | inr k => exact hg k y
    rw [FcExpr.eval, FcExpr.eval, FcExpr.eval_subst, he, hp,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hd j))]

/-- Both descending comparisons use nonzero pivots for positive η.
No uniformity of the individual preimages x is required. -/
theorem fc_recover {η : ℝ} {b : σ → α → ℂ} {x : σ → Fin n ⊕ Fin n → ℂ}
    (hη : 0 < η) (h : FcRecursions η b x) :
    ∃ p : Fin n ⊕ Fin n → FcExpr α, ∀ y j, (p j).eval (b y) = x y j := by
  have hκ := Real.one_lt_exp_iff.mpr hη
  choose Q hQ using fc_recover_desc b b (fun y j => x y (.inl j))
    (fcQPivot (Real.exp η)) (fcQPivot_ne hκ) FcExpr.var (fun _ _ => rfl) h.q
  have hQ' : ∀ y i, (Sum.elim FcExpr.var Q i).eval (b y) =
      Sum.elim (b y) (fun j => x y (.inl j)) i := by
    intro y i
    cases i with
    | inl i => rfl
    | inr i => exact hQ i y
  choose T hT using fc_recover_desc b (fun y => Sum.elim (b y) (fun j => x y (.inl j)))
    (fun y j => x y (.inr j)) (fcTPivot (Real.exp η)) (fcTPivot_ne hκ)
    (Sum.elim FcExpr.var Q) hQ' h.t
  refine ⟨Sum.elim Q T, ?_⟩
  intro y j
  cases j with
  | inl i => exact hQ i y
  | inr i => exact hT i y

end XXZ.Step37


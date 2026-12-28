import XXZ.FcRecoverFunctions
import XXZ.FcTransferLimit

/-! Downward comparison in Q. The index set of solutions may be infinite.
All observations used in the extraction are finite polynomial expressions
in the site coefficients, transfer values, and higher Q coefficients. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37.FcWronskian
variable {α : Type*} {n : ℕ}

def high (j : Fin n) (x : Index n → ℂ) :=
  input n 1 (fun k => if j < k then x (.inl k) else 0)

theorem split_Q (j : Fin n) (x : Index n → ℂ) :
    Q n x = high j x + low n x j := by
  ext i
  rw [coeff_add, Q, high, low]
  rcases lt_trichotomy i n with hi|hi|hi
  · let k : Fin n := ⟨i,hi⟩
    rw [input_low _ _ _ k, input_low _ _ _ k]
    rcases lt_trichotomy k j with hk|hk|hk
    · rw [ite_eq_right (not_lt.mpr hk.le), zero_add,
        input_low _ _ _ (⟨i,hk⟩ : Fin j.val)]
      rfl
    · rw [hk, ite_eq_right (lt_irrefl j), zero_add, show i = j.val from congrArg Fin.val hk, input_top]
      rfl
    · rw [ite_eq_left hk, input_high _ _ _ i hk, add_zero]
      rfl
  · subst i
    rw [input_top, input_top, input_high _ _ _ _ j.isLt, add_zero]
  · rw [input_high _ _ _ i hi, input_high _ _ _ i hi, input_high _ _ _ i (j.isLt.trans hi),
      add_zero]

abbrev Ray := {u : ℝ // 0 < u}
abbrev QArgs (j : Fin n) := (Index n ⊕ Ray) ⊕ {k : Fin n // j < k}

def readQ (j : Fin n) (y x : α → Index n → ℂ) (τ : Ray → α → ℂ) (a : α) :
    QArgs j → ℂ :=
  Sum.elim (Sum.elim (y a) (fun u => τ u a)) (fun k => x a (.inl k.val))

variable {x y : α → Index n → ℂ} {τ : Ray → α → ℂ} {η : ℝ}

private theorem high_seen (j : Fin n) (z : Ray → ℂ) :
    Observed (readQ j y x τ) (fun u a => (high j (x a)).eval (z u)) := by
  apply Observed.eval_input
  intro k
  by_cases h : j < k
  · simp only [ite_eq_left h]
    exact Observed.coord (readQ j y x τ) (.inr ⟨k,h⟩)
  · simp only [ite_eq_right h]
    exact Observed.scalar _ _

private theorem site_seen (j : Fin n)
    (hs : ∀ a, mapCoeff n (Complex.cosh η) (x a) = y a) (z : Ray → ℂ) :
    Observed (readQ j y x τ)
      (fun u a => (site n (Complex.cosh η) (x a)).eval (z u)) := by
  simp only [site_reconstruct, hs]
  apply Observed.eval_input
  intro i
  exact Observed.coord (readQ j y x τ) (.inl (.inl (finSumFinEquiv.symm i)))

def highObservations (j : Fin n) (η : ℝ) (x : α → Index n → ℂ) (τ : Ray → α → ℂ)
    (u : Ray) (a : α) : ℂ :=
  -(common n η u.val * rayScale η u.val ^ j.val) *
    remainderValue n η (x a) (τ u a) (high j (x a)) u.val

theorem high_seen_all (j : Fin n)
    (hs : ∀ a, mapCoeff n (Complex.cosh η) (x a) = y a)
    (hf : HasFiniteSpan τ) :
    Observed (readQ j y x τ) (highObservations j η x τ) := by
  let X := readQ j y x τ
  have hτ : Observed X τ := ⟨hf, fun u => ⟨.var (.inl (.inr u)), fun _ => rfl⟩⟩
  have ha : Observed X (fun u : Ray => fun a => betheA n (x a) η u.val) := by
    unfold betheA
    exact ((Observed.scalar X _).mul (site_seen j hs _)).div_const _
  have hd : Observed X (fun u : Ray => fun a => betheD n (x a) η u.val) := by
    simp only [betheD_eq]
    exact ((Observed.scalar X _).mul (site_seen j hs _)).div_const _
  unfold highObservations remainderValue
  apply Observed.mul (Observed.scalar X _)
  exact ((hτ.mul (high_seen j _)).sub (ha.mul (high_seen j _))).sub (hd.mul (high_seen j _))

private theorem opposite (j : Fin n) (u : ℝ) (w : Index n → ℂ) (t : ℂ)
    (ht : t * betheDenominator n w η u = betheNumerator n w η u) :
    -(common n η u * rayScale η u ^ j.val) *
        remainderValue n η w t (high j w) u =
      common n η u * rayScale η u ^ j.val * remainderValue n η w t (low n w j) u := by
  simp only [betheDenominator, betheNumerator, split_Q j w, eval_add] at ht
  unfold remainderValue
  linear_combination -(common n η u * rayScale η u ^ j.val) * ht

/-- Finite interpolation at positive spectral parameters, on all solutions at once. -/
theorem transfer_compare (hη : 0 < η)
    (hs : ∀ a, mapCoeff n (Complex.cosh η) (x a) = y a) (hf : HasFiniteSpan τ)
    (ht : ∀ a (u : Ray), τ u a * betheDenominator n (x a) η u.val =
      betheNumerator n (x a) η u.val) (j : Fin n) :
    ∃ p : FcExpr (QArgs j), ∀ a, p.eval (readQ j y x τ a) =
      (fcQPivot (Real.exp η) j : ℂ) * x a (.inl j) := by
  let u : ℝ → Ray := fun t => ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hu : ∀ᶠ t in atTop, (u t).val = t :=
    (eventually_ge_atTop (1 : ℝ)).mono (fun _ he => max_eq_left he)
  apply (high_seen_all j hs hf).extract u
  intro a
  have h := low_limit n (x a) hη (fun t => τ (u t) a) (by
    filter_upwards [hu] with t he
    simpa only [he] using ht a (u t)) j
  apply h.congr'
  filter_upwards [hu] with t he
  have h' := opposite j _ _ _ (ht a (u t))
  unfold highObservations
  rw [h', he]

end XXZ.Step37.FcWronskian

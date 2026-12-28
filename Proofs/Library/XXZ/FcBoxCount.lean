import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-! Count input and output monomials in the degree filtration of (F).
For positive weights w, pass from each ordinary exponent to its quotient
and remainder upon division by w. At most ∑ w units of extra ordinary
degree are needed to include every choice of remainders. -/

noncomputable section
open Finset Finsupp
namespace XXZ.Step37.WeightedMap

variable {σ : Type*}

/-- Number of monomials of weight at most m. Used for finite σ and
strictly positive weights, when the indexing set is finite. -/
def boxCount (w : σ → ℕ) (m : ℕ) :=
  Nat.card {d : σ →₀ ℕ // weight w d ≤ m}

theorem box_finite [Finite σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    Finite {d : σ →₀ ℕ // weight w d ≤ m} :=
  (finite_of_nat_weight_le w (fun i => (hw i).ne') m).to_subtype

variable [Fintype σ]

private abbrev Ordinary (σ : Type*) [Fintype σ] (m : ℕ) :=
  {d : σ → ℕ // ∑ i, d i ≤ m}

/-- The extra coordinate records the unused degree. -/
private def slack (σ : Type*) [Fintype σ] (m : ℕ) :
    Ordinary σ m ≃ {d : Option σ → ℕ // ∑ i, d i = m} where
  toFun d := ⟨fun i => i.elim (m - ∑ j, d.val j) d.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel d.property⟩
  invFun d := ⟨fun i => d.val (some i), by
    have h := d.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  left_inv _ := rfl
  right_inv d := by
    apply Subtype.ext
    funext i
    cases i with
    | some _ => rfl
    | none =>
      have h := d.property
      rw [Fintype.sum_option] at h
      exact Nat.sub_eq_of_eq_add h.symm

private theorem ordinary_card (σ : Type*) [Fintype σ] (m : ℕ) :
    Nat.card (Ordinary σ m) = (m + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Nat.card_congr (slack σ m), ← Nat.card_congr (Sym.equivNatSumOfFintype (Option σ) m),
    Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, Fintype.card_option,
    show Fintype.card σ + 1 + m - 1 = m + Fintype.card σ by omega,
    Nat.choose_symm_add]

private theorem ordinary_finite (σ : Type*) [Fintype σ] (m : ℕ) :
    Finite (Ordinary σ m) := by
  classical
  exact Finite.of_injective _ ((slack σ m).trans
    (Sym.equivNatSumOfFintype (Option σ) m).symm).injective

private abbrev WithRemainders (w : σ → ℕ) (m : ℕ) :=
  {d : σ →₀ ℕ // weight w d ≤ m} × ((i : σ) → Fin (w i))

private theorem card_remainders (w : σ → ℕ) (m : ℕ) :
    Nat.card (WithRemainders w m) = boxCount w m * ∏ i, w i := by
  rw [Nat.card_prod, Nat.card_pi]
  simp [boxCount, Nat.card_eq_fintype_card]

private def divide (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ)
    (a : Ordinary σ m) : WithRemainders w m :=
  (⟨equivFunOnFinite.symm (fun i => a.val i / w i), by
      rw [weight_eq_sum]
      refine le_trans (sum_le_sum fun i _ => ?_) a.property
      rw [smul_eq_mul]
      exact Nat.div_mul_le_self _ _⟩,
    fun i => ⟨a.val i % w i, Nat.mod_lt _ (hw i)⟩)

private def combine (w : σ → ℕ) (m : ℕ)
    (p : WithRemainders w m) : Ordinary σ (m + ∑ i, w i) :=
  ⟨fun i => p.1.val i * w i + (p.2 i).val, by
    rw [sum_add_distrib]
    apply Nat.add_le_add _ (sum_le_sum fun i _ => (p.2 i).isLt.le)
    simpa only [weight_eq_sum, smul_eq_mul] using p.1.property⟩

/-- Uniform two-sided bounds with the same leading coefficient. -/
theorem box_bounds (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    (m + Fintype.card σ).choose (Fintype.card σ) ≤ boxCount w m * ∏ i, w i ∧
    boxCount w m * ∏ i, w i ≤
      (m + (∑ i, w i) + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  have := box_finite w hw m
  have := ordinary_finite σ (m + ∑ i, w i)
  rw [← card_remainders, ← ordinary_card, ← ordinary_card]
  constructor
  · apply Nat.card_le_card_of_injective (divide w hw m)
    intro a b h
    apply Subtype.ext
    funext i
    have e := congrArg (fun p => (combine w m p).val i) h
    change a.val i / w i * w i + a.val i % w i = b.val i / w i * w i + b.val i % w i at e
    rwa [Nat.div_add_mod', Nat.div_add_mod'] at e
  · apply Nat.card_le_card_of_injective (combine w m)
    intro a b h
    have e (i : σ) : (a.1.val i, a.2 i) = (b.1.val i, b.2 i) := by
      have : NeZero (w i) := ⟨(hw i).ne'⟩
      apply (Nat.divModEquiv (w i)).symm.injective
      exact congrArg (fun p => p.val i) h
    exact Prod.ext (Subtype.ext (Finsupp.ext fun i => congrArg Prod.fst (e i)))
      (funext fun i => congrArg Prod.snd (e i))

end XXZ.Step37.WeightedMap

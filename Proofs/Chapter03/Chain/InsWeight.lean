import InsSum

/-! Factorization of an open path into the two boundary weights and
nearest-neighbour factors. Each site contributes the power of b from
its outgoing record. The rightmost record must be empty.
As in ProductWeight, the finite sums split at the first or last site.
We use Complex.exp_sum and Fin.sum_univ_succ from Mathlib 4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass

variable {n : ℕ}

def firstWeight (b z : ℂ) (s : Triple) : ℂ :=
  if s.1 = vacuum ∧ legal s then
    b ^ s.2.1.events.length * Complex.exp (if s.2.2 then z else 0)
  else 0

def edgeWeight (b z Δ : ℂ) (s t : Triple) : ℂ :=
  if legal s ∧ legal t then
    b ^ t.2.1.events.length *
      Complex.exp ((if t.2.2 then z else 0) - b * Δ * (interaction s t : ℂ))
  else 0

def finalWeight (s : Triple) : ℂ :=
  if legal s ∧ s.2.1 = vacuum then 1 else 0

theorem edgeWeight_lift (b z Δ : ℂ) (s t : Original.Triple) :
    edgeWeight b z Δ (lift s) (lift t) = link b Δ z s t := rfl

theorem ofBalanced_eq_vacuum (B : Record) : ofBalanced B = vacuum ↔ B = empty := by
  rw [vacuum_iff]
  exact ⟨fun h => Batch.record_inj h, fun h => by rw [h]; rfl⟩

theorem firstWeight_lift (b z : ℝ) (s : Original.Triple) :
    firstWeight b z (lift s) = (leftWeight b z s : ℂ) := by
  rw [firstWeight, legal_lift, show (lift s).1 = ofBalanced s.1 from rfl,
    ofBalanced_eq_vacuum]
  by_cases h : s.1 = empty ∧ Original.legal s
  · rw [ite_eq_left h, leftWeight, ite_eq_left h]
    cases hs : s.2.2 <;> simp [lift, ofBalanced, Complex.ofReal_exp, hs]
  · rw [ite_eq_right h, leftWeight, ite_eq_right h, Complex.ofReal_zero]

theorem finalWeight_lift (s : Original.Triple) :
    finalWeight (lift s) = (rightWeight s : ℂ) := by
  rw [finalWeight, legal_lift]
  simp [lift, ofBalanced_eq_vacuum, rightWeight, Set.indicator, apply_ite Complex.ofReal]

theorem weight_product (b z Δ : ℂ) (S : Fin (n+1) → Triple)
    (h₀ : (S 0).1 = vacuum) (hl : ∀ i, legal (S i)) :
    firstWeight b z (S 0) *
      (∏ i : Fin n, edgeWeight b z Δ (S i.castSucc) (S i.succ)) =
    b ^ (∑ i, (S i).2.1.events.length) *
      Complex.exp ((∑ i, if (S i).2.2 then z else 0) -
        b * Δ * ∑ i : Fin n, (interaction (S i.castSucc) (S i.succ) : ℂ)) := by
  have he (i : Fin n) :
      edgeWeight b z Δ (S i.castSucc) (S i.succ) =
        b ^ (S i.succ).2.1.events.length *
          Complex.exp ((if (S i.succ).2.2 then z else 0) -
            b * Δ * (interaction (S i.castSucc) (S i.succ) : ℂ)) :=
    ite_eq_left ⟨hl _, hl _⟩
  simp_rw [he]
  rw [firstWeight, ite_eq_left ⟨h₀, hl 0⟩, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Fin.sum_univ_succ (fun i => (S i).2.1.events.length),
    Fin.sum_univ_succ (fun i => if (S i).2.2 then z else 0), pow_add,
    add_sub_assoc, Complex.exp_add]
  ring

theorem weight_product_zero (b z Δ : ℂ) (S : Fin (n+1) → Triple)
    (h : ¬∀ i, legal (S i)) :
    firstWeight b z (S 0) *
      (∏ i : Fin n, edgeWeight b z Δ (S i.castSucc) (S i.succ)) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hi
    simp [firstWeight, hi]
  · intro hi
    have hz : edgeWeight b z Δ (S j.castSucc) (S j.succ) = 0 :=
      ite_eq_right fun h => hi h.2
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]

theorem exponentOn_eq (b z Δ : ℝ) (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord) :
    (exponentOn b z Δ y B : ℂ) =
      -(z : ℂ) * ((n+1 : ℕ) : ℂ) / 2 +
        ((∑ i, if (recordSite y (records B) i).2.2 then (z : ℂ) else 0) -
        (b : ℂ) * Δ * ∑ i : Fin n, (interaction (recordSite y (records B) i.castSucc)
          (recordSite y (records B) i.succ) : ℂ)) := by
  have hc (i : Fin n) : wallCost y (records B) i.castSucc =
      interaction (recordSite y (records B) i.castSucc) (recordSite y (records B) i.succ) := by
    rw [wallCost, dite_eq_left (show i.castSucc.val+1 < n+1 from Nat.succ_lt_succ i.isLt)]
    rfl
  have he : wallCost y (records B) (Fin.last n) = 0 := by simp [wallCost]
  have hz (i : Fin (n+1)) :
      (if (recordSite y (records B) i).2.2 then (z : ℂ) else 0) =
        (z : ℂ) * (occupation y i : ℂ) := by
    cases h : y i <;> simp [occupation, recordSite, h]
  rw [exponentOn, Fin.sum_univ_castSucc (wallCost y (records B)), he, add_zero]
  simp_rw [hc, hz]
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- Both endpoints and all records are arbitrary. In particular, the
identity also holds for one site and for zero hopping amplitude. -/
theorem amplitude_factorization (b z Δ : ℝ) (x y : Bits (n+1))
    (B : Fin (n+1) → UnrestrictedRecord) :
    (amplitude b z Δ x y B : ℂ) =
      Complex.exp (-(z : ℂ) * ((n+1 : ℕ) : ℂ) / 2) *
        firstWeight b z (recordSite y (records B) 0) *
        (∏ i : Fin n, edgeWeight b z Δ (recordSite y (records B) i.castSucc)
          (recordSite y (records B) i.succ)) *
        finalWeight (recordSite y (records B) (Fin.last n)) *
        (if (fun i => terminal (recordSite y (records B) i)) = x then 1 else 0) := by
  let S := recordSite y (records B)
  rw [amplitude, mul_assoc (Complex.exp _) (firstWeight _ _ _)]
  by_cases ht : (fun i => terminal (S i)) = x
  case neg =>
    have hn : ¬Accept x y B := fun h => ht (funext fun i => (h.2 i).2)
    rw [ite_eq_right hn, ite_eq_right ht, mul_zero, Complex.ofReal_zero]
  rw [ite_eq_left ht, mul_one]
  by_cases hr : records B (n+1) = vacuum
  case neg =>
    have hn : ¬Accept x y B := fun h => hr h.1
    have hz : finalWeight (S (Fin.last n)) = 0 := ite_eq_right fun h => hr h.2
    rw [ite_eq_right hn, hz, mul_zero, Complex.ofReal_zero]
  by_cases hl : ∀ i, legal (S i)
  · have ha : Accept x y B := ⟨hr, fun i => ⟨hl i, congrFun ht i⟩⟩
    have hlast : finalWeight (S (Fin.last n)) = 1 := ite_eq_left ⟨hl _, hr⟩
    have hcount : ∑ i, (S i).2.1.events.length = count B := by
      exact Finset.sum_congr rfl fun i _ => by simp [S, recordSite]
    rw [ite_eq_left ha, hlast, mul_one, weight_product _ _ _ S rfl hl, hcount,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, exponentOn_eq,
      Complex.exp_add, mul_left_comm]
  · have hn : ¬Accept x y B := fun h => hl fun i => (h.2 i).1
    rw [ite_eq_right hn, weight_product_zero _ _ _ S hl, mul_zero, zero_mul,
      Complex.ofReal_zero]

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end

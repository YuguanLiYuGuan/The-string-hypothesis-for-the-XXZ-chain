import XXZ.PhaseThreeWindowPairs

/-! Step 61 fixed, §1. Count the words with exactly b doubly occupied
pairs. Fixing the set T of 2b pairs which are empty or doubly occupied
leaves the choices of b doubles in T and a sign on every pair outside T. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n b : ℕ}

private def signsTrue (p : Pairing n) (w : Word n) : Finset (Fin n) :=
  univ.filter fun i => p (i, true) ∈ w.val ∧ p (i, false) ∉ w.val

private lemma pair_labels_ext (p : Pairing n) {w v : Word n}
    (hf : freePairs p w = freePairs p v) (hd : doubles p w = doubles p v)
    (hs : signsTrue p w = signsTrue p v) : w = v := by
  apply Subtype.ext
  ext a
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  have f := Finset.ext_iff.mp hf i
  have d := Finset.ext_iff.mp hd i
  have s := Finset.ext_iff.mp hs i
  simp only [mem_freePairs, mem_doubles, signsTrue, mem_filter, mem_univ, true_and] at f d s
  cases c <;> tauto

private lemma build_pair_labels (p : Pairing n) (T D S : Finset (Fin n))
    (hD : D ⊆ T) (hS : S ⊆ Tᶜ) (hc : T.card = 2 * D.card) :
    ∃ w : Word n, freePairs p w = T ∧ doubles p w = D ∧ signsTrue p w = S := by
  let A := univ.filter fun a : Fin (2*n) =>
    if (p.symm a).1 ∈ T then (p.symm a).1 ∈ D
    else ((p.symm a).2 = true ↔ (p.symm a).1 ∈ S)
  have ha (i : Fin n) : p (i, true) ∈ A ↔ (if i ∈ T then i ∈ D else i ∈ S) := by
    simp [A]
  have hb (i : Fin n) : p (i, false) ∈ A ↔ (if i ∈ T then i ∈ D else i ∉ S) := by
    simp [A]
  have ht (i : Fin n) :
      (if p (i, true) ∈ A then 1 else 0) + (if p (i, false) ∈ A then 1 else 0) =
      2 * (if i ∈ D then 1 else 0) + (if i ∈ Tᶜ then 1 else (0:ℕ)) := by
    simp only [ha, hb]
    by_cases hi : i ∈ T
    · by_cases d : i ∈ D <;> simp [hi, d]
    · have d : i ∉ D := fun hd => hi (hD hd)
      by_cases s : i ∈ S <;> simp [hi, d, s]
  have hw : A.card = n := by
    rw [Finset.card_eq_sum_ones, ← Fintype.sum_ite_mem A (fun _ => 1),
      pair_sum_univ p, sum_congr rfl (fun i _ => ht i), sum_add_distrib, ← mul_sum]
    simp only [Fintype.sum_ite_mem, sum_const, smul_eq_mul, mul_one, card_compl,
      Fintype.card_fin]
    have hle : T.card ≤ n := by simpa using card_le_univ T
    omega
  refine ⟨⟨A, hw⟩, ?_, ?_, ?_⟩
  · ext i
    rw [mem_freePairs]
    change (p (i, true) ∈ A ↔ p (i, false) ∈ A) ↔ i ∈ T
    rw [ha, hb]
    by_cases h : i ∈ T <;> simp [h]
  · ext i
    rw [mem_doubles]
    change p (i, true) ∈ A ∧ p (i, false) ∈ A ↔ i ∈ D
    rw [ha, hb]
    by_cases h : i ∈ T
    · simp [h]
    · simp [h, show i ∉ D from fun hi => h (hD hi)]
  · ext i
    simp only [signsTrue, mem_filter, mem_univ, true_and]
    rw [ha, hb]
    by_cases h : i ∈ T
    · simp [h, show i ∉ S from fun hi => mem_compl.mp (hS hi) h]
    · simp [h]

theorem count_freePairs (p : Pairing n) (T : Finset (Fin n)) (hT : T.card = 2*b) :
    (univ.filter fun w => freePairs p w = T).card =
      b.centralBinom * 2 ^ (n - 2*b) := by
  have h : (univ.filter fun w => freePairs p w = T).card =
      ((powersetCard b T) ×ˢ (Tᶜ.powerset)).card := by
    refine card_bij (fun w _ => (doubles p w, signsTrue p w)) ?_ ?_ ?_
    · intro w hw
      have ht := (mem_filter.mp hw).2
      have hc := card_freePairs p w
      rw [ht, hT] at hc
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨ht ▸ doubles_subset_freePairs p w,
        by change (doubles p w).card = b; omega⟩, mem_powerset.mpr ?_⟩
      intro i hi
      rw [mem_compl, ← ht, mem_freePairs]
      have h := (mem_filter.mp hi).2
      exact fun he => h.2 (he.mp h.1)
    · intro w hw v hv h
      exact pair_labels_ext p ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
        (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨D, S⟩ hi
      obtain ⟨hd, hs⟩ := mem_product.mp hi
      obtain ⟨hd', hc⟩ := mem_powersetCard.mp hd
      change D.card = b at hc
      obtain ⟨w, ht, hw, he⟩ := build_pair_labels p T D S hd' (mem_powerset.mp hs)
        (by omega)
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, ht⟩, Prod.ext hw he⟩
  rw [h, card_product, card_powersetCard, card_powerset, card_compl, Fintype.card_fin, hT]
  rfl

/-- The multiplicity h_b of §1. -/
def multiplicity (n b : ℕ) : ℕ := 2 ^ (n - 2*b) * n.choose (n - 2*b)

theorem count_doubles (p : Pairing n) (hb : 2*b ≤ n) :
    (univ.filter fun w => (doubles p w).card = b).card =
      multiplicity n b * b.centralBinom := by
  have he : (univ.filter fun w => (doubles p w).card = b) =
      univ.filter fun w => freePairs p w ∈ powersetCard (2*b) univ := by
    ext w
    simp [mem_powersetCard, card_freePairs]
  rw [he, ← sum_card_fiberwise_eq_card_filter,
    sum_congr rfl (fun T hT => count_freePairs p T (mem_powersetCard.mp hT).2),
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
    multiplicity, Nat.choose_symm hb]
  ring

end XXZ.Step61.Fixed

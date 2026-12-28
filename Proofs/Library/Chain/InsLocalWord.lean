import InsBlock
import InsBound

/-! Local insertion between two exterior sites, thermal/03_gibbs.tex:138–145.
A link contributes the power of b for the right record of its target
site. Thus the first d links use the d−1 interior records and the left
record of the right exterior site. The final link uses its right record. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1000000

def hopWeight (b z Δ : ℂ) (s t : UnrestrictedRecord.Triple) : ℂ :=
  if UnrestrictedRecord.legal s ∧ UnrestrictedRecord.legal t then
    b ^ t.2.1.events.length * Complex.exp
      ((if t.2.2 then z else 0) - b * Δ * (UnrestrictedRecord.interaction s t : ℂ))
  else 0

theorem hopWeight_lift (b z Δ : ℂ) (s t : Triple) :
    hopWeight b z Δ (UnrestrictedRecord.lift s) (UnrestrictedRecord.lift t) =
      link b Δ z s t := rfl

theorem hopWeight_measurable (b z Δ : ℂ) :
    Measurable (Function.uncurry (hopWeight b z Δ)) := by
  have hp : Measurable (fun p : UnrestrictedRecord.Triple × UnrestrictedRecord.Triple =>
      b ^ p.2.2.1.events.length) :=
    (measurable_of_countable (fun k : ℕ => b ^ k)).comp
      (UnrestrictedRecord.length_measurable.comp measurable_snd.snd.fst)
  have hz : Measurable (fun p : UnrestrictedRecord.Triple × UnrestrictedRecord.Triple =>
      if p.2.2.2 then z else 0) :=
    (measurable_of_countable (fun l : Bool => if l then z else (0:ℂ))).comp measurable_snd.snd.snd
  have hi := Complex.continuous_ofReal.measurable.comp UnrestrictedRecord.interaction_measurable
  exact Measurable.ite ((measurable_fst UnrestrictedRecord.legal_measurable).inter
    (measurable_snd UnrestrictedRecord.legal_measurable))
    (hp.mul (Complex.continuous_exp.measurable.comp
      (hz.sub (measurable_const.mul hi)))) measurable_const

variable {d : ℕ}

theorem node_zero (y : Bits d) (p : Sample d) :
    node y p 0 = UnrestrictedRecord.lift p.1.1 := rfl

theorem node_site (y : Bits d) (p : Sample d) (i : Fin d) :
    node y p (i.val+1) = site y p i := by
  simp only [node, dite_eq_left i.isLt]

theorem node_last (y : Bits d) (p : Sample d) :
    node y p (d+1) = UnrestrictedRecord.lift p.1.2 := by
  simp only [node, dite_eq_right (lt_irrefl d)]

/-- The legality tests on all links impose exactly the two exterior
tests and the interior test in the physical insertion. -/
theorem legal_word_iff (y : Bits d) (p : Sample d) :
    (∀ i : Fin (d+1), UnrestrictedRecord.legal (node y p i.val) ∧
      UnrestrictedRecord.legal (node y p (i.val+1))) ↔
      legal p.1.1 ∧ legal p.1.2 ∧ (physical d).allow y p := by
  change _ ↔ legal p.1.1 ∧ legal p.1.2 ∧ decide (good y p) = true
  rw [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(h 0).1, ?_, fun i => ?_⟩
    · have he := (h (Fin.last d)).2
      rwa [Fin.val_last,node_last,UnrestrictedRecord.legal_lift] at he
    · rw [← node_site y p i]
      exact (h i.castSucc).2
  · rintro ⟨hs, ht, hg⟩
    have hn (j : ℕ) : UnrestrictedRecord.legal (node y p j) := by
      cases j with
      | zero => exact hs
      | succ j =>
        by_cases h : j < d
        · simp only [node,dite_eq_left h]
          exact hg _
        · simp only [node,dite_eq_right h]
          exact ht
    exact fun i => ⟨hn _,hn _⟩

/-- For d = 1 the first product on the right is empty. The next
record is already the left record of t. -/
theorem bond_prod (hd : 0 < d) (b : ℂ) (p : Sample d) :
    (∏ i : Fin d, b ^ (bond p (i.val+1)).events.length) =
      (∏ j, b ^ (p.2 j).events.length) * b ^ p.1.2.1.events.length := by
  cases d with
  | zero => exact (lt_irrefl 0 hd).elim
  | succ n =>
    rw [Fin.prod_univ_castSucc]
    have he (i : Fin n) : bond p (i.castSucc.val+1) = p.2 i := by
      simp [bond,i.isLt]
    have ht : bond p ((Fin.last n).val+1) = UnrestrictedRecord.ofBalanced p.1.2.1 := by
      simp [bond]
    simp_rw [he,ht]
    rfl

/-- One initial configuration determines the terminal configuration.
The d+1 links include both interactions across the boundary. -/
theorem term_eq_prod (hd : 0 < d) (X : Physical d) (b z Δ : ℂ) (y : Bits d) (p : Sample d) :
    term (physical d) X b z Δ y p = X y ((physical d).output y p) *
      ∏ i : Fin (d+1), hopWeight b z Δ (node y p i.val) (node y p (i.val+1)) := by
  unfold term
  by_cases h : legal p.1.1 ∧ legal p.1.2 ∧ (physical d).allow y p
  · have hl := (legal_word_iff y p).mpr h
    have hi (i : Fin d) :
        hopWeight b z Δ (node y p i.castSucc.val) (node y p (i.castSucc.val+1)) =
          b ^ (bond p (i.val+1)).events.length * Complex.exp
            ((if y i then z else 0) - b * Δ * (((physical d).interaction y p i).val : ℂ)) := by
      rw [hopWeight,ite_eq_left (hl i.castSucc),
        ← edge_eq y p _ (hl i.castSucc).1 (hl i.castSucc).2,
        Fin.val_castSucc,node_site]
      rfl
    have ht : hopWeight b z Δ (node y p (Fin.last d).val) (node y p ((Fin.last d).val+1)) =
        b ^ p.1.2.2.1.events.length * Complex.exp
          ((if p.1.2.2.2 then z else 0) - b * Δ * (((physical d).last y p).val : ℂ)) := by
      rw [hopWeight,ite_eq_left (hl (Fin.last d)),
        ← edge_eq y p _ (hl (Fin.last d)).1 (hl (Fin.last d)).2,
        Fin.val_last,node_last]
      rfl
    rw [ite_eq_left h,Fin.prod_univ_castSucc,ht]
    simp_rw [hi]
    rw [Finset.prod_mul_distrib,bond_prod hd,entry,endWeight]
    ring
  · obtain ⟨i,hi⟩ := not_forall.mp (mt (legal_word_iff y p).mp h)
    have hz : hopWeight b z Δ (node y p i.val) (node y p (i.val+1)) = 0 :=
      ite_eq_right hi
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]

theorem product_integrable (hd : 0 < d) (X : Physical d) (b z Δ : ℂ)
    (y : Bits d) (p : Triple × Triple) :
    Integrable (fun B => X y ((physical d).output y (p,B)) *
      ∏ i : Fin (d+1), hopWeight b z Δ (node y (p,B) i.val) (node y (p,B) (i.val+1)))
      (interiorLaw d) := by
  simp_rw [← term_eq_prod hd]
  exact term_integrable (physical d) X b z Δ y p

theorem kernel_eq_prod (hd : 0 < d) (X : Physical d) (b z Δ : ℂ) (p : Triple × Triple) :
    kernel (physical d) X b z Δ p =
      ∑ y, ∫ B, X y ((physical d).output y (p,B)) *
        (∏ i : Fin (d+1), hopWeight b z Δ (node y (p,B) i.val) (node y (p,B) (i.val+1)))
          ∂interiorLaw d := by
  simp only [kernel,term_eq_prod hd]

#print axioms hopWeight_lift
#print axioms hopWeight_measurable
#print axioms term_eq_prod
#print axioms product_integrable
#print axioms kernel_eq_prod
end XXZ.AnnalsGibbs.Original.Insertion

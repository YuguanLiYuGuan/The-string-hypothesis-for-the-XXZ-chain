import InsMeans
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {r : ℕ}

def discount (Δ : ℝ) (w : Params) (Y : Stream) (i : ℕ) :=
  Complex.exp (w.1 * Δ * (UnrestrictedRecord.interaction (Y i) (Y (i+1)) : ℂ))

def comp (a : Bool) (Δ : ℝ) (w : Params) (Y : Stream) (i : ℕ) :=
  if a then discount Δ w Y i else (1:ℂ)

/-- Remove exactly the interactions with the exterior sites that
have been appended at free ends. -/
def data (a c : Bool) (d : ℕ) : Data d where
  allow := (physical d).allow
  output := (physical d).output
  interaction y p i := if a ∧ i.val = 0 then ⟨0,by simp⟩ else edge y p i.val
  last y p := if c then ⟨0,by simp⟩ else edge y p d
  allow_measurable := (physical d).allow_measurable
  output_measurable := (physical d).output_measurable
  interaction_measurable y i := by
    by_cases h : a ∧ i.val = 0
    · simp only [ite_eq_left h]; exact measurable_const
    · simp only [ite_eq_right h]; exact edge_measurable _ _
  last_measurable y := by
    cases c
    · exact edge_measurable _ _
    · exact measurable_const

theorem corrected (a c : Bool) (Δ : ℝ) (w : Params) (X : Physical (r+1))
    (y : Bits (r+1)) (p : Sample (r+1)) :
    term (data a c (r+1)) X w.1 w.2 Δ y p =
    term (physical (r+1)) X w.1 w.2 Δ y p *
      comp a Δ w (node y p) 0 * comp c Δ w (node y p) (r+1) := by
  by_cases h : legal p.1.1 ∧ legal p.1.2 ∧ (physical (r+1)).allow y p
  · have hl := (legal_word_iff y p).mpr h
    have h0 := hl 0
    have ht := hl (Fin.last (r+1))
    simp only [Fin.val_zero] at h0
    simp only [Fin.val_last] at ht
    have ha : legal p.1.1 ∧ legal p.1.2 ∧ (data a c (r+1)).allow y p := h
    rw [term,term,ite_eq_left h,ite_eq_left ha]
    simp only [entry,Fin.prod_univ_succ,data,physical,Fin.val_zero,Fin.val_succ,
      Nat.succ_ne_zero,and_true,and_false,ite_false,comp,discount,
      ← edge_eq _ _ _ h0.1 h0.2, ← edge_eq _ _ _ ht.1 ht.2]
    cases a <;> cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      Subtype.coe_mk,Complex.ofReal_zero,mul_zero,sub_zero] <;>
      simp only [Complex.exp_sub] <;> field_simp
  · have ha : ¬(legal p.1.1 ∧ legal p.1.2 ∧ (data a c (r+1)).allow y p) := h
    rw [term,term,ite_eq_right h,ite_eq_right ha,zero_mul,zero_mul]

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

import InsRows
import InsProduct

/-! The left endpoint is an atom. It can start the transfer integral
with no extra integration over a fictitious record. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n : ℕ}

theorem walk_cons (A : Record) (i : Bool) (x : Bits n) (D : Fin n → UnrestrictedRecord) :
    Walk (empty,A,i) x D (sampleSite (Fin.cons i x)
      (UnrestrictedRecord.records (Fin.cons (UnrestrictedRecord.ofBalanced A) D))) := by
  let E := Fin.cons (α:=fun _ => UnrestrictedRecord) (UnrestrictedRecord.ofBalanced A) D
  let y := Fin.cons (α:=fun _ => Bool) i x
  constructor
  · rw [show 0 = (0 : Fin (n+1)).val by rfl,sampleSite_eq y (UnrestrictedRecord.records E)]
    simp only [UnrestrictedRecord.recordSite,
      Fin.val_zero,UnrestrictedRecord.records_zero,E,y,Fin.cons_zero]
    rfl
  intro k
  change sampleSite y (UnrestrictedRecord.records E) k.succ.val = _
  rw [sampleSite_eq]
  simp only [UnrestrictedRecord.recordSite,UnrestrictedRecord.records_succ,
    E,y,Fin.cons_succ]
  rfl

theorem first_link (b z : ℝ) (A : Record) (i : Bool) :
    UnrestrictedRecord.firstWeight b z (UnrestrictedRecord.lift (empty,A,i)) =
      link b 0 z (base false) (empty,A,i) := by
  rw [UnrestrictedRecord.firstWeight,UnrestrictedRecord.legal_lift]
  simp only [UnrestrictedRecord.lift,link,legal_base,UnrestrictedRecord.ofBalanced_eq_vacuum,eq_self,true_and,mul_zero,zero_mul,sub_zero]
  rfl

theorem start_trace (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)] (hμ : μ 0 = bal)
    (b z Δ : ℝ) {H : Stream → Prop} {W : Stream → ℂ} {f : Triple → ℂ}
    (h : Represents (fun i : Fin n => μ i.succ) Δ (b,z) H W f)
    (X : Physical (n+1))
    (hx : ∀ (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord),
      let Y := sampleSite y (UnrestrictedRecord.records B)
      H Y → X y (fun i => UnrestrictedRecord.terminal (Y i.val)) = W Y) :
    Answer μ (spinWeight b z Δ X) (row b 0 z f (base false)) := by
  rw [row]
  refine answer_front μ _ hμ _ ?_
  intro i A
  apply h (empty,A,i)
  intro x D
  let y := Fin.cons (α:=fun _ => Bool) i x
  let E := Fin.cons (α:=fun _ => UnrestrictedRecord) (UnrestrictedRecord.ofBalanced A) D
  let Y := sampleSite y (UnrestrictedRecord.records E)
  have hw : Walk (empty,A,i) x D Y := walk_cons A i x D
  refine ⟨Y,hw,fun hH => ?_⟩
  have he (j : Fin (n+1)) : UnrestrictedRecord.recordSite y (UnrestrictedRecord.records E) j =
      Y j.val := (sampleSite_eq _ _ _).symm
  change spinWeight b z Δ X y E = _
  have hx' : X y (fun i => UnrestrictedRecord.terminal (Y i.val)) = W Y := hx y E hH
  simp only [spinWeight,he,Fin.val_zero,Fin.val_last,hw.start,first_link,hx']
  rfl

end XXZ.AnnalsGibbs.Original.Insertion
end

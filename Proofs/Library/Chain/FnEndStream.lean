import FnEndTail
import InsMean

/-! Adjoin two empty exterior sites to the actual open path. The two
extra link interactions cancel before taking any expectations. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n : ℕ}

def stream (y : Bits n) (B : Fin n → UnrestrictedRecord) : Stream
  | 0 => UnrestrictedRecord.lift (base false)
  | i+1 => sampleSite y (UnrestrictedRecord.records B) i

theorem stream_walk (y : Bits n) (B : Fin n → UnrestrictedRecord) :
    Walk (base false) y B (stream y B) := by
  refine ⟨rfl,fun i => ?_⟩
  have ha (k : ℕ) : (stream y B k).2.1 = UnrestrictedRecord.records B k := by
    cases k <;> rfl
  rw [ha,stream,sampleSite_eq]; simp only [UnrestrictedRecord.recordSite,
    UnrestrictedRecord.records_succ]

theorem stream_cast (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord)
    (i : Fin n) :
    stream y B (i.val+1) = sampleSite (fun j : Fin n => y j.castSucc)
      (UnrestrictedRecord.records (fun j => B j.castSucc)) i.val := by
  rw [stream]
  change sampleSite y (UnrestrictedRecord.records B) i.castSucc.val = _
  rw [sampleSite_eq y _ i.castSucc,sampleSite_eq]
  have h : UnrestrictedRecord.records B i.val =
      UnrestrictedRecord.records (fun j : Fin n => B j.castSucc) i.val := by
    obtain ⟨_|k,hk⟩ := i
    · rfl
    simp only [UnrestrictedRecord.records,dite_eq_left (show k < n by omega),
      dite_eq_left (show k < n+1 by omega)]
    rfl
  simp only [UnrestrictedRecord.recordSite,UnrestrictedRecord.records_succ,Fin.val_castSucc,h]
  rw [show UnrestrictedRecord.records B (i.val+1) = B i.castSucc from UnrestrictedRecord.records_succ _ i.castSucc]

theorem cancel_first (b z Δ : ℝ) (Y : Stream) (h : Y 0 = UnrestrictedRecord.lift (base false))
    (ha : (Y 1).1 = UnrestrictedRecord.vacuum) :
    hopWeight b z Δ (Y 0) (Y 1) * discount Δ (b,z) Y 0 =
      UnrestrictedRecord.firstWeight b z (Y 1) := by
  simp only [hopWeight,discount,Nat.zero_add,h,UnrestrictedRecord.firstWeight,ha,
    UnrestrictedRecord.legal_lift, legal_base, true_and]
  split
  · rw [mul_assoc,← Complex.exp_add]; simp
  · exact zero_mul _

theorem cancel_last (b z Δ : ℝ) (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord) :
    let Y := stream y B
    hopWeight b z Δ (Y n) (Y (n+1)) * discount Δ (b,z) Y n *
      UnrestrictedRecord.finalWeight (Y (n+1)) * flag Y (n+1) =
      UnrestrictedRecord.finalWeight (Y n) *
        (if B (Fin.last n) = UnrestrictedRecord.vacuum ∧ y (Fin.last n) = false then 1 else 0) := by
  intro Y
  have h : Y (n+1) = ((Y n).2.1,B (Fin.last n),y (Fin.last n)) :=
    (stream_walk y B).site (Fin.last n)
  have hh : Y (n+1) = UnrestrictedRecord.lift (base false) ↔
      (Y n).2.1 = UnrestrictedRecord.vacuum ∧
        B (Fin.last n) = UnrestrictedRecord.vacuum ∧ y (Fin.last n) = false := by
    rw [h]; change (_,_,_) = (UnrestrictedRecord.vacuum,UnrestrictedRecord.vacuum,false) ↔ _; simp only [Prod.mk.injEq]
  by_cases ht : Y (n+1) = UnrestrictedRecord.lift (base false)
  · obtain ⟨hw,hf⟩ := hh.mp ht
    have hv : (UnrestrictedRecord.lift (base false)).2.1 = UnrestrictedRecord.vacuum := rfl
    simp only [flag,ht,ite_true,hopWeight,discount,UnrestrictedRecord.legal_lift,legal_base,
      and_true,UnrestrictedRecord.finalWeight,hw,hv,hf]
    split
    · change (↑b ^ 0 * Complex.exp (0 - _)) * Complex.exp _ * 1 * 1 = _
      rw [pow_zero,one_mul,← Complex.exp_add]; simp
    · simp
  · rw [flag,ite_eq_right ht]
    by_cases hf : B (Fin.last n) = UnrestrictedRecord.vacuum ∧ y (Fin.last n) = false
    · have hw : (Y n).2.1 ≠ UnrestrictedRecord.vacuum := fun e => ht (hh.mpr ⟨e,hf⟩)
      simp [UnrestrictedRecord.finalWeight,hw]
    · simp [hf]

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

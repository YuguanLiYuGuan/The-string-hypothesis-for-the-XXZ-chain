import FnEndStream
import FnAtomPad
import FnSpinPlacePair
import InsRepPair

/-! The physical product of two local insertions on n+1 sites agrees
with the path on n+3 sites after fixing the two added sites and removing
the two added interactions. The original n links remain unchanged. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n d e : ℕ}

private theorem entry_pad (X : Physical d) (p : ℕ) (hp : p+d ≤ n+1)
    (x : Bits (n+1)) (D : Fin (n+1) → UnrestrictedRecord) (Y : Stream)
    (h : ∀ j, j ≤ n → Y (j+1) = sampleSite x (UnrestrictedRecord.records D) j) :
    X (part d x p) (part d (lastBits n (sampleSite x (UnrestrictedRecord.records D))) p) =
      localEntry X (shift Y p) := by
  unfold localEntry
  have he : part d x p = fun i : Fin d => (shift Y p (i.val+1)).2.2 := by
    funext i
    simp only [shift,← Nat.add_assoc,h (p+i.val) (by omega)]
    rfl
  rw [he]
  refine congrArg (X _) ?_
  funext i
  simp only [part,extend,dite_eq_left (show p+i.val < n+1 by omega),lastBits,shift,
    ← Nat.add_assoc,h (p+i.val) (by omega)]

private theorem middle_pad (b z Δ : ℂ) (Y W : Stream)
    (h : ∀ j, j ≤ n → Y (j+1) = W j) :
    along b z Δ Y 0 (n+2) =
      hopWeight b z Δ (Y 0) (Y 1) * along b z Δ W 0 n *
        hopWeight b z Δ (Y (n+1)) (Y (n+2)) := by
  have hmid : along b z Δ Y 1 n = along b z Δ W 0 n := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_comm 1 i.val,Nat.zero_add,h i.val (by omega),h (i.val+1) (by omega)]
  have hone (k : ℕ) : along b z Δ Y k 1 = hopWeight b z Δ (Y k) (Y (k+1)) := by
    simp [along]
  have he : along b z Δ Y 0 (n+1) =
      hopWeight b z Δ (Y 0) (Y 1) * along b z Δ W 0 n := by
    rw [Nat.add_comm n 1,along_add,Nat.zero_add,hone,hmid]
  rw [along_add _ _ _ Y 0 (n+1) 1,he,Nat.zero_add,hone]

private theorem weight_pad (b z Δ : ℝ) (M : Physical (n+1))
    (x : Bits (n+1)) (D : Fin (n+1) → UnrestrictedRecord) :
    let W := sampleSite x (UnrestrictedRecord.records D)
    spinWeight b z Δ M x D =
      UnrestrictedRecord.firstWeight b z (W 0) * along b z Δ W 0 n *
        UnrestrictedRecord.finalWeight (W n) * M x (lastBits n W) := by
  intro W
  have he (i : Fin (n+1)) :
      UnrestrictedRecord.recordSite x (UnrestrictedRecord.records D) i = W i.val :=
    (sampleSite_eq x _ _).symm
  simp only [spinWeight,he,Fin.val_zero,Fin.val_last]
  rfl

theorem spin_pad (b z Δ : ℝ) (p u : ℕ) (X : Physical d) (Z : Physical e)
    (hs : p+d ≤ u) (ht : u+e ≤ n+1)
    (y : Bits (n+2)) (B : Fin (n+2) → UnrestrictedRecord)
    (ho : outsidePair (n+2) p d u e (stream y B)) :
    let Y := stream y B
    pad (spinWeight b z Δ (place (n+1) p X * place (n+1) u Z)) y B =
      1 * along b z Δ Y 0 (n+2) * UnrestrictedRecord.finalWeight (Y (n+2)) *
        (localEntry X (shift Y p) * localEntry Z (shift Y u) *
          discount Δ (b,z) Y 0 * discount Δ (b,z) Y (n+2-1) * flag Y (n+2)) := by
  intro Y
  let x := fun i : Fin (n+1) => y i.castSucc
  let D := fun i : Fin (n+1) => B i.castSucc
  let W := sampleSite x (UnrestrictedRecord.records D)
  let M := place (n+1) p X * place (n+1) u Z
  have he (j : ℕ) (hj : j ≤ n) : Y (j+1) = W j := stream_cast y B ⟨j,by omega⟩
  have hoff (i : Fin (n+1))
      (hi : (i.val < p ∨ p+d ≤ i.val) ∧ (i.val < u ∨ u+e ≤ i.val)) :
      lastBits n W i = x i := by
    have hh : closedSite Y (i.val+1) := ho _ (by omega) (by omega)
    rw [closedSite,he _ (by omega)] at hh
    exact last_eq x D i hh
  have hm : M x (lastBits n W) = localEntry X (shift Y p) * localEntry Z (shift Y u) := by
    unfold M W
    rw [place_mul X Z hs ht,ite_eq_left hoff,
      entry_pad X p (by omega) x D Y he,entry_pad Z u ht x D Y he]
  let a : ℂ := if B (Fin.last (n+1)) = UnrestrictedRecord.vacuum ∧
    y (Fin.last (n+1)) = false then 1 else 0
  have hp : pad (spinWeight b z Δ M) y B = spinWeight b z Δ M x D * a := by
    unfold pad a
    split
    · exact (mul_one _).symm
    · exact (mul_zero _).symm
  have h₀ : hopWeight b z Δ (Y 0) (Y 1) * discount Δ (b,z) Y 0 =
      UnrestrictedRecord.firstWeight b z (W 0) :=
    (cancel_first b z Δ Y rfl rfl).trans (congrArg _ (he 0 (by omega)))
  have h₁ : hopWeight b z Δ (Y (n+1)) (Y (n+2)) * discount Δ (b,z) Y (n+1) *
      UnrestrictedRecord.finalWeight (Y (n+2)) * flag Y (n+2) =
      UnrestrictedRecord.finalWeight (W n) * a := by
    rw [← he n le_rfl]
    exact cancel_last b z Δ y B
  have hw : spinWeight b z Δ M x D =
      UnrestrictedRecord.firstWeight b z (W 0) * along b z Δ W 0 n *
        UnrestrictedRecord.finalWeight (W n) * M x (lastBits n W) :=
    weight_pad b z Δ M x D
  change pad (spinWeight b z Δ M) y B = _
  rw [hp,hw,hm,middle_pad _ _ _ Y W he,show n+2-1 = n+1 by omega]
  calc
    _ = (UnrestrictedRecord.firstWeight b z (W 0) * along b z Δ W 0 n) *
        (UnrestrictedRecord.finalWeight (W n) * a) *
        (localEntry X (shift Y p) * localEntry Z (shift Y u)) := by ring
    _ = _ := by rw [← h₀,← h₁]; ring

#print axioms spin_pad
end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

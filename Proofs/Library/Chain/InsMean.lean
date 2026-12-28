import InsStart
import InsRepOne
import InsPlaceOne
import InsRankPhysicalTrace

/-! Free spin expectation of a translated matrix. Its two exterior
sites are at p and p+d+1, so that d = 1 is included. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Gibbs
variable {n d r : ℕ}

def mean (b z Δ : ℝ) (A : Physical n) : ℂ :=
  Matrix.trace (NormedSpace.exp (freeExponent b z Δ n) * A) /
    (partition (freeExponent b z Δ n) : ℂ)

def lastBits (n : ℕ) (Y : Stream) : Bits (n+1) :=
  fun i => UnrestrictedRecord.terminal (Y i.val)

theorem last_eq (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord)
    (i : Fin (n+1)) (h : closedSite (sampleSite y (UnrestrictedRecord.records B)) i.val) :
    lastBits n (sampleSite y (UnrestrictedRecord.records B)) i = y i := by
  obtain ⟨s,hs⟩ := h
  have he : UnrestrictedRecord.terminal (UnrestrictedRecord.lift s) = s.2.2 := by
    rw [UnrestrictedRecord.terminal,UnrestrictedRecord.atTime,UnrestrictedRecord.through_one,
      UnrestrictedRecord.through_one]
    simp only [UnrestrictedRecord.lift, UnrestrictedRecord.ofBalanced,s.1.balanced,s.2.1.balanced]
    rcases Bool.eq_false_or_eq_true s.2.2 with h' | h' <;> simp [h']
  rw [lastBits,hs,he]
  rw [sampleSite_eq] at hs
  exact congrArg (fun p => p.2.2) hs.symm

theorem entry_eq (X : Physical d) (p : ℕ) (hp : p+d < n+1)
    (y : Bits (n+1)) (B : Fin (n+1) → UnrestrictedRecord) :
    let Y := sampleSite y (UnrestrictedRecord.records B)
    X (spins d y p) (spins d (lastBits n Y) p) = localEntry X (shift Y p) := by
  intro Y
  unfold localEntry
  have he : spins d y p = fun i : Fin d => (shift Y p (i.val+1)).2.2 := by
    funext i
    simp only [spins,shift,show p+1+i.val = p+(i.val+1) by omega]
    rfl
  rw [he]
  refine congrArg (X _) ?_
  funext i
  simp only [spins,extend, dite_eq_left (show p+1+i.val < n+1 by omega),lastBits,shift]
  rw [show p+1+i.val = p+(i.val+1) by omega]

theorem transfer_one (b z Δ : ℝ) (p q : ℕ) (X : Physical (r+1))
    (hn : n = p+(r+2)+q) :
    mean b z Δ (placed (n+1) p X) = physicalOne Δ (b,z) p q X := by
  let μ := singleLaw (n+1) p (r+1)
  have h₀ : μ 0 = bal := by simp [μ,singleLaw]
  have h := represent_one Δ (b,z) p q X hn (fun i : Fin n => μ i.succ) (fun _ => rfl)
  have hs := start_trace μ h₀ b z Δ h (placed (n+1) p X)
  have he : evaluate μ (spinWeight b z Δ (placed (n+1) p X)) =
      row b 0 z (rows Δ (b,z) p (blockRow Δ (b,z) X (rightDensity Δ (b,z) q))) (base false) := by
    refine hs ?_ (spinWeight_integrable_one b z Δ _ p (r+1))
    intro y B Y hY
    change placed (n+1) p X y (lastBits n Y) = _
    rw [placed,Matrix.of_apply,ite_eq_left (fun i hi => last_eq y B i (hY i (by omega) hi))]
    exact entry_eq X p (by omega) y B
  rw [mean,trace_one,he,physicalOne,one,
    left_rows Δ _ p (blockRow_ae Δ _ X (rightDensity_ae Δ _ q)),normalize, ← hn,
    matrixPairZ_partition]
  rfl

end XXZ.AnnalsGibbs.Original.Insertion
end

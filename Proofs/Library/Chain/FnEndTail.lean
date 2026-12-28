import FnEndMark
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Set
def cap (s : Triple) : ℂ := if s = base false then 1 else 0
def atom : H := RealPart.I siteLaw (deltaPath false)
theorem atom_ae : ⇑atom =ᵐ[siteLaw] cap := by
  filter_upwards [RealPart.I_ae (deltaPath false),deltaPath_ae false] with s h k
  rw [atom,h,k]
  simp [unitPath,cap,indicator,apply_ite ((↑) : ℝ → ℂ)]

theorem cap_row (b z : ℂ) : row b 0 z cap = fun s => (rightWeight s : ℂ) := by
  funext s
  rw [row]
  by_cases h : s.2.1 = empty
  · rw [h]
    have e : (fun q : Record × Bool => link b 0 z s (empty,q) * cap (empty,q)) =
        ({(empty,false)} : Set (Record × Bool)).indicator (fun q => link b 0 z s (empty,q)) := by
      funext q
      simp [indicator,cap,base]
    rw [e,integral_indicator (measurableSet_singleton _),integral_singleton]
    change tailLaw.real {(empty,false)} • link b 0 z s (base false) = _
    simp only [measureReal_def,mass_tail,ENNReal.toReal_one,one_smul,link,legal_base]
    by_cases a : legal s <;> simp [rightWeight,indicator,h,a,base,empty]
  · simp [rightWeight,indicator,cap,base,h]

def flag (Y : Stream) (k : ℕ) : ℂ :=
  if Y k = UnrestrictedRecord.lift (base false) then 1 else 0

theorem rep_cap (μ : Law 0) (Δ : ℝ) (w : Params) :
    Represents μ Δ w (fun Y => closedSite Y 0) (fun Y => flag Y 0) cap := by
  intro s c F h _
  rw [evaluate_zero]
  obtain ⟨Y,hY,e⟩ := h Fin.elim0 Fin.elim0
  rw [e ⟨s,hY.start⟩]
  simp only [flag,hY.start]
  have hi : UnrestrictedRecord.lift s = UnrestrictedRecord.lift (base false) ↔ s = base false := by
    rcases s with ⟨a,c,b⟩
    simp [UnrestrictedRecord.lift,base, show UnrestrictedRecord.ofBalanced empty =
      UnrestrictedRecord.vacuum from rfl,UnrestrictedRecord.ofBalanced_eq_vacuum]
  simp only [hi]
  by_cases h : s = base false
  · subst s
    simp only [along,cap,UnrestrictedRecord.finalWeight_lift,rightWeight]
    rw [Set.indicator_of_mem (show legal (base false) ∧ (base false).2.1 = empty from ⟨legal_base _,rfl⟩)]
    simp
  · simp [cap,h]

def tail (Δ : ℝ) (w : Params) (q : ℕ) : Triple → ℂ :=
  if q = 0 then cap else rightDensity Δ w (q-1)

def tailVec (Δ : ℝ) (w : Params) (q : ℕ) : H :=
  if q = 0 then atom else (pairStep Δ w ^ (q-1)) rightEnd

theorem tail_ae (Δ : ℝ) (w : Params) (q : ℕ) :
    ⇑(tailVec Δ w q) =ᵐ[siteLaw] tail Δ w q := by
  cases q with
  | zero => exact atom_ae
  | succ n => exact rightDensity_ae Δ w n

theorem rep_tail (q : ℕ) (μ : Law q) [∀ i, IsFiniteMeasure (μ i)]
    (hb : ∀ i, μ i = bal) (Δ : ℝ) (w : Params) :
    Represents μ Δ w (fun Y => ∀ i, i ≤ q → closedSite Y i)
      (fun Y => comp (decide (q ≠ 0)) Δ w Y (q-1) * flag Y q) (tail Δ w q) := by
  cases q with
  | zero =>
    apply (rep_cap μ Δ w).restrict
    · intro Y h i hi; exact (show i = 0 by omega).symm ▸ h
    · simp [comp]
  | succ k =>
    have hr : 1+k = k+1 := Nat.add_comm _ _
    -- Peel from the right via the last row and then pad on the left.
    have hp : ∀ (n : ℕ) (hn : n = 1+k) (ν : Law n) [∀ i, IsFiniteMeasure (ν i)],
        (∀ i, ν i = bal) →
        Represents ν Δ w (fun Y => ∀ i, i ≤ k+1 → closedSite Y i)
          (fun Y => discount Δ w Y k * flag Y (k+1)) (rightDensity Δ w k) := by
      intro n hn
      subst n
      intro ν _ hf
      let ν' := fun i : Fin 1 => ν ⟨k+i.val,by omega⟩
      have hh := hop ν' (hf _) (rep_cap _ Δ w)
      rw [cap_row] at hh
      have hp := rep_pad Δ w k ν (fun i _ => hf i) hh
      refine hp.restrict ?_ ?_
      · intro Y h i hi
        rcases lt_trichotomy i k with h'|h'|h'
        · exact h.1 _ h'
        · subst i; simpa [closedSite,shift] using h.2.1
        · rw [show i = k+1 by omega]; exact h.2.2
      · intro Y; simp [discount,shift,flag]
    exact (hp _ hr.symm μ hb).restrict (fun _ h => h) (fun Y => by simp [comp])

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

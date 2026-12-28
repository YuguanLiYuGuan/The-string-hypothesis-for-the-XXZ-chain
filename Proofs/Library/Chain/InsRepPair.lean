import InsRepOne

/-! The separation parameter m is allowed to be zero, with a shared
exterior site. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n r e : ℕ}

def outsidePair (n p d u l : ℕ) (Y : Stream) : Prop :=
  ∀ i, i ≤ n → (i ≤ p ∨ p+d < i) ∧ (i ≤ u ∨ u+l < i) → closedSite Y i

theorem represent_two (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical (r+1))
    (Z : Physical (e+1)) (hn : n = p+(r+2)+m+(e+2)+q) (μ : Law n)
    [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i : Fin n, μ i = pairLaw (n+1) p (r+1) (p+(r+2)+m) (e+1) i.succ) :
    Represents μ Δ w (outsidePair n p (r+1) (p+(r+2)+m) (e+1))
      (fun Y => localEntry X (shift Y p) * localEntry Z (shift Y (p+(r+2)+m)))
      (rows Δ w p (blockRow Δ w X (afterBlock Δ w m q Z))) := by
  let k := m+(e+2)+q
  have he : n = r+(k+1+1)+p := by unfold k; omega
  clear hn
  subst n
  let μ' := fun i : Fin (r+(k+1+1)) => μ ⟨p+i.val,by omega⟩
  have hb : ∀ i : Fin (r+(k+1+1)+p), i.val < p → μ i = bal := by
    intro i hi
    simp only [hμ,pairLaw,Fin.val_succ]
    exact ite_eq_left (by omega)
  have hl : ∀ i : Fin (r+(k+1+1)), i.val < r → μ' i = UnrestrictedRecord.law := by
    intro i hi
    simp only [μ',hμ,pairLaw,Fin.val_succ]
    exact ite_eq_right (by omega)
  have hr : ∀ i : Fin (r+(k+1+1)), r ≤ i.val → i.val < r+2 → μ' i = bal := by
    intro i hi _
    simp only [μ',hμ,pairLaw,Fin.val_succ]
    exact ite_eq_left (by omega)
  have ht : ∀ i : Fin k, μ' (Fin.natAdd r i.succ.succ) =
      singleLaw (k+1) m (e+1) i.succ := by
    intro i
    simp only [μ',hμ,pairLaw,singleLaw,Fin.val_succ,Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  have hR := represent_one Δ w m q Z (n:=k) rfl _ ht
  have hf := (memLp_congr_ae (afterBlock_ae Δ w m q Z)).mp (Lp.memLp _)
  have hm := rep_mark μ' hl hr Δ w X hf hR
  have hp := rep_pad Δ w p μ hb hm
  refine hp.restrict ?_ ?_
  · intro Y h i hi ho
    rcases ho.1 with h₀|h₀
    · rcases h₀.eq_or_lt with rfl|hle
      · exact h.2.1
      · exact h.1 i hle
    have h' := h.2.2 (i-(p+(r+2))) (by omega) (by omega)
    change closedSite Y (p+(r+2+(i-(p+(r+2))))) at h'
    rwa [show p+(r+2+(i-(p+(r+2)))) = i by omega] at h'
  · intro Y
    have hs : shift (shift (shift Y p) (r+2)) m = shift Y (p+(r+2)+m) := by
      funext i
      simp only [shift,Nat.add_assoc]
    rw [hs]

end XXZ.AnnalsGibbs.Original.Insertion
end

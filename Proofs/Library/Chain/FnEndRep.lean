import FnEndTail
import FnEndHead
import InsRepPair
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n r e : ℕ}

theorem rightBlock (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical (r+1))
    (hn : n = p+(r+2)+q) (μ : Law n) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i : Fin n, μ i = singleLaw (n+1) p (r+1) i.succ) :
    Represents μ Δ w (outside n p (r+1)) (fun Y => localEntry X (shift Y p) * discount Δ w Y (n-1) * flag Y n)
      (rows Δ w p (applyRow (data false (decide (q=0)) (r+1)) Δ w X (tail Δ w q))) := by
  have he : n = r+(q+1+1)+p := by omega
  clear hn
  subst n
  let μ' := fun i : Fin (r+(q+1+1)) => μ ⟨p+i.val,by omega⟩
  have hb : ∀ i : Fin (r+(q+1+1)+p), i.val < p → μ i = bal := by
    intro i hi
    rw [hμ,singleLaw,ite_eq_left (Or.inl (show i.succ.val ≤ p from hi))]
  have hl : ∀ i : Fin (r+(q+1+1)), i.val < r → μ' i = UnrestrictedRecord.law := by
    intro i hi
    simp only [μ',hμ,singleLaw,Fin.val_succ]
    exact ite_eq_right (by omega)
  have hr : ∀ i : Fin (r+(q+1+1)), r ≤ i.val → i.val < r+2 → μ' i = bal := by
    intro i hi _
    simp only [μ',hμ,singleLaw,Fin.val_succ]
    exact ite_eq_left (by omega)
  have ht : ∀ i : Fin q, μ' (Fin.natAdd r i.succ.succ) = bal := by
    intro i
    simp only [μ',hμ,singleLaw,Fin.val_succ,Fin.val_natAdd]
    exact ite_eq_left (by omega)
  have hR := rep_tail q _ ht Δ w
  have hf := (memLp_congr_ae (tail_ae Δ w q)).mp (Lp.memLp _)
  have hm := mark false (decide (q=0)) μ' hl hr Δ w X hf hR
  have hp := rep_pad Δ w p μ hb hm
  refine hp.restrict ?_ ?_
  case refine_2 =>
    intro Y
    rw [show r+(q+1+1)+p-1=r+(q+1)+p by omega]
    cases q <;> simp [comp,flag,discount,shift,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,mul_assoc]
  intro Y h i hi ho
  rcases ho with ho|ho
  · rcases ho.eq_or_lt with rfl|hle
    · exact h.2.1
    · exact h.1 i hle
  have h' := h.2.2 (i-(p+(r+2))) (by omega)
  change closedSite Y (p+(r+2+(i-(p+(r+2))))) at h'
  rwa [show p+(r+2+(i-(p+(r+2)))) = i by omega] at h'

theorem both (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical (r+1))
    (Z : Physical (e+1)) (hn : n = p+(r+2)+m+(e+2)+q) (μ : Law n)
    [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i : Fin n, μ i = pairLaw (n+1) p (r+1) (p+(r+2)+m) (e+1) i.succ) :
    Represents μ Δ w (outsidePair n p (r+1) (p+(r+2)+m) (e+1))
      (fun Y => localEntry X (shift Y p) * localEntry Z (shift Y (p+(r+2)+m)) *
        discount Δ w Y 0 * discount Δ w Y (n-1) * flag Y n)
      (front Δ w p (applyRow (data (decide (p=0)) false (r+1)) Δ w X (rows Δ w m
        (applyRow (data false (decide (q=0)) (e+1)) Δ w Z (tail Δ w q))))) := by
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
  have hR := rightBlock Δ w m q Z (n:=k) rfl _ ht
  have hf := (memLp_congr_ae (rows_ae Δ w m (applyRow_ae (data false (decide (q=0)) (e+1)) Δ w Z (tail_ae Δ w q)))).mp (Lp.memLp _)
  have hm := mark (decide (p=0)) false μ' hl hr Δ w X hf hR
  have hp := rep_head Δ w p μ hb hm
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
    have hk : k > 0 := by unfold k; omega
    have e₀ : discount Δ w (shift (shift Y p) (r+2)) (k-1) = discount Δ w Y (r+(k+1+1)+p-1) := by
      unfold discount shift; congr 5 <;> omega
    have e₁ : flag (shift (shift Y p) (r+2)) k = flag Y (r+(k+1+1)+p) := by
      simp only [flag,shift,show p+(r+2+k) = r+(k+1+1)+p by omega]
    rw [e₀,e₁]
    cases p <;> simp [comp,show shift Y 0 = Y from by ext <;> simp [shift]] <;> ring


end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

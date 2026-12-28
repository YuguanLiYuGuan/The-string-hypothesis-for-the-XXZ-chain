import InsSegment
import InsPlace

/-! The arguments p and q count links outside the elementary factors
of the insertion. The number of sites of the chain is n+1. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n r e : ℕ}

theorem Represents.restrict {μ : Law n} {Δ : ℝ} {w : Params} {H H' : Stream → Prop}
    {W W' : Stream → ℂ} {f : Triple → ℂ} (h : Represents μ Δ w H W f)
    (hh : ∀ Y, H Y → H' Y) (hw : ∀ Y, W' Y = W Y) : Represents μ Δ w H' W' f := by
  intro s c F hF
  apply h s c
  intro x B
  obtain ⟨Y,hY,e⟩ := hF x B
  exact ⟨Y,hY,fun t => (e (hh Y t)).trans (by rw [hw])⟩

def outside (n p d : ℕ) (Y : Stream) : Prop :=
  ∀ i, i ≤ n → i ≤ p ∨ p+d < i → closedSite Y i

theorem represent_one (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical (r+1))
    (hn : n = p+(r+2)+q) (μ : Law n) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i : Fin n, μ i = singleLaw (n+1) p (r+1) i.succ) :
    Represents μ Δ w (outside n p (r+1)) (fun Y => localEntry X (shift Y p))
      (rows Δ w p (blockRow Δ w X (rightDensity Δ w q))) := by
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
  have hR := rep_right Δ w q _ ht
  have hf := (memLp_congr_ae (rightDensity_ae Δ w q)).mp (Lp.memLp _)
  have hm := rep_mark μ' hl hr Δ w X hf hR
  have hp := rep_pad Δ w p μ hb hm
  refine hp.restrict ?_ (fun Y => (mul_one _).symm)
  intro Y h i hi ho
  rcases ho with ho|ho
  · rcases ho.eq_or_lt with rfl|hle
    · exact h.2.1
    · exact h.1 i hle
  have h' := h.2.2 (i-(p+(r+2))) (by omega)
  change closedSite Y (p+(r+2+(i-(p+(r+2))))) at h'
  rwa [show p+(r+2+(i-(p+(r+2)))) = i by omega] at h'

end XXZ.AnnalsGibbs.Original.Insertion
end

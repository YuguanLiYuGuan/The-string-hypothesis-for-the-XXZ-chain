import FnEndData
import FnEndAnswer
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {r n : ℕ}

theorem mark (l t : Bool) (μ : Law (r+(n+1+1))) [∀ i, IsFiniteMeasure (μ i)]
    (h₁ : ∀ i : Fin (r+(n+1+1)), i.val < r → μ i = UnrestrictedRecord.law)
    (h₂ : ∀ i : Fin (r+(n+1+1)), r ≤ i.val → i.val < r+2 → μ i = bal)
    (Δ : ℝ) (w : Params) (X : Physical (r+1)) {f : Triple → ℂ}
    (hf : MemLp f 2 siteLaw) {H : Stream → Prop} {W : Stream → ℂ}
    (h : Represents (fun j : Fin n => μ (Fin.natAdd r j.succ.succ)) Δ w H W f) :
    Represents μ Δ w (fun Y => closedSite Y 0 ∧ H (shift Y (r+2)))
      (fun Y => localEntry X Y * comp l Δ w Y 0 * comp t Δ w Y (r+1) * W (shift Y (r+2))) (applyRow (data l t (r+1)) Δ w X f) := by
  intro s c F hF
  apply answer_block μ F h₁ h₂ (data l t (r+1)) Δ w X hf s c
  intro y B a A i C
  apply h (A,C,i)
  intro x D
  let v : Bits (r+1) := Fin.snoc y a
  let p : Sample (r+1) := ((s,A,C,i),B)
  obtain ⟨Y,hY,e⟩ := hF (Fin.append y (Fin.cons a (Fin.cons i x)))
    (Fin.append B (Fin.cons (UnrestrictedRecord.ofBalanced A)
      (Fin.cons (UnrestrictedRecord.ofBalanced C) D)))
  refine ⟨_,hY.block_tail,fun hH => ?_⟩
  have hn (j : Fin (r+1)) : site v p j = Y (j.val+1) := by
    have h₀ : node v p (j.val+1) = Y (j.val+1) := hY.block_node _ (by omega)
    simpa only [node,dite_eq_left j.isLt] using h₀
  have he : localEntry X Y = X v ((physical (r+1)).output v p) := by
    unfold localEntry
    simp_rw [← hn]
    rfl
  have hp : term (physical (r+1)) X w.1 w.2 Δ v p =
      localEntry X Y * along w.1 w.2 Δ Y 0 (r+2) := by
    rw [he,term_eq_prod (Nat.succ_pos _)]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
    rw [hY.block_node k.val k.isLt.le,hY.block_node (k.val+1) k.isLt]
    simp only [Nat.zero_add]
  have hlen : r+(n+1+1) = r+2+n := by omega
  rw [e ⟨⟨s,hY.start⟩,hH⟩,along_cut _ _ _ _ _ _ _ hlen,
    show Y (r+(n+1+1)) = shift Y (r+2) n from congrArg Y hlen]
  change _ = c * term _ _ _ _ _ v p * _ * _ * _
  have hd (i : ℕ) (hi : i ≤ r+1) (a : Bool) : comp a Δ w (node v p) i = comp a Δ w Y i := by
    unfold comp discount
    rw [hY.block_node i (by omega), hY.block_node (i+1) (by omega)]
  rw [corrected,hp,hd 0 (by omega),hd (r+1) le_rfl]
  ring

theorem hop (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)] (hμ : μ 0 = bal)
    {Δ : ℝ} {w : Params} {H : Stream → Prop} {W : Stream → ℂ} {f : Triple → ℂ}
    (h : Represents (fun i : Fin n => μ i.succ) Δ w H W f) :
    Represents μ Δ w (fun Y => closedSite Y 0 ∧ H (shift Y 1))
      (fun Y => discount Δ w Y 0 * W (shift Y 1)) (row w.1 0 w.2 f) := by
  intro s c F hF
  rw [row, ← integral_const_mul]
  refine answer_front μ F hμ _ ?_
  intro i A
  let t : Triple := (s.2.1,A,i)
  rw [← mul_assoc]
  apply h t
  intro x D
  obtain ⟨Y,hY,e⟩ := hF (Fin.cons i x) (Fin.cons (UnrestrictedRecord.ofBalanced A) D)
  have h1 : Y 1 = UnrestrictedRecord.lift t := by
    have hu := hY.site 0
    simp only [Fin.val_zero, hY.start,Fin.cons_zero] at hu
    exact hu
  refine ⟨shift Y 1,⟨h1,fun j => ?_⟩,fun hH => ?_⟩
  · simpa only [shift,Fin.val_succ,Fin.cons_succ,Nat.add_comm 1 j.val,
      ← Nat.add_assoc] using hY.site j.succ
  rw [e ⟨⟨s,hY.start⟩,hH⟩,along_cut _ _ _ Y (n+1) 1 n (Nat.add_comm n 1)]
  have hl : along w.1 w.2 Δ Y 0 1 = link w.1 Δ w.2 s t := by
    simp only [along,Fin.prod_univ_one,Fin.val_zero,Nat.zero_add,hY.start,h1]
    rfl
  have cancel : link w.1 Δ w.2 s t * discount Δ w Y 0 = link w.1 0 w.2 s t := by
    rw [discount,Nat.zero_add,hY.start,h1]
    change link w.1 Δ w.2 s t * Complex.exp (w.1 * ↑Δ * (interaction s t : ℂ)) = _
    unfold link
    split
    · rw [mul_assoc,← Complex.exp_add]; simp
    · exact zero_mul _
  rw [hl,← cancel, show shift Y 1 n = Y (n+1) from congrArg Y (Nat.add_comm 1 n)]
  ring


end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

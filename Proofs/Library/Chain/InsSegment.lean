import InsRows
import InsAnswerBlock
import InsWalkBlock

/-! A marked interval and the two free parts of the chain. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {r n : ℕ}
def localEntry {d : ℕ} (X : Physical d) (Y : Stream) : ℂ :=
  X (fun i => (Y (i.val+1)).2.2) (fun i => UnrestrictedRecord.terminal (Y (i.val+1)))

theorem rep_mark (μ : Law (r+(n+1+1))) [∀ i, IsFiniteMeasure (μ i)]
    (h₁ : ∀ i : Fin (r+(n+1+1)), i.val < r → μ i = UnrestrictedRecord.law)
    (h₂ : ∀ i : Fin (r+(n+1+1)), r ≤ i.val → i.val < r+2 → μ i = bal)
    (Δ : ℝ) (w : Params) (X : Physical (r+1)) {f : Triple → ℂ}
    (hf : MemLp f 2 siteLaw) {H : Stream → Prop} {W : Stream → ℂ}
    (h : Represents (fun j : Fin n => μ (Fin.natAdd r j.succ.succ)) Δ w H W f) :
    Represents μ Δ w (fun Y => closedSite Y 0 ∧ H (shift Y (r+2)))
      (fun Y => localEntry X Y * W (shift Y (r+2))) (blockRow Δ w X f) := by
  intro s c F hF
  apply answer_block μ F h₁ h₂ Δ w X hf s c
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
  rw [hp]
  ring

theorem rep_right (Δ : ℝ) (w : Params) (n : ℕ) (μ : Law n)
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, μ i = bal) :
    Represents μ Δ w (fun Y => ∀ i, i ≤ n → closedSite Y i)
      (fun _ => 1) (rightDensity Δ w n) := by
  induction n with
  | zero =>
    simpa [rightDensity,rows] using rep_end μ Δ w
  | succ n ih =>
    have ht := rep_hop μ (hμ 0) (ih (fun i => μ i.succ) (fun i => hμ _))
    intro s c F hF
    rw [rightDensity,rows,Function.iterate_succ_apply']
    apply ht s c
    intro y B
    obtain ⟨Y,hY,e⟩ := hF y B
    refine ⟨Y,hY,fun hk => e (fun j hj => ?_)⟩
    cases j with
    | zero => exact hk.1
    | succ k => simpa [closedSite,shift,Nat.add_comm 1 k] using hk.2 k (by omega)

end XXZ.AnnalsGibbs.Original.Insertion
end

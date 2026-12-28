import InsWalk
import InsWeight
import InsFront
import InsRankPhysicalIntegral

/-! Successive evaluation from the right. No link weight is divided out. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1050000
variable {n : ℕ}

def Represents (μ : Law n) (Δ : ℝ) (w : Params) (H : Stream → Prop)
    (W : Stream → ℂ) (f : Triple → ℂ) : Prop :=
  ∀ (s : Triple) (c : ℂ) (F : Test n), (∀ y B, ∃ Y, Walk s y B Y ∧
    (H Y → F y B = c * along w.1 w.2 Δ Y 0 n * UnrestrictedRecord.finalWeight (Y n) * W Y)) →
      Answer μ F (c * f s)

theorem along_cut (b z Δ : ℂ) (Y : Stream) (k m n : ℕ) (he : k = m+n) :
    along b z Δ Y 0 k = along b z Δ Y 0 m * along b z Δ (shift Y m) 0 n := by
  rw [he,along_add,Nat.zero_add]
  simp only [along,shift,Nat.zero_add,Nat.add_assoc]

theorem rep_end (μ : Law 0) (Δ : ℝ) (w : Params) :
    Represents μ Δ w (fun Y => closedSite Y 0) (fun _ => 1) (fun s => (rightWeight s : ℂ)) := by
  intro s c F h _
  rw [evaluate_zero]
  obtain ⟨Y,hY,e⟩ := h Fin.elim0 Fin.elim0
  rw [e ⟨s,hY.start⟩,hY.start,UnrestrictedRecord.finalWeight_lift]
  simp [along]

theorem rep_hop (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)] (hμ : μ 0 = bal)
    {Δ : ℝ} {w : Params} {H : Stream → Prop} {W : Stream → ℂ} {f : Triple → ℂ}
    (h : Represents (fun i : Fin n => μ i.succ) Δ w H W f) :
    Represents μ Δ w (fun Y => closedSite Y 0 ∧ H (shift Y 1))
      (fun Y => W (shift Y 1)) (row w.1 Δ w.2 f) := by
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
  rw [hl, show shift Y 1 n = Y (n+1) from congrArg Y (Nat.add_comm 1 n)]
  ring

theorem rep_pad (Δ : ℝ) (w : Params) (p : ℕ) {m : ℕ} (μ : Law (m+p))
    [∀ i, IsFiniteMeasure (μ i)] (hb : ∀ i : Fin (m+p), i.val < p → μ i = bal)
    {H : Stream → Prop} {W : Stream → ℂ} {f : Triple → ℂ}
    (h : Represents (fun i : Fin m => μ ⟨p+i.val,by omega⟩) Δ w H W f) :
    Represents μ Δ w (fun Y => (∀ i, i < p → closedSite Y i) ∧ H (shift Y p))
      (fun Y => W (shift Y p)) (rows Δ w p f) := by
  induction p with
  | zero =>
    have eh : (fun i : Fin m => μ ⟨0+i.val,by omega⟩) = μ :=
      funext fun i => congrArg μ (Fin.ext (Nat.zero_add i.val))
    rw [eh] at h
    have es (Y : Stream) : shift Y 0 = Y := by funext i; simp [shift]
    simpa [es,rows] using h
  | succ p ih =>
    let μ' := fun i : Fin (m+p) => μ i.succ
    have eh : (fun i : Fin m => μ ⟨p+1+i.val,by omega⟩) =
        (fun i : Fin m => μ' ⟨p+i.val,by omega⟩) :=
      funext fun i => congrArg μ (Fin.ext (by simp; omega))
    rw [eh] at h
    have hh := rep_hop μ (hb 0 (Nat.succ_pos _))
      (ih μ' (fun i hi => hb i.succ (Nat.succ_lt_succ hi)) h)
    intro s c F hF
    rw [rows, Function.iterate_succ_apply']
    apply hh s c
    intro x D
    obtain ⟨Y,hY,e⟩ := hF x D
    refine ⟨Y,hY,fun hK => ?_⟩
    have hs : shift (shift Y 1) p = shift Y (p+1) := by
      funext j
      simp only [shift, ← Nat.add_assoc, Nat.add_comm 1 p]
    simp only [hs] at hK ⊢
    refine e ⟨fun i hi => ?_,hK.2.2⟩
    cases i with
    | zero => exact hK.1
    | succ j => simpa [closedSite,shift,Nat.add_comm 1 j] using hK.2.1 j (Nat.lt_of_succ_lt_succ hi)

end XXZ.AnnalsGibbs.Original.Insertion
end

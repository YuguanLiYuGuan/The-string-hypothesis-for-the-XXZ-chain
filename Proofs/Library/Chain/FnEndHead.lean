import FnEndMark
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n : ℕ} {F : H} {f : Triple → ℂ}

def front (Δ : ℝ) (w : Params) (p : ℕ) (f : Triple → ℂ) :=
  if p = 0 then f else row w.1 0 w.2 (rows Δ w (p-1) f)

def frontMap (Δ : ℝ) (w : Params) (p : ℕ) : H →L[ℂ] ℂ :=
  if p = 0 then readBase else (pairLeft w).comp (pairStep Δ w ^ (p-1))

theorem frontMap_eq (Δ : ℝ) (w : Params) (p : ℕ) (hf : ⇑F =ᵐ[siteLaw] f) :
    frontMap Δ w p F = front Δ w p f (base false) := by
  cases p with
  | zero =>
    change readBase F = f (base false)
    rw [readBase_apply]
    exact at_atom (mass_base false) hf
  | succ p => exact left_rows Δ w p hf

theorem rep_head (Δ : ℝ) (w : Params) (p : ℕ) (μ : Law (n+p))
    [∀ i, IsFiniteMeasure (μ i)] (hb : ∀ i : Fin (n+p), i.val < p → μ i = bal)
    {H : Stream → Prop} {W : Stream → ℂ}
    (h : Represents (fun i : Fin n => μ ⟨p+i.val,by omega⟩) Δ w H W f) :
    Represents μ Δ w (fun Y => (∀ i, i < p → closedSite Y i) ∧ H (shift Y p))
      (fun Y => comp (decide (p ≠ 0)) Δ w Y 0 * W (shift Y p)) (front Δ w p f) := by
  cases p with
  | zero =>
    have h' := rep_pad Δ w 0 μ hb h
    refine h'.restrict (fun _ hh => hh) ?_
    simp [comp]
  | succ p =>
    let ν := fun i : Fin (n+p) => μ i.succ
    have eh : (fun i : Fin n => μ ⟨p+1+i.val,by omega⟩) =
        (fun i : Fin n => ν ⟨p+i.val,by omega⟩) :=
      funext fun i => congrArg μ (Fin.ext (by simp; omega))
    rw [eh] at h
    have hh := hop μ (hb 0 (Nat.succ_pos _))
      (rep_pad Δ w p ν (fun i hi => hb i.succ (Nat.succ_lt_succ hi)) h)
    refine hh.restrict ?_ ?_
    · intro Y h
      have hs : shift (shift Y 1) p = shift Y (p+1) := by
        funext j
        simp only [shift, ← Nat.add_assoc, Nat.add_comm 1 p]
      rw [hs] at h
      refine ⟨fun i hi => ?_,h.2.2⟩
      cases i with
      | zero => exact h.1
      | succ j => simpa [closedSite,shift,Nat.add_comm 1 j] using h.2.1 j (Nat.lt_of_succ_lt_succ hi)
    · intro Y
      have hs : shift (shift Y 1) p = shift Y (p+1) := by
        funext j
        simp only [shift, ← Nat.add_assoc, Nat.add_comm 1 p]
      simp [hs,comp]

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end

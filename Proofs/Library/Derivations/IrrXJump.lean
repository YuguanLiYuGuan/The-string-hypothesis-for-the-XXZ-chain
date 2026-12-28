import AFOIrrXMain

/-! The remaining old lengths at a fixed row. Pass the rational jump
identity to the limit at each frequency, including zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA
open Plane Plane.IrrCompact Smooth
namespace Main

variable {α b z : ℝ} {a : ℕ → ℝ}

abbrev holeFT (α b z κ : ℝ) (i : ℕ) := ft (hole α b z i).fn κ

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

theorem fUV_limit (b z κ : ℝ) (j : ℕ) :
    Tendsto (fun n => fUV (a n) κ (holeFT (a n) b z κ) j) atTop
      (𝓝 (fUV α κ (holeFT α b z κ) j)) := by
  induction j with
  | zero => simp only [fUV]; exact tendsto_const_nhds
  | succ j ih =>
    cases j with
    | zero =>
      simp only [fUV]
      exact (((Sh_cont κ).tendsto _ |>.comp (tendsto_const_nhds.sub ha)).neg).prodMk_nhds
        (((Sh_cont κ).tendsto _).comp ha)
    | succ i =>
      have hI := (inf_of_irrational h0 h.le hi).isInf
      have hh := (multipliers_limit h0 h hi ha0 ha2 ha b z κ (Nat.succ_pos i)).2.2.1
      have he : ∀ᶠ n in atTop,
          ((row (a n) (i+1)).d < (row (a n) (i+1)).c ↔ (row α (i+1)).d < (row α (i+1)).c) :=
        (hI.agree h.le ha ha2 (i+1)).mono fun n hn =>
          ⟨fun hlt => (hn.sw.mp ⟨hn.d_pos,hlt⟩).2,fun hlt =>
            (hn.sw.mpr ⟨hI.d_pos h.le _,hlt⟩).2⟩
      by_cases hc : (row α (i+1)).d < (row α (i+1)).c
      · rw [fUV,ite_eq_left hc]
        refine (ih.snd_nhds.prodMk_nhds hh).congr' ?_
        filter_upwards [he] with n hn
        rw [fUV,ite_eq_left (hn.mpr hc)]
      · rw [fUV,ite_eq_right hc]
        refine (hh.prodMk_nhds ih.snd_nhds).congr' ?_
        filter_upwards [he] with n hn
        rw [fUV,ite_eq_right (mt hn.mp hc)]

theorem XU_limit (b z κ : ℝ) (j : ℕ) :
    Tendsto (fun n => XU (a n) κ (holeFT (a n) b z κ) j) atTop
      (𝓝 (XU α κ (holeFT α b z κ) j)) := by
  have hI := (inf_of_irrational h0 h.le hi).isInf
  have hs : Tendsto (fun n => (((row (a n) j).σ : ℝ) : ℂ)) atTop (𝓝 ((row α j).σ : ℝ)) :=
    tendsto_const_nhds.congr' ((hI.agree h.le ha ha2 j).mono fun n hn =>
      congrArg (fun v : ℝ => (v : ℂ)) hn.σ.symm)
  exact (fUV_limit h0 h hi ha0 ha2 ha b z κ j).fst_nhds.add
    (hs.mul (((Sh_cont κ).tendsto _).comp (hI.row_stable h.le ha ha2 j).2.1))

#print axioms fUV_limit
#print axioms XU_limit
end Main
end XXZ.AnnalsGibbs.TBA
end

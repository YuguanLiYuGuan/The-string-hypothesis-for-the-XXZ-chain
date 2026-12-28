import AFOIrrXJump

/-! Passage to the fixed ordinary row in the Fourier jump identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA
open Plane Plane.IrrCompact Smooth
namespace Main

variable {α b z : ℝ} {a : ℕ → ℝ}

abbrev canonRho (α b z : ℝ) :=
  rhoP α z (fun j => lE α b z j) (TE α b z)

theorem row_jump_reached (h0 : 0 < α) (h2 : α ≤ 1/2) (b z κ : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (hr : Reached α (j+1)) :
    2 * Ch (row α j).c κ * XS α b z j κ -
      XU α κ (holeFT α b z κ) j - XS α b z (j+1) κ =
        2 * (row α j).σ * trP (canonRho α b z j) κ := by
  let F := fun i => trP (holeP α (TE α b z) (canonRho α b z) i) κ
  have hs := equil_lib h0 h2 b z
  have ht := (equations_4_35_4_36 h0 h2 (equil_functionals h0 h2 hs).1 κ
    (F:=F) (fun _ => rfl)).2.2.1 j hj hr
  have he (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j+1) : F i = holeFT α b z κ i := by
    have hr' : Reached α i := fun k hk hk' => hr k hk (hk'.trans_le hij)
    change trP (holeP α (TE α b z) (canonRho α b z) i) κ = _
    rw [← holes_equil hs hi hr']
    rfl
  have hu : XuP α κ F j = XU α κ (holeFT α b z κ) j := by
    rw [← (XuvP_eq (α:=α) κ (holeFT α b z κ) hj).1]
    unfold XuP
    rw [fuvP_congr (α:=α) κ j (fun i hi hlt => he i hi (by omega))]
  rw [hu, XDP_congr (α:=α) κ hj (fun i hi hlt => he i hi (by omega)),
    XDP_congr (α:=α) κ (Nat.succ_pos j) he,
    XDP_eq κ _ hj, XDP_eq κ _ (Nat.succ_pos j),
    (pair_eq α j hj).2.2.1, (pair_eq α j hj).2.2.2.2] at ht
  exact ht.2

theorem irrational_row_jump (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
    (b z κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    2 * Ch (row α j).c κ * XS α b z j κ -
      XU α κ (holeFT α b z κ) j - XS α b z (j+1) κ =
        2 * (row α j).σ * trP (canonRho α b z j) κ := by
  obtain ⟨r,hr,htr⟩ := rational_seq h0 h.le hi
  have hr0 := fun n => (hr n).1
  have hr2 := fun n => (hr n).2.1
  have hi' := (inf_of_irrational h0 h.le hi).isInf
  have ht := (hi'.row_stable h.le htr hr2 j)
  have hσ : Tendsto (fun n => (((row (r n) j).σ : ℝ) : ℂ)) atTop (𝓝 ((row α j).σ : ℝ)) :=
    tendsto_const_nhds.congr' (ht.1.mono fun n hn => congrArg (fun v : ℝ => (v : ℂ)) hn.2.2.symm)
  have hb := ((Ch_cont κ).tendsto _).comp ht.2.2
  have hx := (multipliers_limit h0 h hi hr0 hr2 htr b z κ hj).2.2.2
  have hx' := (multipliers_limit h0 h hi hr0 hr2 htr b z κ (Nat.succ_pos j)).2.2.2
  have hu := XU_limit h0 h hi hr0 hr2 htr b z κ j
  obtain ⟨hh,he,_,_,_,_,_,_,hρ⟩ := irrational_compactness h0 h hi hr0 hr2 htr
    (fun n => equil_lib (hr0 n) (hr2 n) b z) (equil_lib h0 h.le b z) hj
  have hint {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hs : Reached c (j+1)) :
      Integrable (canonRho c b z j) :=
    (equil_functionals hc hc' (equil_lib hc hc' b z)).1.int_ρ j
      ⟨hj, fun i hi hlt => hs i hi (by omega)⟩
  have hρ' := (trP_uniform (he.mono fun n hn => hint (hr0 n) (hr2 n) hn)
    (hint h0 h.le hh) hρ).tendsto_at κ
  refine tendsto_nhds_unique ((((hb.const_mul 2).mul hx).sub hu).sub hx')
    (((hσ.const_mul 2).mul hρ').congr' ?_)
  filter_upwards [he] with n hn
  exact (row_jump_reached (hr0 n) (hr2 n) b z κ hj hn).symm

#print axioms row_jump_reached
#print axioms irrational_row_jump
end Main
end XXZ.AnnalsGibbs.TBA
end

import AnnalsGibbs.ClaudeTBASmoothAx
import AnnalsGibbs.ClaudeTBAPlaneTop

/-!
Smoothness of the solution of (4.21)-(4.23) (08_easyplane.tex, end of the proof of Proposition 4.6).
In every row of a finite or infinite table T_j, H_j and l_j - l⁰_j have bounded integrable derivatives of
every order.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Smooth
open Axis (Reg)
open Plane

theorem cv_sub {k f g : ℝ → ℝ} (hk : Integrable k) (hf : BM f) (hg : BM g) (x : ℝ) :
    cv k (fun y => f y - g y) x = cv k f x - cv k g x := by
  have hi : ∀ F : ℝ → ℝ, BM F → Integrable (fun y => k (x - y) * F y) := fun F hF => by
    obtain ⟨M, hM⟩ := hF.bdd
    exact (hk.comp_sub_left x).mul_bdd hF.meas.aestronglyMeasurable (Eventually.of_forall hM)
  unfold cv
  rw [← integral_sub (hi f hf) (hi g hg)]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem sP_si {c : ℝ} (hc : 0 < c) : SI (sP c) := by
  rw [sP_eq hc]; exact sLine_si (by positivity)

theorem conv_sP_si {c : ℝ} (hc : 0 < c) {F : ℝ → ℝ} (hF : Reg volume F) : SI (cv (sP c) F) := by
  rw [sP_eq hc]; exact sLine_conv_si (by positivity) hF

theorem conv_dP_si {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {F : ℝ → ℝ} (hF : Reg volume F) : SI (cv (dP c d) F) := by
  obtain ⟨h1, h2, h3⟩ := max_parts hc hd
  have k1 : Axis.Ker volume (sP (min c d)) :=
    ⟨(den_sP h1).cont, (den_sP h1).nonneg, (den_sP h1).int, (den_sP h1).bdd⟩
  have k2 : Axis.Ker volume (kap |c - d| (max c d)) :=
    ⟨(den_kap h2 h3).cont, (den_kap h2 h3).nonneg, (den_kap h2 h3).int, (den_kap h2 h3).bdd⟩
  have hL : Axis.LX volume F := by
    obtain ⟨B, hB⟩ := hF.bdd
    exact ⟨hF.cont.aestronglyMeasurable, B, fun _ => 0, integrable_zero _ _ _,
      Eventually.of_forall fun x => by rw [add_zero]; exact hB x⟩
  have e : cv (dP c d) F = cv (sP (min c d)) (TBA.conv volume (kap |c - d| (max c d)) F) := by
    funext x
    have h := Axis.conv_assoc k1 k2 hL x
    rw [Axis.conv_swap, Axis.conv_swap] at h
    rw [show cv (sP (min c d)) (TBA.conv volume (kap |c - d| (max c d)) F) x = _ from h]
    unfold cv
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change dP c d (x - y) * F y = TBA.conv volume (sP (min c d)) (kap |c - d| (max c d)) (x - y) * F y
    rw [Axis.conv_swap]; rfl
  rw [e]
  exact conv_sP_si h1 (Axis.Reg.conv k2.int hF)

section Plane
variable {α b z : ℝ} {l T H : ℕ → ℝ → ℝ}

theorem dP_int {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : Integrable (dP c d) := (den_dP hc hd).int

/-- 𝒦 maps integrable bounded rows to smooth rows. -/
theorem KP_si {J : ℕ∞} (hJ : IsLen α J) {F : ℕ → ℝ → ℝ} (hF : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (F i))
    {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ J) : SI (KP α J F j) := by
  have hc := IsLen.c_pos hJ hj hj2
  have s1 : SI (fun x => if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * Plane.conv (sP (row α j).c) (F (j-1)) x else 0) := by
    by_cases h : 2 ≤ j
    · simp only [ite_eq_left h]
      exact SI.smul _ (conv_sP_si hc (hF (j-1) (by omega) (le_trans (by exact_mod_cast Nat.sub_le j 1) hj2)))
    · simp only [ite_eq_right h]
      have := SI.smul 0 (sP_si hc)
      simpa only [zero_mul] using this
  have s2 : SI (fun x => if (j:ℕ∞) < J then Plane.conv (sP (row α (j+1)).c) (F (j+1)) x else 0) := by
    by_cases h : (j:ℕ∞) < J
    · have h2 : ((j+1 : ℕ):ℕ∞) ≤ J := by exact_mod_cast Order.add_one_le_of_lt h
      simp only [ite_eq_left h]
      exact conv_sP_si (IsLen.c_pos hJ (by omega) h2) (hF (j+1) (by omega) h2)
    · simp only [ite_eq_right h]
      have := SI.smul 0 (sP_si hc)
      simpa only [zero_mul] using this
  classical
  have s3 : SI (fun x => if (row α j).sw then Plane.conv (dP (row α j).c (row α j).d) (F j) x else 0) := by
    by_cases h : (row α j).sw
    · simp only [ite_eq_left h]
      exact conv_dP_si hc h.1 (hF j hj hj2)
    · simp only [ite_eq_right h]
      have := SI.smul 0 (sP_si hc)
      simpa only [zero_mul] using this
  exact SI.add (SI.add s1 s2) s3

/-- q_j = θ(l - γ) + θ(l + γ) in the terminal row, θ(l) in the other rows. -/
theorem qP_sb (j : ℕ) {f : ℝ → ℝ} (hf : SB f) : SB (fun x => qP α z j (f x)) := by
  by_cases hd : (row α j).d = 0
  · have e : (fun x => qP α z j (f x)) = fun x => fill (f x + (-(row α j).gam z)) + fill (f x + (row α j).gam z) := by
      funext x
      have a1 : 1 - (1 + Real.exp (f x - (row α j).gam z))⁻¹ = fill (f x + (-(row α j).gam z)) := by
        rw [← one_sub_fill, ← sub_eq_add_neg]; ring
      have a2 : (1 + Real.exp (-f x - (row α j).gam z))⁻¹ = fill (f x + (row α j).gam z) := by
        unfold fill
        rw [show -f x - (row α j).gam z = -(f x + (row α j).gam z) by ring, Real.exp_neg]
        have h1 := Real.exp_pos (f x + (row α j).gam z)
        field_simp
        ring
      unfold qP thp thm
      rw [ite_eq_left hd, a1, a2]
    rw [e]
    exact SB.add (fill_sb (SB.add hf (sb_const _))) (fill_sb (SB.add hf (sb_const _)))
  · have e : (fun x => qP α z j (f x)) = fun x => fill (f x) := by
      funext x; unfold qP fill; rw [ite_eq_right hd]
    rw [e]; exact fill_sb hf

/-- The constants solve the nonlinear equations at b = 0. -/
theorem lP0_solves (h0 : 0 < α) (h : α ≤ 1/2) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (x : ℝ) :
    lP0 α z j = KP α (len α) (fun i _ => hP α z i (lP0 α z i)) j x := by
  have h1 := (planeSol h0 h 0 z).nl j hj hj2 x
  have h2 : ∀ i y, (dev α 0 z i).fn y = 0 := fun i y => by
    have h3 := dev_le h0 h 0 z i y
    have h4 : ampl α 0 = 0 := by unfold ampl; ring
    rw [h4, abs_zero, zero_mul] at h3
    exact abs_nonpos_iff.1 h3
  simp only [h2, add_zero, mul_zero, zero_mul, ite_self, zero_add] at h1
  exact h1

/-- 𝒦 is linear. -/
theorem KP_sub {J : ℕ∞} (hJ : IsLen α J) {F G : ℕ → ℝ → ℝ} (hF : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → BM (F i))
    (hG : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → BM (G i)) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ J) (x : ℝ) :
    KP α J (fun i y => F i y - G i y) j x = KP α J F j x - KP α J G j x := by
  classical
  have hc := IsLen.c_pos hJ hj hj2
  unfold KP
  have e1 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * Plane.conv (sP (row α j).c) (fun y => F (j-1) y - G (j-1) y) x else 0) =
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * Plane.conv (sP (row α j).c) (F (j-1)) x else 0) -
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * Plane.conv (sP (row α j).c) (G (j-1)) x else 0) := by
    by_cases h : 2 ≤ j
    · have h2 : ((j-1 : ℕ):ℕ∞) ≤ J := le_trans (by exact_mod_cast Nat.sub_le j 1) hj2
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h,
        show Plane.conv (sP (row α j).c) (fun y => F (j-1) y - G (j-1) y) x = _ from
          cv_sub (integrable_sP hc) (hF _ (by omega) h2) (hG _ (by omega) h2) x, mul_sub]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  have e2 : (if (j:ℕ∞) < J then Plane.conv (sP (row α (j+1)).c) (fun y => F (j+1) y - G (j+1) y) x else 0) =
      (if (j:ℕ∞) < J then Plane.conv (sP (row α (j+1)).c) (F (j+1)) x else 0) -
      (if (j:ℕ∞) < J then Plane.conv (sP (row α (j+1)).c) (G (j+1)) x else 0) := by
    by_cases h : (j:ℕ∞) < J
    · have h2 : ((j+1 : ℕ):ℕ∞) ≤ J := by exact_mod_cast Order.add_one_le_of_lt h
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      exact cv_sub (integrable_sP (IsLen.c_pos hJ (by omega) h2)) (hF _ (by omega) h2) (hG _ (by omega) h2) x
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  have e3 : (if (row α j).sw then Plane.conv (dP (row α j).c (row α j).d) (fun y => F j y - G j y) x else 0) =
      (if (row α j).sw then Plane.conv (dP (row α j).c (row α j).d) (F j) x else 0) -
      (if (row α j).sw then Plane.conv (dP (row α j).c (row α j).d) (G j) x else 0) := by
    by_cases h : (row α j).sw
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      exact cv_sub (dP_int hc h.1) (hF _ hj hj2) (hG _ hj hj2) x
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  rw [e1, e2, e3]
  ring

/-- The three functions of a row in the class of smooth functions. -/
theorem plane_si (h0 : 0 < α) (h : α ≤ 1/2) {J : ℕ∞} (hJ : IsLen α J) (S : PlaneSol α J b z l T H)
    (hl : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (fun x => l i x - lP0 α z i))
    (hT : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (T i)) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ J) :
    SI (T j) ∧ SI (H j) ∧ SI (fun x => l j x - lP0 α z j) := by
  have hN : J = len α := hJ.eq_len
  have cl : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Continuous (l i) := fun i h1 h2 => by
    have h3 : Continuous (fun x => (l i x - lP0 α z i) + lP0 α z i) := (hl i h1 h2).cont.add continuous_const
    simpa only [sub_add_cancel] using h3
  -- the holes
  have rH : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (H i) := fun i h1 h2 => by
    have e : H i = fun x => qP α z i (l i x) * T i x := funext (S.hole i h1 h2)
    rw [e]
    refine reg_mul (dom_one.2 ⟨(continuous_qP α z h1).comp (cl i h1 h2), 2, fun x => ?_⟩) (hT i h1 h2)
    rw [abs_of_pos (qP_pos α z i _)]; exact qP_le_two α z h1 _
  -- the differences h - h⁰
  have rh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (fun x => hP α z i (l i x) - hP α z i (lP0 α z i)) := fun i h1 h2 => by
    have h3 := hl i h1 h2
    have hb : ∀ x, |hP α z i (l i x) - hP α z i (lP0 α z i)| ≤ 2 * |l i x - lP0 α z i| := fun x => by
      rw [hP_eq α z h1 (l i x), hP_eq α z h1 (lP0 α z i), sub_self, phi_zero, add_zero, add_sub_cancel_left]
      exact abs_phi_le (wt_wt α i z) _
    have hc : Continuous (fun x => hP α z i (l i x) - hP α z i (lP0 α z i)) :=
      ((continuous_hP α z h1).comp (cl i h1 h2)).sub continuous_const
    obtain ⟨B, hB⟩ := h3.bdd
    exact ⟨hc, (h3.int.abs.const_mul 2).mono' hc.aestronglyMeasurable (Eventually.of_forall hb), 2 * B,
      fun x => (hb x).trans (by linarith [hB x])⟩
  have hs1 : SI (fun x => if j = 1 then sP α x else 0) := by
    by_cases h1 : j = 1
    · simp only [ite_eq_left h1]; exact sP_si h0
    · simp only [ite_eq_right h1]
      have := SI.smul 0 (sP_si h0)
      simpa only [zero_mul] using this
  have sT : SI (T j) := by
    have e : T j = fun x => (if j = 1 then sP α x else 0) + (row α j).σ * KP α J (fun i y => (row α i).σ * H i y) j x :=
      funext (S.lin j hj hj2)
    rw [e]
    exact SI.add hs1 (SI.smul _ (KP_si hJ (fun i h1 h2 => (rH i h1 h2).smul _) hj hj2))
  have sl : SI (fun x => l j x - lP0 α z j) := by
    have e : (fun x => l j x - lP0 α z j) = fun x => 4 * π * b * Real.sin (π * α) * (if j = 1 then sP α x else 0) +
        KP α J (fun i y => hP α z i (l i y) - hP α z i (lP0 α z i)) j x := by
      funext x
      have h3 : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → BM (fun y => hP α z i (l i y)) := fun i h1 h2 => by
        have h4 : BM (fun y => (hP α z i (l i y) - hP α z i (lP0 α z i)) + hP α z i (lP0 α z i)) :=
          (rh i h1 h2).bm.add (BM.const _)
        simpa only [sub_add_cancel] using h4
      rw [KP_sub hJ h3 (fun i _ _ => BM.const _) hj hj2, S.nl j hj hj2 x]
      have h4 := lP0_solves h0 h z hj (hN ▸ hj2) x
      rw [← hN] at h4
      rw [← h4, add_sub_assoc]
      congr 1
      split_ifs <;> ring
    rw [e]
    exact SI.add (SI.smul _ hs1) (KP_si hJ rh hj hj2)
  have sH : SI (H j) := by
    have h1 : SB (l j) := by
      have e : l j = fun x => (l j x - lP0 α z j) + lP0 α z j := by funext x; ring
      rw [e]; exact SB.add sl.toB (sb_const _)
    have e : H j = fun x => qP α z j (l j x) * T j x := funext (S.hole j hj hj2)
    rw [e]
    exact SB.mulI (qP_sb j h1) sT
  exact ⟨sT, sH, sl⟩

/-- **Smoothness for 0 < α ≤ 1/2.**  Let l, T, H solve (4.22), with l_j - l⁰_j and T_j continuous, bounded
and integrable.  In every row T_j, H_j and l_j - l⁰_j are C^∞ and every derivative is continuous, bounded
and integrable. -/
theorem smooth_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) {J : ℕ∞} (hJ : IsLen α J) (S : PlaneSol α J b z l T H)
    (hl : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (fun x => l i x - lP0 α z i))
    (hT : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → Reg volume (T i)) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ J) :
    (ContDiff ℝ ∞ (T j) ∧ ∀ k, Reg volume (iteratedDeriv k (T j))) ∧
    (ContDiff ℝ ∞ (H j) ∧ ∀ k, Reg volume (iteratedDeriv k (H j))) ∧
    (ContDiff ℝ ∞ (fun x => l j x - lP0 α z j) ∧
      ∀ k, Reg volume (iteratedDeriv k (fun x => l j x - lP0 α z j))) := by
  obtain ⟨sT, sH, sl⟩ := plane_si h0 h hJ S hl hT hj hj2
  have hc : ∀ f : ℝ → ℝ, Reg volume f → Continuous f := fun f hf => hf.cont
  exact ⟨Sm.iter hc sT, Sm.iter hc sH, Sm.iter hc sl⟩

/-- The solution of (4.22) with its hypotheses verified, for every b, z and 0 < α ≤ 1/2, on finite and
infinite tables. -/
theorem solution_si (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    SI (tot α b z j).fn ∧ SI (hole α b z j).fn ∧ SI (dev α b z j).fn := by
  have hreg : ∀ f : BInt, Reg volume f.fn := fun f =>
    ⟨f.fn.continuous, f.integrable, ‖f.fn‖, fun x => f.fn.norm_coe_le_norm x⟩
  have h1 := plane_si h0 h (isLen_len h0 h) (planeSol h0 h b z)
    (fun i _ _ => by simpa only [add_sub_cancel_left] using hreg (dev α b z i)) (fun i _ _ => hreg _) hj hj2
  simpa only [add_sub_cancel_left] using h1

/-- **Smoothness of the solution** of Lemma 4.5 and of its limits at irrational angles. -/
theorem smooth_solution (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    (ContDiff ℝ ∞ (tot α b z j).fn ∧ ∀ k, Reg volume (iteratedDeriv k (tot α b z j).fn)) ∧
    (ContDiff ℝ ∞ (hole α b z j).fn ∧ ∀ k, Reg volume (iteratedDeriv k (hole α b z j).fn)) ∧
    (ContDiff ℝ ∞ (dev α b z j).fn ∧ ∀ k, Reg volume (iteratedDeriv k (dev α b z j).fn)) := by
  obtain ⟨sT, sH, sl⟩ := solution_si h0 h b z hj hj2
  have hc : ∀ f : ℝ → ℝ, Reg volume f → Continuous f := fun f hf => hf.cont
  exact ⟨Sm.iter hc sT, Sm.iter hc sH, Sm.iter hc sl⟩

end Plane

#print axioms smooth_easyPlane
#print axioms smooth_solution
end XXZ.AnnalsGibbs.TBA.Smooth

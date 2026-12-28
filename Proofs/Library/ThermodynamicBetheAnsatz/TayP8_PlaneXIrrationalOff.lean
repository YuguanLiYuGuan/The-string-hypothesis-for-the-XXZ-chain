import AnnalsGibbs.ClaudeTBATayP5
import AnnalsGibbs.ClaudeTBASplitA2

/-!
(4.28) for 0 < α ≤ 1/2 from the second line of (3.19) and the data (3.16), both given only for x ≠ 0 (08_easyplane.tex:156-170,
327-332, 464-466; 04_inversion.tex:17-21, 362-376).

The estimates of Section 3.2 hold off the line x = 0, so the function I_{D_k} of the text is known to be harmonic there only.  On
each side of the line it is determined by its values and normal derivatives on the midline.  It therefore agrees there with the
function `Ang.JD`, which is harmonic in the whole strip and satisfies (4.28).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Smooth Taylor

/-- The data (3.16) for the row k and the function d(x) = d_{D_k}(x; b, z), given only for x ≠ 0, where the estimates of Section 3.2
hold: I(x,y) is harmonic for |y| < πc_k, x ≠ 0, and for x ≠ 0 it is zero at y = 0 with the normal derivative
Im d(x) + ∂_y H^{edge}_{D_k}(x,0). -/
structure NormalOff (α : ℝ) (k : ℕ) (d : ℝ → ℂ) (I : ℝ → ℝ → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) (Inv.offLines (π * (row α k).c) {0})
  zero : ∀ x, x ≠ 0 → I x 0 = 0
  normal : ∀ x, x ≠ 0 → HasDerivAt (I x)
    ((d x).im + deriv (fun y => Ang.edgeH α ((row α k).u + (row α k).v) (Ang.wP α k (x, y))) 0) 0

variable {α z b : ℝ} {k : ℕ}

theorem NormalData.off {d : ℝ → ℂ} {I : ℝ → ℝ → ℝ} (h : NormalData α k d I) : NormalOff α k d I :=
  ⟨fun w hw => h.harm w hw.1, fun x _ => h.zero x, h.normal⟩

/-- If Im d_{D_k}/π = f_{D_k} on the midline for x ≠ 0, then a function with the data (3.16) for x ≠ 0 satisfies
∂_y I(x,y) = π C_{y/π} X_{D_k}(x) for x ≠ 0 and |y| < πc_k. -/
theorem NormalOff.deriv_eq (h0 : 0 < α) (h1 : α ≤ 1/2) (hk1 : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {d : ℝ → ℂ} {I : ℝ → ℝ → ℝ}
    (hd : ∀ x, x ≠ 0 → (d x).im / π = fDf α (fun j => (hole α b z j).fn) k x) (hI : NormalOff α k d I) {x y : ℝ} (hx : x ≠ 0)
    (hy : |y| < π * (row α k).c) : HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y := by
  have hL := isLen_len h0 h1
  have hT : 0 < π * (row α k).c := mul_pos Real.pi_pos (hL.c_pos hk1 hk2)
  obtain ⟨j1, j2, j3⟩ := Ang.exists_I hL b z hk1 hk2
  have hJN := (normalData_iff h0 h1 hk1 hk2 hd).2 ⟨j1, j2, j3⟩
  generalize Ang.JD α (Ang.hE (len α) α b z) k = J at j1 j2 j3 hJN
  have key : ∀ ζ ∈ Inv.offLines (π * (row α k).c) {0}, I ζ.re ζ.im - J ζ.re ζ.im = 0 := fun ζ hζ => by
    refine Inv.harm_unique hT isClosed_singleton (u := fun w => I w.re w.im - J w.re w.im) (fun w hw => ?_) (fun x hx => ?_)
      (fun x hx => ?_) hζ
    · refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1
        ((hI.harm w hw).add ((j1 w hw.1).const_smul (c := (-1:ℝ))))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · beta_reduce
      rw [Complex.ofReal_re, Complex.ofReal_im, hI.zero x hx, j2 x, sub_zero]
    · have h2 : HasDerivAt (fun y : ℝ => I x y - J x y) 0 0 :=
        ((hI.normal x hx).sub (hJN.normal x hx)).congr_deriv (sub_self _)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  have h5 := (prop_4_6_continuation h0 h1 b z hk1 hk2 j1 j2 j3).1 x y hy
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with v hv
  have e1 : ((x:ℂ) + v * Complex.I).re = x := by simp
  have e2 : ((x:ℂ) + v * Complex.I).im = v := by simp
  have h6 := key (x + v * Complex.I) ⟨by rw [e2]; exact hv, by rw [e1]; exact hx⟩
  rw [e1, e2] at h6
  exact sub_eq_zero.1 h6

/-- **(4.28) at a rational angle**, with (3.19) and (3.16) only for x ≠ 0. -/
theorem planeX_rational_off (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) (hk1 : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α)
    {d : ℝ → ℝ → ℂ} (hd : ∀ x, x ≠ 0 → RespPlane α z k x (d x)) {I : ℝ → ℝ → ℝ} (hI : NormalOff α k (fun x => d x b) I) :
    (∀ x, x ≠ 0 → (d x b).im / π = fDf α (fun j => (hole α b z j).fn) k x) ∧
      ∀ x y : ℝ, x ≠ 0 → |y| < π * (row α k).c → HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y := by
  have h2 := fun x hx => ((hd x hx).response h0 h1 hq hk1 hk2 b).2
  exact ⟨h2, fun x y hx hy => hI.deriv_eq h0 h1 hk1 hk2 h2 hx hy⟩

/-- **(4.28) at an irrational angle**, with (3.19) and (3.16) only for x ≠ 0. -/
theorem planeX_irrational_off (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hk : 1 ≤ k) {d : ℝ → ℝ → ℝ → ℂ}
    (hd : ∀ x, x ≠ 0 → RespAngle α b z k x (d x)) {I : ℝ → ℝ → ℝ} (hI : NormalOff α k (fun x => d x α b) I) :
    (∀ x, x ≠ 0 → (d x α b).im / π = fDf α (fun j => (hole α b z j).fn) k x) ∧
      ∀ x y : ℝ, x ≠ 0 → |y| < π * (row α k).c → HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y := by
  have hk2 : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h1).2 hi]; exact le_top
  have h2 := fun x hx => ((hd x hx).response h0 h1 hi hk).2
  exact ⟨h2, fun x y hx hy => hI.deriv_eq h0 h1 hk hk2 h2 hx hy⟩

#print axioms NormalData.off
#print axioms NormalOff.deriv_eq
#print axioms planeX_rational_off
#print axioms planeX_irrational_off

end XXZ.AnnalsGibbs.TBA.Plane
end

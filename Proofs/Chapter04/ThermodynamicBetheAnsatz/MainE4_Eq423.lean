import AnnalsGibbs.ClaudeTBAMainE2
import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBASmoothPl
import AnnalsGibbs.ClaudeTBAGap

/-!
Statement file for (4.23) and (4.24) (08_easyplane.tex, l. 65-87): the last row of a finite table and the constant solution at
b = 0.  The notation is that of `ClaudeTBAMainE2`: `pair α j` = (u_j, A_j, σ_j, v_j, B_j), γ = (u+v)z/2, h_j = `hP₀ α z j l_j`,
ϑ_± = `thetaP α z (±1) j l_j`, q_j = `qP₀ α z j l_j`, l⁰_j = `l0P α z j`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2)
include h0 h

/-- **(4.22), (4.23)** (08_easyplane.tex, l. 62-79).  In every row q_j = ∂h_j/∂l_j.  In the last row J of a finite table, with
s = u_J + v_J, h_J = log(1 + 2cosh(γ)e^l + e^{2l}), ϑ_± = (1 + e^{±l-γ})⁻¹, ∂_z h_J|_l = (s/2)(ϑ_+ + ϑ_- - 1) and
H_J = q_JT_J = T_J - ρ_+ + ρ_- for ρ_± = T_Jϑ_±. -/
theorem eq_4_23 (z l : ℝ) :
    (∀ j, 1 ≤ j → Reached α j → HasDerivAt (hP₀ α z j) (qP₀ α z j l) l) ∧
    ∀ J, StopsAt α J → ∀ s : ℕ, s = (pair α J).u + (pair α J).v →
      hP₀ α z J l = Real.log (1 + 2 * Real.cosh (s * z / 2) * Real.exp l + Real.exp (2 * l)) ∧
      thetaP α z 1 J l = (1 + Real.exp (l - s * z / 2))⁻¹ ∧ thetaP α z (-1) J l = (1 + Real.exp (-l - s * z / 2))⁻¹ ∧
      HasDerivAt (fun z => hP₀ α z J l) (s / 2 * (thetaP α z 1 J l + thetaP α z (-1) J l - 1)) z ∧
      ∀ T : ℝ, qP₀ α z J l * T = T - T * thetaP α z 1 J l + T * thetaP α z (-1) J l := by
  have hL := isLen_len h0 h
  refine ⟨fun j h1 h2 => ?_, fun J hJ s hs => ?_⟩
  · have h3 := (reached_iff h0 h j).1 h2
    rw [hP₀_eq hL h1 h3, qP₀_eq hL h1 h3]
    exact hasDerivAt_hP α z h1 l
  · subst hs
    have hJ' := (stopsAt_iff h0 h J).1 hJ
    have h1 := hJ'.one_le
    have h2 : (J:ℕ∞) = len α := hJ'.isLen.eq_len
    have h3 : ¬ (pair α J).B < (pair α J).A := fun h4 => ((lt_iff_row hL h1 h2.le).2.1 h4).ne h2
    have hd : (row α J).d = 0 := not_not.1 fun h4 => h3 ((lt_iff_row hL h1 h2.le).1.2 h4)
    refine ⟨by unfold hP₀; rw [ite_eq_right h3], by unfold thetaP; rw [one_mul], by unfold thetaP; rw [neg_one_mul], ?_,
      fun T => by unfold qP₀; rw [ite_eq_right h3]; ring⟩
    have e1 : (fun z => hP₀ α z J l) = fun z => hP α z J l := funext fun z => by rw [hP₀_eq hL h1 h2.le]
    rw [e1, (thetaP_eq h1 z l).1, (thetaP_eq h1 z l).2, (pair_eq α J h1).1, (pair_eq α J h1).2.2.2.1]
    exact hasDerivAt_hP_z hd z l

/-- **(4.24)** (08_easyplane.tex, l. 80-87).  The constants l⁰_j solve (4.22) at b = 0 in every row, where 1 + e^{l⁰_j} is
(χ_D/χ_v)², D = u + v, in an ordinary row and e^{l⁰_J} = χ_u/χ_v in the last row of a finite table.  For all u, v ≥ 0:
χ_D² - χ_v² = χ_uχ_{u+2v} and χ_u² + χ_v² + 2cosh(sz/2)χ_uχ_v = χ_s², s = u + v. -/
theorem eq_4_24 (z : ℝ) :
    (∀ j, 1 ≤ j → Reached α j → ∀ x, l0P α z j = KopP α (fun i _ => hP₀ α z i (l0P α z i)) j x) ∧
    (∀ j, 1 ≤ j → Reached α j → (pair α j).B < (pair α j).A →
      1 + Real.exp (l0P α z j) = (chiP z ((pair α j).u + (pair α j).v) / chiP z (pair α j).v) ^ 2) ∧
    (∀ J, StopsAt α J → Real.exp (l0P α z J) = chiP z (pair α J).u / chiP z (pair α J).v) ∧
    ∀ u v : ℕ, chiP z (u + v) ^ 2 - chiP z v ^ 2 = chiP z u * chiP z (u + 2 * v) ∧
      chiP z u ^ 2 + chiP z v ^ 2 + 2 * Real.cosh (((u + v : ℕ) : ℝ) * z / 2) * chiP z u * chiP z v = chiP z (u + v) ^ 2 := by
  have hL := isLen_len h0 h
  refine ⟨fun j h1 h2 x => ?_, fun j h1 h2 h3 => ?_, fun J hJ => ?_, fun u v => ⟨chi_sq_sub z u v, chi_terminal z u v⟩⟩
  · have h3 := (reached_iff h0 h j).1 h2
    rw [KopP_eq hL h1 h3, l0P_eq hL h1 h3, Smooth.lP0_solves h0 h z h1 h3 x]
    refine KP_congr' hL h1 h3 (fun i h4 h5 => funext fun _ => ?_) x
    rw [hP₀_eq hL h4 h5, l0P_eq hL h4 h5]
  · have h4 := (reached_iff h0 h j).1 h2
    rw [l0P_eq hL h1 h4, one_add_exp_lP0 α z h1 ((lt_iff_row hL h1 h4).1.1 h3), (pair_eq α j h1).1, (pair_eq α j h1).2.2.2.1]
    rfl
  · have hJ' := (stopsAt_iff h0 h J).1 hJ
    have h1 := hJ'.one_le
    have h2 : (J:ℕ∞) = len α := hJ'.isLen.eq_len
    have hd : (row α J).d = 0 := not_not.1 fun h4 =>
      ((lt_iff_row hL h1 h2.le).2.1 ((lt_iff_row hL h1 h2.le).1.2 h4)).ne h2
    rw [l0P_eq hL h1 h2.le, exp_lP0_terminal α z h1 hd, (pair_eq α J h1).1, (pair_eq α J h1).2.2.2.1]
    rfl

#print axioms eq_4_23
#print axioms eq_4_24
end XXZ.AnnalsGibbs.TBA.Main
end

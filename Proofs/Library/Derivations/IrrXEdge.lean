import AFOIrrXMicro

/-! Continuity of both logarithmic terms and convergence of the physical I_D. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane
open XXZ.AnnalsGibbs.TBA.Inv (ID edge0 edgeD dimR)
variable {α b z x y : ℝ} {a : ℕ → ℝ} {j : ℕ}

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

theorem rowI_limit (b z : ℝ) (hj : 1 ≤ j) (hx : x ≠ 0)
    (hy : |y| < π * (row α j).c) :
    Tendsto (fun n => rowI (a n) b z j x y) atTop (𝓝 (rowI α b z j x y)) := by
  have hL := inf_of_irrational h0 h.le hi
  have hd := hL.isInf.d_tendsto h.le ha ha2 j
  have hs := (hL.isInf.row_stable h.le ha ha2 j).1
  have hp : Tendsto (fun n => Ang.phD (a n) j) atTop (𝓝 (Ang.phD α j)) := by
    unfold Ang.phD
    refine (((tendsto_const_nhds.sub (hd.const_mul (row α j).σ)).const_mul π).sub
      ((ha.const_mul π).const_mul (((row α j).u:ℝ)+(row α j).v))).congr' ?_
    filter_upwards [hs] with n hn
    rw [hn.1,hn.2.1,hn.2.2]
  let w : ℂ := x + y * Complex.I
  have hw : w ∈ Smooth.strip (π * (row α j).c) := by simpa [Smooth.strip,w] using hy
  obtain ⟨k,hk⟩ := Ang.phD_int α j
  have G := Inv.geo_plane (π*α) k (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hk] at G
  obtain ⟨_,_,g0,gD,_⟩ := Inv.edges_row (D:=dimR α j) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row hL hj le_top hζ)
  have ht := (ha.const_mul π).prodMk_nhds hp
  have hdim := ha.eventually (row_constant h0 h.le hi j)
  have hG (g : (ℂ → ℂ) → ℝ → ℝ → ℕ → ℂ → ℂ)
      (hc : Continuous (fun p : ℝ × ℝ => g Complex.sinh p.1 p.2 (dimR α j) w))
      (hne : g Complex.sinh (π*α) (Ang.phD α j) (dimR α j) w ≠ 0) :
      Tendsto (fun n => Real.log ‖g Complex.sinh (π*a n) (Ang.phD (a n) j) (dimR (a n) j) w‖)
        atTop (𝓝 (Real.log ‖g Complex.sinh (π*α) (Ang.phD α j) (dimR α j) w‖)) := by
    refine ((Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto.comp
      (((hc.tendsto _).comp ht).norm)).congr' ?_
    filter_upwards [hdim] with n hn
    rw [hn.1]; rfl
  have h1 := hG edge0 (by unfold edge0 Inv.shiftD; fun_prop) (g0 w hw)
  have h2 := hG Inv.edgeD (by unfold Inv.edgeD Inv.shiftD; fun_prop) (gD w hw)
  exact ((h2.sub h1).div_const 2).add (vertical_integral h0 h hi ha0 ha2 ha b z hj hx hy)

#print axioms rowI_limit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

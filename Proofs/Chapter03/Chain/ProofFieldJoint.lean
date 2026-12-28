import ProofFieldJointSin
import ProofFieldJointLin
import ProofFieldJointMean
import Bridge.StepsAngleTay

/-! Joint continuity of the isotropic density at each point of the open strip off the excluded line. -/

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Filter
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

theorem rat_centre_continuous {T : Type} [TopologicalSpace T] [CompactSpace T]
    {x y b z Δ : T → ℝ} (M : ℕ) (cx : Continuous x) (cy : Continuous y)
    (hx : ∀ s, x s ≠ 0) (hy : ∀ s, |y s| < 1)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Continuous (fun s => centreR
      (localF id (M+1) Complex.I (Product.Rational.pt (M+1) (x s) (y s)))
      (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) (b s) (z s) (Δ s)) := by
  let u (s:T) := Product.Rational.pt (M+1) (x s) (y s)
  have hu : Continuous u := by unfold u Product.Rational.pt; fun_prop
  have h0 (s:T) : (u s).re ≠ 0 := by
    unfold u
    rw [pt_re]
    exact div_ne_zero (hx s) two_ne_zero
  have hl := fun s => laws_rat (h0 s) M
  have hc := LinearWeight.derR_continuous (M:=M+1) hu h0
  obtain ⟨R,hR,hr⟩ := pass_bound M cx cy hy hx
  obtain ⟨W,g,hW,hg,hw⟩ := res_decay_compact M cx cy hx hy hb hz hΔ
  obtain ⟨B,K,δ,hs⟩ := capsR_compact hb hz hΔ hl hc hR (fun s n i j => hr s n false i j) hW hg hw
  exact centreR_compact hb hz hΔ hl hc (fun s => respR_preserves (graded_localF rfl (u s))) hs

/-- Joint continuity in b, z and ζ within the rational regime Δ = 1. -/
theorem dRat_joint {b z : ℝ} {ζ : ℂ} {D : ℕ} (hD : 2 ≤ D)
    (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℂ => dRat p.1 p.2.1 D p.2.2) (b,z,ζ) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  have cf : Continuous fun p : ℝ × ℝ × ℂ => p.2.2.re := by fun_prop
  have cg : Continuous fun p : ℝ × ℝ × ℂ => |p.2.2.im| := by fun_prop
  have near : ∀ᶠ p : ℝ × ℝ × ℂ in 𝓝 (b,z,ζ), p.2.2.re ≠ 0 ∧ |p.2.2.im| < 1 :=
    (cf.continuousAt.eventually_ne hx).and (cg.continuousAt.eventually_lt_const hy)
  obtain ⟨S,hS,hs,hK⟩ := LocallyCompactSpace.local_compact_nhds (b,z,ζ)
    {p : ℝ × ℝ × ℂ | p.2.2.re ≠ 0 ∧ |p.2.2.im| < 1} near
  have hT : CompactSpace S := isCompact_iff_compactSpace.mp hK
  have hc := rat_centre_continuous (T:=S) (x:=fun s => s.1.2.2.re) (y:=fun s => s.1.2.2.im)
    (b:=fun s => s.1.1) (z:=fun s => s.1.2.1) (Δ:=fun _ => 1) M
    (by fun_prop) (by fun_prop) (fun s => (hs s.property).1) (fun s => (hs s.property).2)
    (by fun_prop) (by fun_prop) continuous_const
  simp only [dRat_centre]
  apply ContinuousOn.continuousAt (s:=S) _ hS
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc

/-- The two conclusions on the very same open strips as the holomorphy statements.
Fix the dimension and, for the easy-plane rows, the phase. -/
theorem dSin_regular {Δ : Set.Ioi (1:ℝ)} (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    DifferentiableOn ℂ (dSin Δ.property b z D)
      (Inv.offLines (Real.arcosh Δ.val) {x | Real.sin x = 0}) ∧
    ∀ ζ ∈ Inv.offLines (Real.arcosh Δ.val) {x | Real.sin x = 0},
      ContinuousAt (fun p : Set.Ioi (1:ℝ) × ℝ × ℝ × ℂ =>
        dSin p.1.property p.2.1 p.2.2.1 D p.2.2.2) (Δ,b,z,ζ) := by
  refine ⟨dSin_holomorphic Δ.property b z hD, fun ζ hζ => dSin_joint D hζ.1 ?_⟩
  exact Inversion.Reorder.Sine.sin_half (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hζ.2)

theorem dRat_regular (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    DifferentiableOn ℂ (dRat b z D) (Inv.offLines 1 {0}) ∧
    ∀ ζ ∈ Inv.offLines 1 {0},
      ContinuousAt (fun p : ℝ × ℝ × ℂ => dRat p.1 p.2.1 D p.2.2) (b,z,ζ) :=
  ⟨dRat_holomorphic b z hD, fun _ hζ => dRat_joint hD hζ.1 hζ.2⟩

open scoped Real
open StringsIX.Resonance.Model (linkTemperature_pos)

theorem dMean_regular {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ Plane.len α) :
    DifferentiableOn ℂ (dMean (Inv.dimR α j - 2) (π*α) (parityD α j) b z)
      (Inv.offLines (π * (Plane.row α j).c) {0}) ∧
    ∀ ζ ∈ Inv.offLines (π * (Plane.row α j).c) {0},
      ContinuousAt (fun p : ℝ × ℝ × ℝ × ℂ =>
        dMean (Inv.dimR α j - 2) p.1 (parityD α j) p.2.1 p.2.2.1 p.2.2.2) (π*α,b,z,ζ) :=
  ⟨Steps.dMean_hol h0 h1 b z hj hj2, fun _ hζ =>
    dMean_joint hζ.2 (row_admissible h0 h1 hj hj2 hζ.1)
      (Clu.bergamaschiChen _ (linkTemperature_pos _ _ _))⟩

#print axioms dSin_regular
#print axioms dRat_regular
#print axioms dMean_regular
#print axioms dSin_joint
#print axioms rat_centre_continuous
#print axioms dRat_joint
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end

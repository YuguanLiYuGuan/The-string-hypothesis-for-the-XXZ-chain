import AFRURemainder
/-! Proposition 3.6 in the easy axis, with uniformly bounded real end fields. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 650000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Product.ScalarQuotient
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) {D : ℕ} (hD : 2 ≤ D)

include hε hK hD in
theorem mean_sup_ends_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ false L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ false a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ closed_sin) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |Δ|
  obtain ⟨_,hρ⟩ := boxFree Δ R ε
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let r : Boxes β W → ℝ := fun s => s.2.2.val
  let x : Boxes β W → ℝ := fun s => s.1.val.re
  let y : Boxes β W → ℝ := fun s => s.1.val.im
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop

  let t := Real.arcosh Δ
  have ht : 0 < t := Real.arcosh_pos hΔ
  let v (s : Boxes β W) := Product.Sine.pt (M+1) t (x s) (y s)
  have hv : Continuous v := by unfold v Product.Sine.pt; fun_prop
  have hd := hs.trans (domain_sin t 0 0).le
  have hne (s : Boxes β W) : Real.sin (x s) ≠ 0 := (hd s.1.property).1
  have hh (s : Boxes β W) : Real.sin (x s/2) ≠ 0 :=
    Inversion.Reorder.Sine.sin_half (by rw [show 2*(x s /2) = x s by ring]; exact hne s)
  have hy' (s : Boxes β W) : |y s| < t := (hd s.1.property).2
  have hn (s : Boxes β W) : Real.sin (2*(v s).im) ≠ 0 :=
    (SineEnds.mk t 0 0).point_ne (M+1) (y s) (hne s)
  have hfamily := EndWeights.sine_family ht hl hr hv hn M (M+2) (M+2)
  obtain ⟨F,hF,hf⟩ := hfamily.bound
  have hp := Product.Sine.reg (M+1) ht
  have hcost := Product.trCost_pos hp
  obtain ⟨A,hA,hleft⟩ := Product.Sine.compact_operator (M:=M) continuous_const hx hy hy' hh
  obtain ⟨B,γ,hB,hγ,hright⟩ := Product.Sine.compact_decay (M:=M) continuous_const hx hy hy' hh hρ
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Terms M (M+2)) (le_max_right β |Δ|) hε
    hF (mul_pos hcost hA).le (mul_pos hcost hB).le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g ha hg m V f _ hj L hL hM hM' b hb => ?_⟩
  have he := levels_easyAxis ht hj (hN.trans hL)
  unfold t at he
  rw [Real.cosh_arcosh hΔ.le] at he
  refine H false a g b (hb.trans (le_max_left _ _))
    (fun _ => ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM hM' he
    (fun i ζ => pD (ends false a g) Complex.sin Complex.cos (t * Complex.I)
      t 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodSin_hol false M L t a g ((hj L).analytic i)).congr fun ζ _ =>
      (quot_wron_sin false M L t a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  let e := SineEnds.mk t a g
  have hpt : v s = e.start M ζ := by
    simp only [v,s,x,y,Product.Sine.pt,e,SineEnds.start]
    push_cast
    apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im]
    ring_nf
    simp
  refine decomp_data (Inversion.Reorder.Sine.operator_sum (hfamily.valid s) L) rfl (hf s)
    ?_ ?_ ?_
  · intro i j
    apply Product.transport_norm hp (Product.Sine.pt_shifts _ _ _ (hh s) _) _ hA.le
    intro k l
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hleft s L Fin.revPerm 0 0 0 0 k l)
  · intro i j u
    rw [mul_assoc]
    refine Product.transport_free hp (Product.Sine.pt_shifts _ _ _ (hh s) _) _ _ (by positivity) ?_ i j
    exact fun k l => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hright s u L false k l)
  intro i
  simp only [pD]
  rw [(quot_wron_sin false M L t a g (f L i) ζ).1]
  have hact := sine_remainder (M:=M) e (hn s) ((JointZ.sine ht hj).1 L i).1
  rw [hpt] at hact
  rw [hpt]
  exact hact

#print axioms mean_sup_ends_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

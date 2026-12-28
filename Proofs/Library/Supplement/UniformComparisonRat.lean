import AFRUFamily
import AFRUTwistAxis
/-! Proposition 3.6 at Δ = 1, with uniformly bounded real end fields. -/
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
theorem mean_sup_ends_isotropic (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ false L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 false a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |(1:ℝ)|
  obtain ⟨_,hρ⟩ := boxFree (1:ℝ) R ε
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let r : Boxes β W → ℝ := fun s => s.2.2.val
  let x : Boxes β W → ℝ := fun s => s.1.val.re
  let y : Boxes β W → ℝ := fun s => s.1.val.im
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop

  let v (t : Boxes β W) := Twisted.Linear.start M t.1.val
  have hv : Continuous v := by unfold v Twisted.Linear.start; fun_prop
  have hd := hs.trans domain_rat.le
  have hne (s : Boxes β W) : x s ≠ 0 := (hd s.1.property).1
  have hy' (s : Boxes β W) : |y s| < 1 := (hd s.1.property).2
  have hn (s : Boxes β W) : (v s).re ≠ 0 := Twisted.Linear.start_re M (hne s)
  obtain ⟨F,hF,hf⟩ := EndWeights.rat_factor hl hr hv hn M (M+2) (M+1)
  have hp := Product.Rational.regular_at_zero (M+1)
  have hcost := Product.Rational.trCost_pos hp
  obtain ⟨A,hA,hleft⟩ := Product.Rational.compact_operator (M:=M) hx hy hy' hne
  obtain ⟨B,γ,hB,hγ,hright⟩ := Product.Rational.compact_decay (M:=M) hx hy hy' hne hρ
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Terms M (M+2)) (le_max_right β |(1:ℝ)|) hε
    hF (mul_pos hcost hA).le (mul_pos hcost hB).le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g ha hg m V f _ hj L hL hM hM' b hb => ?_⟩
  refine H false a g b (hb.trans (le_max_left _ _))
    (fun _ => ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩)
    m V L hL hM hM' (levels_rat_at hj (hN.trans hL))
    (fun i ζ => pD (ends false a g) id (fun _ => 1) Complex.I 1 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodRat_hol false M L a g ((hj L).analytic i)).congr fun ζ _ =>
      (quot_wron_rat false M L a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  have hpt : v s = Product.Rational.pt (M+1) (x s) (y s) := Twisted.Linear.start_pt M ζ
  have hl' (i j : Product.Index M) :
      ‖op (Product.Rational.pairZ M (M+2) (M+1) 0 (v s) (Fin.revPerm (n:=L)) i j)‖ ≤
        Product.Rational.trCost hp * A := by
    rw [norm_op]
    apply Product.Rational.transport_norm hp (hn s) _ hA.le
    intro k l
    rw [hpt]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hleft s L Fin.revPerm 0 0 0 0 k l)
  have hr' (i j : Product.Index M) (t : FieldBox R ε) :
      Product.freeNorm (boxRoot 1 R ε t) (Product.Rational.pairZ M (M+2) (M+1) 0 (v s)
        (1 : Equiv.Perm (Fin L)) i j) ≤ Product.Rational.trCost hp * B * Real.exp (-γ*L) := by
    rw [mul_assoc]
    refine Product.Rational.transport_free hp (hn s) _ _ (by positivity) ?_ i j
    intro k l
    rw [hpt]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hright s t L false k l)
  let e := RatEnds.mk a g
  refine ⟨e.factor (M+1) (v s),fun t => op (RatEnds.left (M+1) L (v s) t),
    RatEnds.right (M+1) L (v s),hf s,fun _ => hl' _ _,fun _ => hr' _ _,?_⟩
  rw [← e.operator_sum (hn s) M (M+2) (M+1) L]
  intro i
  simp only [pD]
  rw [(quot_wron_rat false M L a g (f L i) ζ).1]
  exact e.remainder_action (hn s) ((JointZ.rat hj).1 L i).1

#print axioms mean_sup_ends_isotropic
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

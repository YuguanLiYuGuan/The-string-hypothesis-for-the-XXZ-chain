import AFRUExpand
/-! Proposition 3.6 for every twist, Δ ≥ 1. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 350000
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


/-- The rational energy identity with the explicit threshold L ≥ 2.
This version of StringsIX.RatBasis.energy_on_basis allows the twist
to be chosen after the chain length. -/
theorem levels_rat_at {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Ends.Values m}
    {a g : ℝ} {per : Bool} (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L))
    {L : ℕ} (hL : 2 ≤ L) (i : Sector L (m L)) :
    reducedD 1 per a g L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
      (levelsD 1 per a g V L i : ℂ) • ofLp (liftVector (spinBasis (V L) i)) := by
  cases per
  · exact (RatEnds.mk a g).reduced_action hL (lift_unit (spinBasis (V L)) i) ((JointZ.rat h).1 L i).1
  let w := liftVector (spinBasis (V L) i)
  have hw : ‖w‖ = 1 := lift_unit (spinBasis (V L)) i
  have he (u : ℂ) : spinMatrix (Limit.perFull (chain L) 0 Complex.I (Q.twist a) u) *ᵥ w.ofLp =
      f L i u • w.ofLp := by
    have e := (JointZ.lin h L i).1 u
    rw [Twisted.Linear.basic] at e
    exact congrArg (ofLp (p:=2)) e
  obtain ⟨E,hE⟩ := rational_periodic hL hw (φ:=a) (fun u => ⟨_,he u⟩)
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  change reduced 1 0 0 a true L *ᵥ w.ofLp =
    ((star w.ofLp ⬝ᵥ (reduced 1 0 0 a true L *ᵥ w.ofLp)).re : ℂ) • w.ofLp
  rw [hE,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

include hε hK hD in
theorem mean_sup_twist_isotropic (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ true L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends true a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 true a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |(1:ℝ)|
  obtain ⟨_,hρ⟩ := boxFree 1 R ε
  have hx : Continuous fun t : W => t.val.re := by fun_prop
  have hy : Continuous fun t : W => t.val.im := by fun_prop
  have hd := hs.trans domain_rat.le
  obtain ⟨A,γ,hA,hγ,hd'⟩ := Product.Rational.compact_decay (M:=M) hx hy
    (fun t => (hd t.property).2) (fun t => (hd t.property).1) hρ
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Coord (M+1)) (le_max_right β |(1:ℝ)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g m V f _ hf L hL hM hM' b hb => ?_⟩
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM hM'
    (levels_rat_at hf (hN.trans hL)) (fun i ζ => pD (ends true a g) id
      (fun _ => 1) Complex.I 1 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodRat_hol true M L a g ((hf L).analytic i)).congr fun ζ _ =>
      (quot_wron_rat true M L a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  have hv := Twisted.Linear.start_re M (hd (interior_subset hζ)).1
  refine decomp_trace (V:=fun i => Product.Rational.entry (M+1) Complex.I
      (Twisted.Linear.start M ζ) (1 : Equiv.Perm (Fin L)) i i)
    (norm_coeff a (M+1)) ?_ ?_
  · intro i t
    rw [Twisted.Linear.start_pt]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hd' ⟨ζ,interior_subset hζ⟩ t L false i i)
  intro i
  have he := Twisted.Linear.p_eigen hv (JointZ.lin hf L i).1 (M+1)
  unfold pD
  rw [(quot_wron_rat true M L a g (f L i) ζ).1,← Twisted.Linear.trace_error _ hv]
  unfold op lifted at he
  rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,he,sub_smul,one_smul]
  rfl

include hε hK hD in
theorem mean_sup_twist_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ true L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends true a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ true a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ closed_sin) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |Δ|
  obtain ⟨_,hρ⟩ := boxFree Δ R ε
  have ht := Real.arcosh_pos hΔ
  have hz : Continuous fun t : W => t.val := continuous_subtype_val
  have hd := hs.trans (domain_trig (Real.arcosh Δ))
  obtain ⟨A,γ,hA,hγ,hd'⟩ := Product.Sine.compact_decay (M:=M)
    (continuous_const (y:=Real.arcosh Δ)) (Complex.continuous_re.comp hz)
    (Complex.continuous_im.comp hz) (fun t => (hd t.property).2) (fun t => (hd t.property).1) hρ
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Coord (M+1)) (le_max_right β |Δ|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g m V f _ hf L hL hM hM' b hb => ?_⟩
  have he := levels_easyAxis ht hf (hN.trans hL)
  rw [Real.cosh_arcosh hΔ.le] at he
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM hM' he
    (fun i ζ => pD (ends true a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I)
      (Real.arcosh Δ) 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodSin_hol true M L (Real.arcosh Δ) a g ((hf L).analytic i)).congr fun ζ _ =>
      (quot_wron_sin true M L (Real.arcosh Δ) a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  have hv := hd (interior_subset hζ)
  refine decomp_trace (V:=Twisted.Trig.remainder M (Real.arcosh Δ) L ζ)
    (norm_coeff a (M+1)) (fun i t => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hd' ⟨ζ,interior_subset hζ⟩ t L false i i)) ?_
  intro i
  have hp := (JointZ.trig ht hf).2.2 L i (Twisted.start M (Real.arcosh Δ) ζ)
    (by rw [Twisted.Trig.start_re]; exact hv.1) (M+1)
  unfold pD
  rw [(quot_wron_sin true M L (Real.arcosh Δ) a g (f L i) ζ).1,← Twisted.Trig.trace_error hv]
  unfold op lifted at hp
  rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,hp,sub_smul,one_smul]
  rfl

#print axioms levels_rat_at
#print axioms mean_sup_twist_isotropic
#print axioms mean_sup_twist_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

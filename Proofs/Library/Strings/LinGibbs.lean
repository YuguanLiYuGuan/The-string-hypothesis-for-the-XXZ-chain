import StringsIX.LinCoordinates
import StringsIX.LinControl
import StringsIX.SinGibbs
import AnnalsGibbs.MedianResult

/-! Rational specialization of the sector-conditioning argument in SinGibbs. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Linear
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {C K δ : ℝ} {ρ : Z → Product.State}

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z} {q : ℕ → ℝ}


theorem linear_rat {r y : T → ℝ}
    (a : Inversion.Reorder.Fusion.RatEnds)
    (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, |y t| < 1) (hne : ∀ t, r t ≠ 0)
    (hv : ∀ z : U, Product.Rational.pt (M+1) (r (u z)) (y (u z)) = z)
    (hρ : Free ρ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : ∀ᶠ L in atTop, 0 < q L ∧ δ ≤ q L * ((L:ℝ)+1))
    (hc : ∀ᶠ L in atTop, ((K:ℂ) • (ρ (z L) L * (ρ (z L) L)ᴴ) -
      (q L:ℂ) • density (p L) (x L)).PosSemidef)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, ∀ z ∈ U, op (a.normalizedProduct L M (M+2) (M+2) z) (x L i) = (P L i z - 1) • x L i) :
    ∃ γ : ℝ, Control p (fun L i z => P L i z - 1) U γ := by
  have hp' := Product.Rational.regular_at_zero (M+1)
  have hp₀ := Product.Rational.trCost_pos hp'
  obtain ⟨A,hA,hl⟩ := Product.Rational.compact_operator (M:=M) hr' hy h hne
  obtain ⟨B,γ,hB,hγ,hW⟩ := Product.Rational.compact_decay (M:=M) hr' hy h hne hρ
  let V := fun t => Product.Rational.pt (M+1) (r t) (y t)
  have hV : Continuous V := by unfold V Product.Rational.pt; fun_prop
  have hn (t : T) : (V t).re ≠ 0 := by
    simp [V,Product.Rational.pt,Complex.div_ofNat_re,hne t]
  obtain ⟨F,hF,hw⟩ := a.factor_bound M (M+2) (M+1) hV hn
  let C₁ := Product.Rational.trCost hp' * A
  let C₂ := Real.sqrt (K/δ)*(Product.Rational.trCost hp'*B)
  refine ⟨γ/2,of_expansion (N:=Fintype.card (Terms M (M+2)))
    (A:=F*C₁) (B:=C₂) ho hp hs hx (by unfold C₁; positivity)
    (by unfold C₂; positivity) hγ ?_ ?_⟩
  · filter_upwards [hf] with L hL
    exact fun i => (hL i).sub (differentiableOn_const _)
  filter_upwards [hr,hq,hc] with L hL hq' hc'
  intro ζ hζ
  let t := u ⟨ζ,hζ⟩
  have hl' (i j : Product.Index M) :
      ‖op (Product.Rational.pairZ M (M+2) (M+1) 0 (V t) (Fin.revPerm (n:=L)) i j)‖ ≤ C₁ := by
    rw [norm_op]
    apply Product.Rational.transport_norm hp' (hn t) _ hA.le
    intro k l
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hl t L Fin.revPerm 0 0 0 0 k l)
  have hw' (i j : Product.Index M) :
      ∑ k, p L k * ‖op (Product.Rational.pairZ M (M+2) (M+1) 0 (V t) 1 i j) (x L k)‖^2 ≤
        (C₂ * (((L:ℝ)+1)*Real.exp (-γ*L)))^2 := by
    unfold C₂
    refine linear_moment hK hδ hq'.1 hq'.2 hc' ?_
    rw [mul_assoc (Product.Rational.trCost hp') B]
    refine Product.Rational.transport_free hp' (hn t) _ _ (by positivity) ?_ i j
    exact fun k l => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hW t (z L) L false k l)
  refine weighted_expansion (a.operator_sum (hn t) M (M+2) (M+1) L)
    (hw t) (fun _ => hl' _ _) (fun _ => hw' _ _) (hx L) ?_
  intro i
  rw [show V t = ζ from hv ⟨ζ,hζ⟩]
  exact hL i ζ hζ

#print axioms linear_rat
end XXZ.AnnalsGibbs.Inversion.Reorder.Linear

namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Filter WithLp Inversion Inversion.Reorder
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1800000
variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {C B : ℝ}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {e : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z}
  {K : Product.State} {H : Z → Product.State} {m : ℕ → ℕ}

theorem rat_open_conditioned {c : ℕ → ℝ} {r y : T → ℝ}
    (a : Inversion.Reorder.Fusion.RatEnds)
    (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, |y t| < 1) (hne : ∀ t, r t ≠ 0)
    (hv : ∀ z : U, Product.Rational.pt (M+1) (r (u z)) (y (u z)) = z)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hpoly : ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop,
      a ≤ mass (m L) (H (z L) L) * ((L:ℝ)+1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, ∀ w ∈ U, op (a.normalizedProduct L M (M+2) (M+2) w) (x L i) = (P L i w - 1) • x L i) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) (fun L i w => P L i w - 1) U γ := by
  have hρ := free_chain hc hh hcut ht
  let D := (Real.exp (uniformCost B/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hcomp : ∀ᶠ L in atTop, state (K L) ≤ (D:ℂ) • state (H (z L) L) ∧
      state (H (z L) L) ≤ (D:ℂ) • state (K L) := by
    filter_upwards [hk,hb] with L hK hl
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq hK) (half_sq (hh _ _))
      (partition_pos hK) (partition_pos (hh _ _)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := Bond.poly_lower_mass (H:=fun L => H (z L) L) hpoly hD
    (hcomp.mono fun _ hL => hL.2)
  refine Inversion.Reorder.Linear.linear_rat (z:=z) (x:=x) a hr' hy h hne hv hρ hD.le hδ hq ?_
    ho hu (fun L => boltzmann_nonneg _) (fun L => sum_boltzmann _) hx hf hr
  filter_upwards [hk,hcomp,hp,he] with L hK hL hP hE
  rw [root_eq _ (hh _ _)]
  have hcond := conditional hK hP hE (hx L)
  rw [boltzmann_shift] at hcond
  exact Matrix.le_iff.mp (hcond.trans hL.1)

#print axioms rat_open_conditioned
end XXZ.AnnalsGibbs.Gibbs

namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1800000
variable {T : Type} [TopologicalSpace T] [CompactSpace T]
  {M : ℕ}
  {coupling Δ gL gR : ℝ} {r y : T → ℝ}

variable {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {energy : ∀ L, I L → ℝ}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T}
  {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (I L) L (m L)}

theorem rat_open_interior
    (a : Inversion.Reorder.Fusion.RatEnds)
    (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, |y t| < 1) (hne : ∀ t, r t ≠ 0)
    (hv : ∀ z : U, Product.Rational.pt (M+1) (r (u z)) (y (u z)) = z)
    (hint : Interior m)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hdense : ∀ᶠ L in atTop, ∀ i, ∀ w ∈ U, op (a.normalizedProduct L M (M+2) (M+2) w) (liftVector (eigen L i)) = (P L i w - 1) • liftVector (eigen L i)) :
    ∃ γ : ℝ, Control (fun L => boltzmann (fun i => -coupling*energy L i)) (fun L i w => P L i w - 1) U γ := by
  obtain ⟨Z,_,s,hpoly⟩ := bounded_field coupling Δ hint
  have hb : Continuous (fun _ : Set.Icc (-Z) Z => coupling) := continuous_const
  have hz : Continuous (fun t : Set.Icc (-Z) Z => t.val) := continuous_subtype_val
  have hΔ : Continuous (fun _ : Set.Icc (-Z) Z => Δ) := continuous_const
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=gL)) (continuous_const (y:=gR))
  exact rat_open_conditioned (H:=fun t : Set.Icc (-Z) Z => freeExponent coupling t.val Δ)
    (K:=fun L => exponent coupling (s L).val Δ
      gL gR (φ L) periodic L)
    (x:=fun L i => liftVector (eigen L i)) (m:=m) (e:=fun L i => -coupling*energy L i)
    (c:=fun L => (s L).val*((m L:ℝ)-L/2))
    (C:=C) (B:=C) (z:=s) a hr' hy h hne hv (free_continuous hb hz hΔ)
    (fun _ => free_self _ _ _) (fun t o n k => free_cut _ _ _ o n k
      ((le_bound _ _ _ _ _).trans (hC t))) (fun _ o k _ => xxz_decay _ _ _ o k)
    (Eventually.of_forall fun _ => exponent_self _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun L => boundary_local _ _ _ _ _ _ _ _ (hC (s L)))
    hpoly (Eventually.of_forall fun L => basis_projection (eigen L))
    (he.mono fun L hL i => sector_gibbs_action _ _ _ _ _ _ _ (eigen L) i _ (hL i))
    (fun L i => lift_unit (eigen L) i) ho hu hf hdense

#print axioms rat_open_interior
end XXZ.AnnalsGibbs.Gibbs.Bond
end

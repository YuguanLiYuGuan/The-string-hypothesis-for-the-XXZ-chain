import StringsIX.NodeDenIXSite
import StringsIX.NodeResult

/-! Mean estimates for (split) at the last level of the actual chain.
The cycle identity bounds the derivative of p_s on all the fixed
eigenlines. The factor p_s in the denominator contribution can be
replaced by 1 in absolute mean. Only the opposite shift remains.

Uses the physical sector estimates strip.bounds_C and strip.small_C,
the first-moment inequalities in NodeLaw and the quotient identity
in NodeShiftIXPair. Scalar norm inequalities are from Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Filter Selection Prob Bond
open scoped Topology
set_option maxHeartbeats 760000
variable {c : Model}
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {d : ℂ}

private theorem cycle_bound {x y k t : ℂ} {A B M : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hk : ‖k‖ ≤ M) :
    ‖(1+x)*(1+k*x)‖ ≤ (1+A)*(1+M*A) ∧
    ‖y*(1+k*x)+(1+x)*(k*t*x+k*y)‖ ≤
      B*(1+M*A)+(1+A)*(M*‖t‖*A+M*B) := by
  have hA := (norm_nonneg x).trans hx
  have hM := (norm_nonneg k).trans hk
  have h₁ : ‖1+x‖ ≤ 1+A :=
    (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl hx)
  have h₂ : ‖1+k*x‖ ≤ 1+M*A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul hk hx (norm_nonneg _) hM)
  have h₃ : ‖k*t*x+k*y‖ ≤ M*‖t‖*A+M*B := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) hx
      (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))) (mul_le_mul hk hy (norm_nonneg _) hM)
  constructor
  · rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul (1+x)]
  exact add_le_add (mul_le_mul hy h₂ (norm_nonneg _) ((norm_nonneg y).trans hy))
    (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity))

theorem strip.bounds_P (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L)) :
    ∃ K D : ℝ, ∀ L i, ‖(c.withLength m L).product (f L i)‖ ≤ K ∧
      ‖deriv ((c.withLength m L).shiftP (f L i)) 0‖ ≤ D := by
  obtain ⟨A,B,h⟩ := hs.bounds_C hf
  obtain ⟨M,_,hM⟩ := c.m_bounds
  refine ⟨(1+A)*(1+M*A),B*(1+M*A)+(1+A)*(M*‖logDeriv c.noSites.nodeRatio 0‖*A+M*B),?_⟩
  intro L i
  let u := c.withLength m L
  rw [u.product_C (V:=V L) (f:=f L) (a:=q L) (hf L) i,
    u.shiftP_deriv (V:=V L) (f:=f L) (a:=q L) (hf L) i]
  exact cycle_bound (t:=logDeriv c.noSites.nodeRatio 0)
    (h L i).1 (h L i).2 (hM L (m L)).2

/-- No assumption on density, temperature or field is needed to bound
the common-shift derivative after division by rL. -/
theorem strip.small_shiftP (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (w : Weights (fun L => Sector L (m L))) :
    Vanishing w (fun L i =>
      deriv ((c.withLength m L).shiftP (f L i)) 0 / (c.multiplicity*(L:ℂ))) := by
  obtain ⟨_,D,h⟩ := hs.bounds_P hf
  refine ((Vanishing.divide w (1/c.multiplicity)).mul
    (B:=fun L i => deriv ((c.withLength m L).shiftP (f L i)) 0) (C:=D)
      (Eventually.of_forall fun L i => (h L i).2)).congr ?_
  filter_upwards with L i
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem strip.small_product (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    {w : Weights (fun L => Sector L (m L))}
    (hc : Vanishing w (fun L i => (c.withLength m L).auxC (f L i))) :
    Vanishing w (fun L i => (c.withLength m L).product (f L i) - 1) := by
  obtain ⟨A,_,h⟩ := hs.bounds_C hf
  obtain ⟨M,_,hM⟩ := c.m_bounds
  let Y (L : ℕ) (i : Sector L (m L)) :=
    (1 + (c.withLength m L).auxC (f L i)) * (c.withLength m L).m⁻¹
  have hY : ∀ᶠ L in atTop, ∀ i, ‖Y L i‖ ≤ (1+A)*M := by
    filter_upwards with L i
    unfold Y
    rw [norm_mul]
    have ha := (h L i).1
    have hh := (norm_nonneg _).trans ha
    refine mul_le_mul ?_ (hM L (m L)).2 (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl ha)
  refine (hc.add (hc.mul hY)).congr ?_
  filter_upwards with L i
  rw [(c.withLength m L).product_C (V:=V L) (f:=f L) (a:=q L) (hf L) i]
  unfold Y
  ring

private theorem common_scalar {H j W R p d : ℂ} (hr : R ≠ 0) (hH : H / 2 = R*j + W) :
    (1/2)*(d/R) + p*(W/R) + j*(p-1) = (d+p*H)/2/R - j := by
  rw [show H = (R*j+W)*2 by linear_combination 2*hH]
  field_simp
  ring

/-- All parts of the common shift have now been controlled in the
actual sector law. The variable j is the logarithmic derivative
of sinh(w/2), with respect to w as in thermal/11_resonance.tex. -/
theorem strip.common_mean (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    Vanishing (c.sectorLaw m V b) (fun L i =>
      let u := c.withLength m L
      (deriv (u.shiftP (f L i)) 0 + u.product (f L i) * logDeriv u.nodeDen 0)/2 /
        (c.multiplicity*(L:ℂ)) - c.jSite) := by
  let w := c.sectorLaw m V b
  obtain ⟨K,_,h⟩ := hs.bounds_P hf
  have hp := hs.small_product hf (hs.small_C hf hν hν' ht hz).hc
  have hw : Vanishing w (fun L _ => c.nodeWall / (c.multiplicity*(L:ℂ))) := by
    refine (Vanishing.divide w (c.nodeWall/c.multiplicity)).congr ?_
    filter_upwards with L i
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  have hb := hw.mul (B:=fun L i => (c.withLength m L).product (f L i)) (C:=K)
    (Eventually.of_forall fun L i => (h L i).1)
  refine ((((hs.small_shiftP hf w).left (1/2)).add hb).add (hp.left c.jSite)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with L hL i
  exact common_scalar (p:=(c.withLength m L).product (f L i))
    (d:=deriv ((c.withLength m L).shiftP (f L i)) 0) (c.rn_ne hL) (c.nodeDen_split m L)

/-- The remaining input is the weighted mean for B(w+v/2) A(w-v/2)
with denominator fixed. Its derivative enters with a minus sign. -/
theorem strip.scaledMean_of_opposite (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hd : Vanishing (c.sectorLaw m V b) (fun L i =>
      deriv ((c.withLength m L).oppositeP (f L i)) 0 / (c.multiplicity*(L:ℂ)) - d)) :
    c.ScaledMean m f (c.sectorLaw m V b) (c.jSite - d) := by
  unfold ScaledMean
  refine ((hs.common_mean hf hν hν' ht hz).sub hd).congr ?_
  filter_upwards with L i
  rw [(c.withLength m L).auxU_split (V:=V L) (f:=f L) (a:=q L) (hf L) i,sub_div]
  ring

#print axioms XXZ.StringsIX.Resonance.Model.strip.bounds_P
#print axioms XXZ.StringsIX.Resonance.Model.strip.small_shiftP
#print axioms XXZ.StringsIX.Resonance.Model.strip.small_product
#print axioms XXZ.StringsIX.Resonance.Model.strip.common_mean
#print axioms XXZ.StringsIX.Resonance.Model.strip.scaledMean_of_opposite
end XXZ.StringsIX.Resonance.Model
end

import StringsIX.OppIXVarInterp

/-! Keep the dependence on the number of translates. For n sites the
translate count is n-k rather than n. The correction k times the bulk
mean is summable in k, as is the error from both boundaries. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {b w z Δ B C γ δ J D : ℝ} {H : Product.State} {n k : ℕ}
  {X : (k : ℕ) → Physical (k+1)} {r : Bool}

variable {Y : Fin (n-k) → Physical n} {u : ℂ}

def positionCost (B C γ δ : ℝ) :=
  corrCost B C γ * (2 * seriesCost 1 (corrRate C γ δ))

theorem positionCost_nonneg (hb : 0 ≤ B) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) :
    0 ≤ positionCost B C γ δ := by
  have hp : 0 ≤ corrCost B C γ := le_trans (by positivity) (corrCost_ge hc hg hb)
  have hs : 0 ≤ seriesCost 1 (corrRate C γ δ) :=
    zero_le_one.trans (seriesCost_ge zero_le_one (corrRate_pos hc hg hd))
  unfold positionCost
  positivity

theorem length_boundary (hH : IsSelfAdjoint (H n)) (hk : k ≤ n)
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ)
    (h : Centered.Local (H n) k Y u B C γ)
    (he : ∀ i, freeNorm (Gibbs.root H) (Y i) ≤ B * Real.exp (-δ*k))
    (hu : ‖u‖ ≤ B * Real.exp (-δ*k)) :
    ‖(∑ i, mean (H n) (Y i)) - (n:ℂ)*u‖ ≤
      (positionCost B C γ δ + (δ/2)⁻¹ * B) * Real.exp (-(δ/2)*k) := by
  let d (i : Fin (n-k)) := min i.val (n-k-1-i.val)
  have hf (i : Fin (n-k)) : ‖mean (H n) (Y i) - u‖ ≤
      corrCost B C γ * Real.exp (-(δ/2)*k) * Real.exp (-corrRate C γ δ * d i) := by
    apply interpolate_block hc hg hd hb
    · refine (norm_sub_le _ _).trans ?_
      rw [mul_assoc,two_mul]
      exact add_le_add ((mean_le_freeNorm hH _).trans (he i)) hu
    intro hi
    have h₁ : d i ≤ i.val := min_le_left ..
    have h₂ : d i ≤ n-k-1-i.val := min_le_right ..
    have hs := h.boundary (d i - (k+1)) i (by omega) (by omega)
    refine hs.trans ?_
    have hc' := zero_le_one.trans hc
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hc (by omega)) (h.bound i)
        (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hs : (∑ i, mean (H n) (Y i)) - (n:ℂ)*u =
      (∑ i, (mean (H n) (Y i) - u)) - (k:ℂ)*u := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hk]
    ring
  rw [hs,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hf i)).trans ?_
    rw [← Finset.mul_sum,positionCost,mul_right_comm (corrCost B C γ) (2 * seriesCost 1 _)]
    have hp : 0 ≤ corrCost B C γ := le_trans (by positivity) (corrCost_ge hc hg hb)
    exact mul_le_mul_of_nonneg_left (geometric_boundary (corrRate_pos hc hg hd) _)
      (by positivity)
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)).trans ?_
  rw [show -δ*k = -(δ/2)*(k:ℝ) + -(δ/2)*k by ring,Real.exp_add]
  calc
    _ = ((k:ℝ) * Real.exp (-(δ/2)*k)) * B * Real.exp (-(δ/2)*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (geometric_linear (half_pos hd) k) hb) (Real.exp_pos _).le

theorem length_covariance (hH : IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ)
    (h : Centered.Local (H n) k Y u B C γ)
    (he : ∀ i, freeNorm (Gibbs.root H) (Y i) ≤ B * Real.exp (-δ*k))
    (ht : TwoPoint (H n) C γ) :
    (∑ i, ∑ j, (connected (H n) (Y i) (Y j)).re) ≤
      n * (positionCost (B^2) C γ δ * Real.exp (-(δ/2)*k)) := by
  let d (i j : Fin (n-k)) := (i.val-j.val)+(j.val-i.val)
  have hf (i j : Fin (n-k)) : (connected (H n) (Y i) (Y j)).re ≤
      corrCost (B^2) C γ * Real.exp (-(δ/2)*k) * Real.exp (-corrRate C γ δ * d i j) := by
    apply interpolate_block hc hg hd (sq_nonneg B)
    · refine (connected_decay hH (show 0 ≤ B * Real.exp (-δ*k) by positivity) (he i) (he j)).trans ?_
      rw [mul_pow,←mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sq]
      refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _)
    intro hs
    have hh := ht k (d i j - (k+1)) i j (Y i) (Y j) (h.support i) (h.support j)
      (by unfold d at hs ⊢; omega)
    refine (Complex.re_le_norm _).trans (hh.trans ?_)
    have hc' := zero_le_one.trans hc
    rw [sq,←mul_assoc _ B B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound i) (by positivity)) (h.bound j)
        (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hi (i : Fin (n-k)) : (∑ j, (connected (H n) (Y i) (Y j)).re) ≤
      positionCost (B^2) C γ δ * Real.exp (-(δ/2)*k) := by
    refine (sum_le_sum fun j _ => hf i j).trans ?_
    rw [← Finset.mul_sum,positionCost,mul_right_comm (corrCost (B^2) C γ) (2 * seriesCost 1 _)]
    have hp : 0 ≤ corrCost (B^2) C γ :=
      le_trans (by positivity) (corrCost_ge hc hg (sq_nonneg B))
    exact mul_le_mul_of_nonneg_left (geometric_row (corrRate_pos hc hg hd) i) (by positivity)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (mul_nonneg (positionCost_nonneg (sq_nonneg B) hc hg hd) (Real.exp_pos _).le)

def lengthCost (B C γ δ : ℝ) :=
  Real.sqrt (positionCost (B^2) C γ δ + (positionCost B C γ δ + (δ/2)⁻¹ * B)^2)

theorem length_bound (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n)) (hk : k ≤ n)
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ)
    (h : Centered.Local (H n) k Y u B C γ)
    (he : ∀ i, freeNorm (Gibbs.root H) (Y i) ≤ B * Real.exp (-δ*k))
    (hu : ‖u‖ ≤ B * Real.exp (-δ*k))
    (ht : TwoPoint (H n) C γ) :
    freeNorm (Gibbs.root H) ((∑ i, Y i) - ((n:ℂ)*u) • 1) ≤
      lengthCost B C γ δ * Real.sqrt n * Real.exp (-(δ/4)*k) := by
  let P := positionCost (B^2) C γ δ
  let Q := positionCost B C γ δ + (δ/2)⁻¹ * B
  let e := Real.exp (-(δ/2)*k)
  have hP : 0 ≤ P := positionCost_nonneg (sq_nonneg B) hc hg hd
  have hen : e ≤ (n:ℝ) := by
    refine le_trans (Real.exp_le_one_iff.mpr ?_) (by exact_mod_cast hn)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hd).le) (Nat.cast_nonneg _)
  have hl : (Q*e)^2 ≤ Q^2 * n * e := by
    rw [mul_pow,sq e,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hen (sq_nonneg Q))
      (Real.exp_pos _).le
  have ha := length_covariance hH hb hc hg hd h he ht
  have hx := length_boundary hH hk hb hc hg hd h he hu
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold lengthCost; positivity,?_⟩
  rw [weighted_translates hH]
  refine (add_le_add ha ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hl)).trans ?_
  have hq : Real.exp (-(δ/4)*k) ^ 2 = e := by
    rw [sq,← Real.exp_add]
    unfold e
    congr 1
    ring
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hq]
  change n * (P*e) + Q^2 * n * e ≤ Real.sqrt (P+Q^2)^2 * n * e
  rw [Real.sq_sqrt (by positivity : 0 ≤ P + Q^2)]
  exact le_of_eq (by ring)

#print axioms XXZ.StringsIX.Resonance.Model.positionCost_nonneg
#print axioms XXZ.StringsIX.Resonance.Model.length_boundary
#print axioms XXZ.StringsIX.Resonance.Model.length_covariance
#print axioms XXZ.StringsIX.Resonance.Model.length_bound
end XXZ.StringsIX.Resonance.Model
end

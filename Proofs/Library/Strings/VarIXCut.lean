import StringsIX.VarIXTranslate
import AnnalsGibbs.BondOrder

/-! For the free XXZ chain the cut comparison follows from the existing
local perturbation estimate.  A common upper bound J can be used for
several choices of the field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {b w Δ J δ D : ℝ} {A : Translates} {z : ℕ → ℂ}
variable {X : (k : ℕ) → Physical (k+1)}

def cutConstant (J : ℝ) := ((Real.exp (uniformCost J / 2))^2)^2

theorem cutConstant_pos (J : ℝ) : 0 < cutConstant J := by
  unfold cutConstant
  positivity

theorem xxz_cut (hj : 16 * Bond.size b w Δ ≤ J) :
    Cut (root (freeExponent b w Δ)) (cutConstant J) := by
  apply cut_of_order
  intro r n d
  have hr := relative_single (free_cut b w Δ r n d hj)
  rw [half_split] at hr
  rw [root_eq _ (free_self _ _ _ _), root_eq _ (free_self _ _ _ _),
    root_eq _ (free_self _ _ _ _)]
  exact cut_bound r (free_self _ _ _ _) (free_self _ _ _ _) (free_self _ _ _ _) hr

theorem LocalReturns.xxz (h : LocalReturns (freeExponent b w Δ) X B δ)
    (hb : 0 ≤ B) (hj : 16 * Bond.size b w Δ ≤ J)
    (ha : ∀ (n k : ℕ) (i : Fin (n-k)), Inserted k (X k) i.val (A n k i)) :
    Returns (freeExponent b w Δ) A ((1+cutConstant J)*B) δ :=
  h.inserted (free_self b w Δ) hb (cutConstant_pos _) (xxz_cut hj) ha

theorem preserves_of_commute {Y : Physical n}
    (h : Commute (Matrix.diagonal (fun x : Bits n => (Bethe.numberDown x : ℂ))) Y)
    (x y : Bits n) (hne : Y x y ≠ 0) : Bethe.numberDown x = Bethe.numberDown y := by
  have he := congrArg (fun U : Physical n => U x y) h.eq
  simp only [diagonal_mul,mul_diagonal] at he
  rw [mul_comm (Y x y)] at he
  exact_mod_cast mul_right_cancel₀ hne he

theorem local_of_totalSz (hX : ∀ k, Commute (totalSz (k+1)) (X k))
    (hB : ∀ k, ‖X k‖ ≤ B)
    (hd : ∀ k, freeNorm (root H) (X k) + freeNorm (root H) (X k)ᴴ ≤
      B * Real.exp (-δ*k)) : LocalReturns H X B δ := by
  refine ⟨fun k => preserves_of_commute (totalSz_numberDown (hX k)),hB,?_,?_⟩
  · exact fun k => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hd k)
  · exact fun k => (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hd k)

def distance (n k i : ℕ) := min i (n-(i+k+1))

theorem onePoint_of_distance (hc : 0 ≤ C) (hg : 0 < γ)
    (h : ∀ (n k : ℕ) (i : Fin (n-k)),
      ‖mean (H n) (A n k i) - z k‖ ≤
        C^(k+2) * ‖A n k i‖ * Real.exp (-γ * distance n k i.val)) :
    OnePoint H A z C γ := by
  intro n k m i hi hj
  have hs : m ≤ distance n k i.val := le_min hi (by omega)
  refine (h n k i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hs) (neg_nonpos.mpr hg.le)

theorem OnePoint.enlarge {β : ℝ} (h : OnePoint H A z C γ)
    (hc : 0 ≤ C) (hd : C ≤ D) (hg : β ≤ γ) : OnePoint H A z D β := by
  intro n k m i hi hj
  refine (h n k m i hi hj).trans ?_
  have hd' := hc.trans hd
  gcongr

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.cutConstant_pos
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_cut
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.LocalReturns.xxz
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.preserves_of_commute
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.local_of_totalSz
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.onePoint_of_distance
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.OnePoint.enlarge
end XXZ.AnnalsGibbs.Gibbs.Centered
end

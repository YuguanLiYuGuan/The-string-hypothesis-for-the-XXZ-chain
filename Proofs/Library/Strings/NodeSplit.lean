import StringsIX.NodeEstimate
import StringsIX.CycleIXMultiplier
import StringsIX.CycleIXProduct

/-! The two product estimates follow from the single lower-channel estimate
by the exact cycle identity, including at m = 1. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}


structure Remainder (m : ℕ → ℕ) (f : Ends.Values m)
    (w : Weights (fun L => Sector L (m L))) : Prop where
  hc : Vanishing w (fun L i => (c.withLength m L).auxC (f L i))
  he : Vanishing w (fun L i => (c.withLength m L).auxC' (f L i)/(c.multiplicity*(L:ℂ)))
  bc : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖(c.withLength m L).auxC (f L i)‖ ≤ K

theorem product_C {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.product (f i) = (1 + c.auxC (f i)) * (1 + c.m⁻¹ * c.auxC (f i)) := by
  rw [c.cycle_scaled hf i]
  unfold auxC
  ring

theorem split_C {w : Weights (fun L => Sector L (m L))}
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (h : c.Remainder m f w)
    (hu : Vanishing w (fun L i => (c.withLength m L).auxU (f L i)/(c.multiplicity*(L:ℂ)) - U)) :
    c.Splitting m f w U := by
  obtain ⟨H,hH,hb⟩ := c.m_bounds
  have hm (L : ℕ) : ‖(c.withLength m L).m⁻¹‖ ≤ H := (hb L (m L)).2
  obtain ⟨K,hK⟩ := h.bc
  let C (L : ℕ) (i : Sector L (m L)) := (c.withLength m L).auxC (f L i)
  let Y (L : ℕ) (i : Sector L (m L)) := 1+(c.withLength m L).m⁻¹*(1+C L i)
  have hY : ∀ᶠ L in atTop, ∀ i, ‖Y L i‖ ≤ 1+H*(1+K) := by
    filter_upwards [hK] with L hl i
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    refine add_le_add le_rfl (mul_le_mul (hm L) ?_ (norm_nonneg _) (by linarith))
    exact (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl (hl i))
  have eq (L) (i : Sector L (m L)) :
      (c.withLength m L).product (f L i) = 1 + C L i * Y L i := by
    refine ((c.withLength m L).product_C (V:=V L) (f:=f L) (a:=q L) (hf L) i).trans ?_
    unfold Y C
    ring
  refine ⟨(h.hc.mul (B:=Y) hY).congr ?_,h.hc,h.he,hu,⟨1+max K 0 * (1+H*(1+K)),?_⟩,h.bc⟩
  · filter_upwards with L i
    rw [eq,add_sub_cancel_left]
    exact mul_comm _ _
  · filter_upwards [hK,hY] with L hk hy i
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul ((hk i).trans (le_max_left _ _))
      (hy i) (norm_nonneg _) (le_max_right _ _))

#print axioms product_C
#print axioms split_C
end XXZ.StringsIX.Resonance.Model
end

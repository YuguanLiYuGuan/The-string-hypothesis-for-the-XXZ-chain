import StringsIX.NodeDerivative
import StringsIX.SampleIXAction

/-! The derivative estimates on prescribed lines at resonance.
No lower bound on Baxter evaluations is used. -/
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


theorem evaluated_on (hs : c.strip)
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0)
    {T : ℂ}
    (ha : Vanishing (c.sectorLaw m V b) (fun L i => c.scaledD m V L i -
      (-(c.withLength m L).dM_b)*T)) :
    Vanishing (c.sectorLaw m V b)
      (fun L i => if (c.withLength m L).m = 1 then
        (c.withLength m L).product (f L i)*c.evaluated q L i - T else 0) := by
  obtain ⟨δ,hδ,hk⟩ := c.m_b_deriv_lower hs.1
  let k := fun L => if (c.withLength m L).m = 1 then
    (-(c.withLength m L).dM_b)⁻¹ else 0
  have hb (L : ℕ) : ‖k L‖ ≤ δ⁻¹ := by
    unfold k
    split
    · rename_i hm
      rw [norm_inv,norm_neg]
      exact (inv_le_inv₀ (hδ.trans_le (hk L (m L) hm)) hδ).mpr (hk L (m L) hm)
    · rw [norm_zero]
      exact inv_nonneg.mpr hδ.le
  refine (ha.mul (B:=fun L _ => k L) (C:=δ⁻¹)
    (Eventually.of_forall fun L _ => hb L)).congr ?_
  filter_upwards with L i
  unfold k
  split
  · rename_i hm
    have hD : (c.withLength m L).dM_b ≠ 0 :=
      norm_pos_iff.mp (hδ.trans_le (hk L (m L) hm))
    have e : (c.withLength m L).dOp_b *ᵥ (V L i).ofLp =
        (-(c.withLength m L).dM_b * (c.withLength m L).product (f L i) *
          (c.withLength m L).P (q L i)) • (V L i).ofLp :=
      (c.withLength m L).m_b_op_action (h L) hs hm (hn L) (c.op_b_diff m L) i
    have h0 := (c.withLength m L).element_eigen (V L) i e
    unfold scaledD evaluated
    dsimp only
    rw [h0,mul_sub,inv_mul_cancel_left₀ (neg_ne_zero.mpr hD)]
    simp only [mul_assoc,mul_div_assoc,inv_mul_cancel_left₀ (neg_ne_zero.mpr hD)]
  exact zero_mul _

theorem combined {T : ℂ}
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hs : c.strip)
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0)
    (ha : Vanishing (c.sectorLaw m V b) (fun L i => c.scaledN m V L i -
      (1-(c.withLength m L).m)*T))
    (hd : Vanishing (c.sectorLaw m V b) (fun L i => c.scaledD m V L i -
      (-(c.withLength m L).dM_b)*T)) :
    Vanishing (c.sectorLaw m V b) (fun L i =>
      (c.withLength m L).product (f L i)*c.evaluated q L i - T) := by
  refine ((c.evaluated_on hs h hn hd).add (c.evaluated_off h hn ha)).congr ?_
  filter_upwards with L i
  split <;> simp

#print axioms evaluated_on
#print axioms combined
end XXZ.StringsIX.Resonance.Model
end

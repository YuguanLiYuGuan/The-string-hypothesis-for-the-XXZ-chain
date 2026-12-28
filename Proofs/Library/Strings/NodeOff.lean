import StringsIX.NodeFree
import StringsIX.NodeSplit

/-! The inverse of (1-m) assumes at most two values at fixed observation
point. On resonant lengths it is assigned zero in this estimate only.
The Q logarithmic derivative on such lengths needs the separate
boundary-variation argument. -/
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


theorem defect_inv_bound (a : ℕ → ℕ) :
    ∃ D : ℝ, ∀ L, ‖(1-(c.withLength a L).m)⁻¹‖ ≤ D := by
  by_cases hp : c.per
  · let d (e : ℂ) := ‖(1-e/Q.twist c.b^c.s)⁻¹‖
    refine ⟨max (d 1) (d (-1)),fun L => ?_⟩
    have eq : (-1:ℂ)^(c.p*L) = 1 ∨ (-1:ℂ)^(c.p*L) = -1 := by
      have hx : ((-1:ℂ)^(c.p*L))^2 = 1^2 := by rw [pow_right_comm,neg_one_sq,one_pow,one_pow]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hx
    simp only [withLength,Model.m,hp,if_true]
    rcases eq with h|h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  refine ⟨‖(1-c.m)⁻¹‖,fun L => le_of_eq ?_⟩
  exact congrArg (fun x : ℂ => ‖(1-x)⁻¹‖)
    (c.m_open_length (Bool.eq_false_iff.mpr hp) L (a L))

theorem N_line {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (h : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f q)
    (hm : c.m ≠ 1) (i : c.Site)
    (hn : c.poly (q i) (c.w-Complex.I*c.t) ≠ 0) :
    c.element V i c.op = (1-c.m)*c.product (f i)*c.P (q i) := by
  have ha := h.1 (by by_contra h'; exact hm (c.resonance_m h'))
  exact c.element_eigen V i (c.eigenvalue (c.angle_pointwise ha) i hn)

def evaluated (q : ∀ L, Coeff L (m L)) (L : ℕ) (i : Sector L (m L)) :=
  (c.withLength m L).P (q L i)/(c.multiplicity*(L:ℂ))

theorem evaluated_off (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0)
    {T : ℂ}
    (ha : Vanishing (c.sectorLaw m V b) (fun L i => c.scaledN m V L i -
      (1-(c.withLength m L).m)*T)) :
    Vanishing (c.sectorLaw m V b)
      (fun L i => if (c.withLength m L).m = 1 then 0 else
        (c.withLength m L).product (f L i)*c.evaluated q L i - T) := by
  obtain ⟨D,hD⟩ := c.defect_inv_bound m
  refine (ha.mul (B:=fun L _ => (1-(c.withLength m L).m)⁻¹)
    (C:=D) (Eventually.of_forall fun L _ => hD L)).congr ?_
  filter_upwards with L i
  split
  · rename_i h1
    rw [h1,sub_self,_root_.inv_zero,zero_mul]
  rename_i h1
  have hn' := sub_ne_zero.mpr (Ne.symm h1)
  have eq := (c.withLength m L).N_line (V:=V L) (q:=q L) (f:=f L) (h L) h1 i (hn L i)
  have h0 : c.scaledN m V L i =
      ((1-(c.withLength m L).m)*(c.withLength m L).product (f L i)*(c.withLength m L).P (q L i)) /
       (c.multiplicity*(L:ℂ)) := congrArg (· / (c.multiplicity*(L:ℂ))) eq
  rw [h0,mul_sub,inv_mul_cancel_left₀ hn']
  simp only [evaluated,mul_assoc,mul_div_assoc,inv_mul_cancel_left₀ hn']

#print axioms defect_inv_bound
#print axioms N_line
#print axioms evaluated_off
end XXZ.StringsIX.Resonance.Model
end

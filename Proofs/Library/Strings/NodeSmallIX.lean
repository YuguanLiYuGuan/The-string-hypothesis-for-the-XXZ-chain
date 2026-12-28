import StringsIX.CoreLimit
import StringsIX.NodeLaw

/-! The lower trace at the unperturbed node tends to zero in absolute
sector mean, with no volume factor in the denominator. Exponential
free-end decay absorbs one power of the length in just one pass. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
open Prob Reorder.Fusion Selection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000

variable {c : Model} {b z Δ B g ν : ℝ} {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}

def byLength (X : Product.State) : Product.State := fun L => (L:ℂ) • X L

omit [∀ L, Nonempty (Sector L (m L))] in
theorem byLength_diag (c : Model) (V : ∀ L, Frame L (m L)) (X : Product.State)
    (L : ℕ) (i : Sector L (m L)) :
    c.diag m V (byLength X) L i = (L:ℂ) * c.diag m V X L i := by
  have he (u : Model) (W : u.Basis) (j : u.Site) (A : u.Full) :
      u.element W j (u.sectorPart ((L:ℂ) • A)) = (L:ℂ) * u.element W j (u.sectorPart A) := by
    rw [sectorPart_smul,map_smul,smul_eq_mul]
  exact he (c.withLength m L) (V L) i (X L)

omit [∀ L, Nonempty (Sector L (m L))] in
theorem tiny.vanishing {P : Weights (fun L => Sector L (m L))} {X : Product.State}
    (h : c.tiny V P (byLength X)) : Vanishing P (c.diag m V X) := by
  unfold tiny Negligible at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hp : (L:ℝ) ≠ 0 := by positivity
  simp only [byLength_diag,norm_mul,Complex.norm_natCast,
    mul_left_comm (P.p L _) (L:ℝ),←Finset.mul_sum,mul_div_cancel_left₀ _ hp]

theorem length_exp_bound (hb : 0 ≤ B) (hg : 0 < g) (L : ℕ) :
    (L:ℝ) * (B * Real.exp (-g*L)) ≤ B / g := by
  have he : g*L ≤ Real.exp (g*L) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [le_div_iff₀ hg,neg_mul,Real.exp_neg]
  calc
    _ = B * (g*L * (Real.exp (g*L))⁻¹) := by ring
    _ ≤ B * (Real.exp (g*L) * (Real.exp (g*L))⁻¹) := by gcongr
    _ = B := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]

theorem strip.scaled_lower (hs : c.strip) (b z Δ : ℝ) (i j : c.Core) :
    short b z Δ (byLength (c.lo₀ false i j)) := by
  obtain ⟨B,g,hB,hg,H⟩ := lower_cost hs b z Δ
  apply short_fee (r:=false) (A:=byLength (c.lo₀ false i j)) (B:=B/g)
  filter_upwards [H] with w hw n
  have he := hw n false i j
  simp only [fee,byLength,Bool.false_eq_true,ite_false,Terminal.freeNorm_smul,
    Complex.norm_natCast] at he ⊢
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (length_exp_bound hB.le hg n)

theorem byLength_lower_open (hp : c.per = false) :
    byLength (fun n => c.lowerTrace n 0) = fun L =>
      ∑ i, ∑ j, c.lowerMobile i j 0 • (c.lo₀ true i j L * byLength (c.lo₀ false j i) L) := by
  funext L
  change (L:ℂ) • c.lowerTrace L 0 = _
  simp only [lowerTrace,hp,Bool.false_eq_true,ite_false,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he (a : ℂ) (X Y : Physical L) :
      (L:ℂ) • (a • (X*Y)) = a • (X * ((L:ℂ) • Y)) := by
    rw [mul_smul_comm,smul_comm]
  exact he _ _ _

theorem byLength_lower_periodic (hp : c.per = true) :
    byLength (fun n => c.lowerTrace n 0) = fun L =>
      ∑ i, c.lowerTwist i • byLength (c.lo₀ false i i) L := by
  funext L
  change (L:ℂ) • c.lowerTrace L 0 = _
  simp only [lowerTrace,hp,ite_true,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact smul_comm (L:ℂ) (c.lowerTwist i) (c.lowerPass 1 i i 0)

theorem strip.lower_scaled_tiny (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.tiny V (c.sectorLaw m V b) (byLength (fun n => c.lowerTrace n 0)) := by
  have he := at_angle hf
  have hν₁ : ν < 1 := hν'.trans_lt (by norm_num)
  cases hp : c.per
  · rw [byLength_lower_open hp]
    refine tiny.total fun i => tiny.total fun j => ?_
    have ha := (lo_tests hs b z (Real.cos c.t) true i j).1
    simp only [testPass,ite_true] at ha
    have hy := hs.scaled_lower b z (Real.cos c.t) j i
    have h : c.tiny V (c.sectorLaw m V b)
        (fun L => c.lo₀ true i j L * byLength (c.lo₀ false j i) L) :=
      short.two (A:=c.lo₀ true i j) ha hy c hν hν₁ ht hz he
    exact h.scale (c.lowerMobile i j 0)
  rw [byLength_lower_periodic hp]
  refine tiny.total fun i => ?_
  have h : c.tiny V (c.sectorLaw m V b) (byLength (c.lo₀ false i i)) :=
    short.one (hs.scaled_lower b z (Real.cos c.t) i i) c hν hν₁ ht hz he
  exact h.scale (c.lowerTwist i)

/-- The absolute mean of the unscaled lower trace under the actual
sector law vanishes. This statement does not use bulk clustering. -/
theorem strip.lower_vanishing (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    Vanishing (c.sectorLaw m V b) (c.diag m V (fun n => c.lowerTrace n 0)) :=
  (hs.lower_scaled_tiny hf hν hν' ht hz).vanishing

theorem strip.lower_vanishing_prescribed (hs : c.strip)
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    Vanishing (c.sectorLaw m V b) (c.diag m V (fun n => c.lowerTrace n 0)) :=
  hs.lower_vanishing (fun L => (hf L).fixed c.hn) hν hν' ht hz

#print axioms XXZ.StringsIX.Resonance.Model.byLength_diag
#print axioms XXZ.StringsIX.Resonance.Model.tiny.vanishing
#print axioms XXZ.StringsIX.Resonance.Model.length_exp_bound
#print axioms XXZ.StringsIX.Resonance.Model.strip.scaled_lower
#print axioms XXZ.StringsIX.Resonance.Model.byLength_lower_open
#print axioms XXZ.StringsIX.Resonance.Model.byLength_lower_periodic
#print axioms XXZ.StringsIX.Resonance.Model.strip.lower_scaled_tiny
#print axioms XXZ.StringsIX.Resonance.Model.strip.lower_vanishing
#print axioms XXZ.StringsIX.Resonance.Model.strip.lower_vanishing_prescribed
end XXZ.StringsIX.Resonance.Model
end

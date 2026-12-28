import StringsIX.CoreTiny

/-! Free Gibbs estimates are needed only for the centered factor. Allow the
best center at the current tilt to differ from its limit by o(1). -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 620000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder

variable {X Y : Product.State}
  {P : Weights (fun L => Sector L (m L))}

def sublinear (b z Δ : ℝ) (A : Product.State) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) →
    ∃ (F : Product.State) (d : ℕ) (K : ℝ),
      Tendsto (fun L => ‖A L - F L‖ / (L:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, weighted (Gibbs.root (freeExponent b (s L) Δ) L) (F L) ≤
        K * (L * (1+Real.log L)^d)

theorem sublinear.one {A : Product.State} (ha : sublinear b z Δ A) (c : Model)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    c.tiny V (Boundary.thermal b E) A := by
  obtain ⟨s,hs,C,δ,ρ,hC,hδ,hρ,hρ',h⟩ := efficient_domination
    (eigen:=fun L => spinBasis (V L)) (m:=m) (φ:=φ) hν hν' ht hz he
  obtain ⟨F,d,K,hK,hv⟩ := ha s hs
  have hf : c.tiny V (Boundary.thermal b E) F := by
    refine Negligible.of_majorant
      (q:=fun L i => ‖Reorder.op (F L) (liftVector (spinBasis (V L) i))‖) ?_
      (Eventually.of_forall fun L i => (c.withLength m L).estimate_full (V L) i (F L))
    refine scaled_price (x:=fun L => ∑ i, boltzmann (fun k => -b*E L k) i *
          ‖Reorder.op (F L) (liftVector (spinBasis (V L) i))‖)
          (d:=d) (j:=1) (C:=C*K) hρ hρ' hδ
          (fun _ => sum_nonneg fun _ _ => mul_nonneg (boltzmann_nonneg _ _) (norm_nonneg _)) ?_
    filter_upwards [h,hv] with L hL hV
    obtain ⟨q,hq,hl,hm⟩ := hL
    refine ⟨q,hl,?_⟩
    have hc := single_trace (A:=F L) (boltzmann_nonneg _) (sum_boltzmann _) hq.le hm
    rw [pow_one,mul_assoc C]
    exact hc.trans (mul_le_mul_of_nonneg_left hV hC.le)
  have hr : c.tiny V (Boundary.thermal b E) (fun L => A L - F L) := by
    refine Negligible.of_majorant (q:=fun L _ => ‖A L - F L‖) ?_ ?_
    · refine hK.congr' ?_
      filter_upwards [(Boundary.thermal b E).total] with L hL
      rw [← sum_mul,hL,one_mul]
    filter_upwards with L i
    exact ((c.withLength m L).estimate_full (V L) i (A L-F L)).trans
      (((Reorder.op (A L-F L)).le_opNorm _).trans_eq
        (by
          exact (congrArg₂ (· * ·) (Reorder.norm_op (A L-F L))
            (lift_unit (spinBasis (V L)) i)).trans (mul_one _)))
  simpa only [sub_add_cancel] using hr.plus hf

open scoped MatrixOrder ComplexOrder in
theorem multiply_free {n : ℕ} (A F S : Physical n) :
    weighted S (A*F) ≤ ‖A‖^2 * weighted S F := by
  have h : 0 ≤ (F*S) * (F*S)ᴴ := by
    simpa only [star_eq_conjTranspose] using mul_star_self_nonneg (F*S)
  have hp := trace_pos_mul h (sub_nonneg.mpr (star_bound A))
  simp only [Matrix.mul_sub, mul_smul_comm, trace_sub, trace_smul,
    Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sub_nonneg,Matrix.mul_one] at hp
  rw [weighted,Matrix.mul_assoc]
  change weighted (F*S) A ≤ ‖A‖^2 * square (F*S)
  rw [weighted_trace,square_trace]
  exact hp

theorem sublinear.multiply {A X : Product.State} (ha : sublinear b z Δ A)
    (hx : ∀ L, ‖X L‖ ≤ B) : sublinear b z Δ (fun L => X L * A L) := by
  intro s hs
  obtain ⟨F,d,K,hK,hv⟩ := ha s hs
  refine ⟨fun L => X L * F L,d,B^2*K,?_,?_⟩
  · have ht := hK.const_mul B
    rw [mul_zero] at ht
    refine squeeze_zero (fun L => by positivity) (fun L => ?_) ht
    rw [← Matrix.mul_sub,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hx L) (norm_nonneg _))) (by positivity)
  filter_upwards [hv] with L hL
  rw [mul_assoc (B^2)]
  exact (multiply_free _ _ _).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (hx L) _) hL (weighted_nonneg _ _) (sq_nonneg _))

#print axioms sublinear.one
#print axioms multiply_free
#print axioms sublinear.multiply
end XXZ.StringsIX.Resonance.Model
end

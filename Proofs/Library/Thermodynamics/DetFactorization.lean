import XXZ.PhaseFourDetInterior
import XXZ.PhaseThreeAngleFactor
import XXZ.PhaseFourSiteJacobian
import XXZ.PhaseFourDetEndpoints
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Step 65 (5), interior nodes. This implication uses the sum of
the unscaled Jacobian orders and the number of complete orbits at the
homogeneous source. Neither quantity is replaced by a generic fibre. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det
open Step33 Step37 Step60.Fusion Step61.Orbit Step61.Site Step64.Angles
variable {n m d : ℕ} {H : ℂ → FcMat n} {q t : Word n → ℂ → ℂ[X]}
    {w : Word n → ℂ → FcWronskian.Index n → ℂ} {b j : Word n → ℤ}
    {O : Step34.Mat n} {τ : Word n → ℂ → ℂ → ℂ}

theorem AtNode.jacobian_sum (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m)
    {R P L : Word n → ℂ[X]}
    (hq : ∀ i, q i (angle d m) = R i * (P i).comp (orbitLambda m d))
    (ht : ∀ i, t i (angle d m) = R i * (L i).comp (orbitLambda m d)) :
    ((poly n).rootMultiplicity (Angle.node m d:ℂ) : ℤ) =
      (∑ i, j i) + (m:ℤ) * ∑ i, ((P i).natDegree:ℤ) := by
  rw [h.multiplicity,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [h.order_B g hm hd i (hq i) (ht i)];ring

theorem AtNode.interior_order (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m)
    {R P L : Word n → ℂ[X]}
    (hq : ∀ i, q i (angle d m) = R i * (P i).comp (orbitLambda m d))
    (ht : ∀ i, t i (angle d m) = R i * (L i).comp (orbitLambda m d))
    (hJ : (∑ i, j i) = -((m:ℤ)-2)*U n m)
    (hc : (∑ i, ((P i).natDegree:ℤ)) = U n m) :
    (poly n).rootMultiplicity (Angle.node m d:ℂ) = Angle.loss n m := by
  apply Int.ofNat_inj.mp
  rw [h.jacobian_sum g hm hd hq ht,hJ,hc,Angle.loss_U]
  ring


theorem AtNode.branch_order (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m)
    {R P L : ℂ[X]} (i : Word n)
    (hq : q i (angle d m) = R * P.comp (orbitLambda m d))
    (ht : t i (angle d m) = R * L.comp (orbitLambda m d))
    (hv : SiteVariation n m d (q i) (t i)) :
    j i = -((m:ℤ)-2)*P.natDegree ∧ j i - b i = 2*(P.natDegree:ℤ) := by
  obtain ⟨R',P',L',hq',ht',he⟩ := (g.solution i).jacobian hm hd hv
    (v:=w i) (h.polynomials.mono fun _ hz => hz i)
  have h₁ := h.order_B g hm hd i hq ht
  have h₂ := h.order_B g hm hd i hq' ht'
  have hn : (m:ℤ) ≠ 0 := by omega
  have hp := neg_injective (mul_right_cancel₀ hn (h₂.symm.trans h₁))
  rw [h.jacobian,WithTop.coe_inj,hp] at he
  exact ⟨he,by rw [he,h₁];ring⟩

theorem AtNode.order_of_variations (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m)
    {R P L : Word n → ℂ[X]}
    (hq : ∀ i, q i (angle d m) = R i * (P i).comp (orbitLambda m d))
    (ht : ∀ i, t i (angle d m) = R i * (L i).comp (orbitLambda m d))
    (hv : ∀ i, SiteVariation n m d (q i) (t i)) :
    ((poly n).rootMultiplicity (Angle.node m d:ℂ) : ℤ) = 2*∑ i, ((P i).natDegree:ℤ) := by
  rw [h.multiplicity,mul_sum]
  exact sum_congr rfl fun i _ => (h.branch_order g hm hd i (hq i) (ht i) (hv i)).2

/-- The remaining specializations are stated for a single physical
frame, with level counted on those very same columns. -/
def AtInterior (n m d : ℕ) : Prop :=
  ∃ O H q t τ, ∃ R P L : Word n → ℂ[X],
    Step61.Site.Homogeneous n m d O H q t τ ∧
    (∀ i, q i (angle d m) = R i * (P i).comp (orbitLambda m d)) ∧
    (∀ i, t i (angle d m) = R i * (L i).comp (orbitLambda m d)) ∧
    (∀ i, SiteVariation n m d (q i) (t i)) ∧
    (∑ i, ((P i).natDegree:ℤ)) = U n m

theorem AtInterior.matches (h : AtInterior n m d) (hm : m ∈ Icc 2 n)
    (hd : d ∈ Angle.numerators m) :
    (poly n).rootMultiplicity (Angle.node m d:ℂ) =
    (Angle.corrected n).rootMultiplicity (Angle.node m d:ℂ) := by
  obtain ⟨O,H,q,t,τ,R,P,L,g,hq,ht,hv,hc⟩ := h
  obtain ⟨hs,hn⟩ := mem_Icc.mp hm
  have hd' := (Angle.valid hs hd).2.2.symm
  obtain ⟨w,b,j,h⟩ := at_node g hs hd'
  apply Int.ofNat_inj.mp
  rw [Angle.corrected_interior n hs hd,ite_eq_left hn,
    h.order_of_variations g hs hd' hq ht hv,hc,Angle.loss_U]

end XXZ.Step65.Det

end

/-! Step 65 (5). The unproved comparisons are hypotheses of
factorization_of_orders. The equality at the negative endpoint,
both exterior intervals and the contribution of the interior
Sylvester determinants are already discharged. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det
open Step37 Arithmetic

theorem order_exterior (n : ℕ) {x : ℝ} (hx : x < -2 ∨ 2 < x) :
    (poly n).rootMultiplicity (x:ℂ) = 0 := by
  have h (y : ℝ) (hy : 2 < y) : (poly n).rootMultiplicity (y:ℂ) = 0 := by
    have hn : 1 < y/2 := by linarith
    apply rootMultiplicity_eq_zero
    have he : (y:ℂ) = 2*Complex.cosh (Real.arcosh (y/2)) := by
      rw [←Complex.ofReal_cosh,Real.cosh_arcosh hn.le]
      push_cast
      ring
    rw [IsRoot.def,he,←value_eq]
    exact nonvanishing n (Real.arcosh_pos hn)
  rcases hx with hx|hx
  · simpa [Reflection.multiplicity_neg] using h (-x) (by linarith)
  exact h x hx

def Node (n : ℕ) (x : ℂ) : Prop :=
  ∃ m ∈ Icc 2 n, ∃ d ∈ Angle.numerators m, x = (Angle.node m d:ℂ)

theorem corrected_off {n : ℕ} {x : ℂ} (ha : x ≠ 2) (hb : x ≠ -2) (hc : ¬Node n x) :
    (Angle.corrected n).rootMultiplicity x = (polyC (xxzPoly n)).rootMultiplicity x := by
  have he : ¬(Angle.extra n).IsRoot x := by
    unfold IsRoot Angle.extra
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr ?_
    intro m hm
    rw [eval_pow]
    apply pow_ne_zero
    rw [Angle.psi,eval_prod]
    refine prod_ne_zero_iff.mpr fun d hd => ?_
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr fun h => hc ⟨m,hm,d,hd,h⟩
  have hf : ¬(Angle.boundary n).IsRoot x := by
    unfold IsRoot Angle.boundary
    simp only [eval_mul,eval_pow,eval_sub,eval_C,eval_X]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ha)) (pow_ne_zero _ (sub_ne_zero.mpr hb))
  have hp := mul_ne_zero (Angle.poly_ne n) (Angle.boundary_monic n).ne_zero
  rw [Angle.corrected,rootMultiplicity_mul (mul_ne_zero hp (Angle.monic_extra n).ne_zero),
    rootMultiplicity_mul hp,rootMultiplicity_eq_zero he,rootMultiplicity_eq_zero hf,
    add_zero,add_zero]

theorem factorization_of_orders (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : (poly n).rootMultiplicity 2 = Angle.endOrder n)
    (hr : ∀ x : ℝ, -2 < x → x < 2 → ¬ Node n x → (poly n).eval (x:ℂ) ≠ 0)
    (hc : ∀ x : ℂ, x.im ≠ 0 →
      (poly n).rootMultiplicity x = (polyC (xxzPoly n)).rootMultiplicity x) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = C c * Angle.corrected n := by
  classical
  have hm (x : ℂ) : (poly n).rootMultiplicity x = (Angle.corrected n).rootMultiplicity x := by
    by_cases hx : Node n x
    · obtain ⟨m,hm,d,hd,rfl⟩ := hx
      exact (hi m hm d hd).matches hm hd
    by_cases hp : x = 2
    · subst x
      simpa [he] using (Angle.corrected_endpoint n 2 (.inl rfl)).symm
    by_cases hn : x = -2
    · subst x
      simpa [Reflection.endpoints,he] using (Angle.corrected_endpoint n (-2) (.inr rfl)).symm
    rw [corrected_off hp hn hx]
    by_cases hz : x.im = 0
    · obtain ⟨y,rfl⟩ : ∃ y : ℝ, (y:ℂ) = x := ⟨x.re,Complex.ext rfl hz.symm⟩
      rw [rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot (y:ℂ) from Near.center_ne n y)]
      by_cases hy : y < -2 ∨ 2 < y
      · exact order_exterior n hy
      push Not at hy
      have hl : -2 < y := hy.1.lt_of_ne (by intro e;apply hn;rw [←e];norm_num)
      have hu : y < 2 := hy.2.lt_of_ne (by intro e;apply hp;rw [e];norm_num)
      exact rootMultiplicity_eq_zero (hr y hl hu hx)
    exact hc _ hz
  have er : (poly n).roots = (Angle.corrected n).roots := by
    apply Multiset.ext.mpr
    intro x
    rw [count_roots,count_roots,hm]
  have hg := leadingCoeff_ne_zero.mpr (poly_nonzero n)
  have hd := leadingCoeff_ne_zero.mpr (show Angle.corrected n ≠ 0 from
    mul_ne_zero (mul_ne_zero (Angle.poly_ne n) (Angle.boundary_monic n).ne_zero)
      (Angle.monic_extra n).ne_zero)
  refine ⟨_,div_ne_zero hg hd,?_⟩
  conv_lhs => rw [(IsAlgClosed.splits (poly n)).eq_prod_roots,er]
  conv_rhs => rhs; rw [(IsAlgClosed.splits (Angle.corrected n)).eq_prod_roots]
  rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hd]

end XXZ.Step65.Det

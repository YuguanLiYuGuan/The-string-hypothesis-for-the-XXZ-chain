import XXZ.PhaseThreeOrbitLeading
import XXZ.PhaseThreeOrbitBound

/-! Return to the monic representative of (5). The proof also works for
the degree-zero denominator and the case r=0. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion
variable {m d r D : ℕ} {Q T P : ℂ[X]} {a η c : ℂ}

def adjusted (m : ℕ) (η c : ℂ) (j : ℕ) (Q T : ℂ[X]) :=
  let G := C (δ m η) * T
  C c⁻¹ * (G - C (G.coeff j / Q.coeff j) * Q)

theorem adjusted_zero (m : ℕ) (η c : ℂ) (j : ℕ) (Q T : ℂ[X]) (h : Q.coeff j ≠ 0) :
    (adjusted m η c j Q T).coeff j = 0 := by
  dsimp only [adjusted]
  rw [coeff_C_mul,coeff_sub,coeff_C_mul (p := Q),div_mul_cancel₀ _ h,sub_self,mul_zero]

theorem Equation.adjusted_le (h : Equation D m r η a P Q T) (c : ℂ) (j : ℕ) :
    (adjusted m η c j Q T).natDegree ≤ D+2*r*m := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans h.upper) ((natDegree_C_mul_le _ _).trans ?_)))
  rw [h.degree];omega

theorem Equation.adjusted_high (h : Equation D m r η a P Q T) (hr : 0 < r)
    (hm : 0 < m) (hc : c ≠ 0) (j d : ℕ) :
    factor m d r η * (c*(adjusted m η c j Q T).coeff (D+2*r*m)) = (-1:ℂ)^d := by
  dsimp only [adjusted]
  rw [coeff_C_mul,mul_inv_cancel_left₀ hc,coeff_sub,coeff_C_mul (p := Q),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < D+2*r*m by rw [h.degree];exact Nat.lt_add_of_pos_right (by positivity)),mul_zero,sub_zero,h.normalized_lead hr]

theorem Equation.restore (h : Equation D m r η a P Q T) (hc : c ≠ 0) (j : ℕ) :
    C (δ m η) * T = C c * adjusted m η c j Q T +
      C (-(c*(adjusted m η c j Q T).coeff D)) * Q := by
  let G := C (δ m η) * T
  let t := G.coeff j / Q.coeff j
  have he : C c * adjusted m η c j Q T = G - C t * Q := by
    dsimp only [adjusted]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  rw [he,← coeff_C_mul,he,coeff_sub,coeff_C_mul (p := Q)]
  have hq : Q.coeff D = 1 := by rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]
  have hg : G.coeff D = 0 := by rw [show G = C (δ m η) * T from rfl,coeff_C_mul,h.repr,mul_zero]
  rw [hq,hg,mul_one,zero_sub,neg_neg,sub_add_cancel]

variable {e b u : ℕ → ℂ} {F q t : ℕ → ℂ[X]} {j : ℕ}

theorem nonvanishing (hm : 0 < m) (he : Tendsto e atTop (𝓝 (angle d m)))
    (H : ∀ i, Equation D m r (e i) (b i) (F i) (q i) (t i))
    (hu : ∀ i, u i ≠ 0) (hc : Tendsto u atTop (𝓝 c))
    (ha : Tendsto (fun i => b i / u i ^ 2) atTop (𝓝 a))
    (ht : Converges (fun i => adjusted m (e i) (u i) j (q i) (t i)) T) : c ≠ 0 := by
  intro hz
  rcases Nat.eq_zero_or_pos r with hr|hr
  · have hl := ha.mul (hc.pow 2)
    have hh : Tendsto (fun i => b i / u i^2 * u i^2) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        ((H i).scalar hr).symm.trans (div_mul_cancel₀ _ (pow_ne_zero _ (hu i))).symm)
    have := tendsto_nhds_unique hl hh
    simp [hz] at this
  · have hl := (factor_limit hm r he).mul (hc.mul (ht.2 (D+2*r*m)))
    have hh := tendsto_nhds_unique hl
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        ((H i).adjusted_high hr hm (hu i) j d).symm))
    simp only [hz,zero_mul,mul_zero] at hh
    exact pow_ne_zero d (by norm_num : (-1:ℂ) ≠ 0) hh.symm

theorem restore_limit (H : ∀ i, Equation D m r (e i) (b i) (F i) (q i) (t i))
    (hu : ∀ i, u i ≠ 0) (hc : Tendsto u atTop (𝓝 c))
    (ha : Tendsto (fun i => b i / u i ^ 2) atTop (𝓝 a))
    (hq : Converges (fun i => C (u i)*q i) Q)
    (ht : Converges (fun i => adjusted m (e i) (u i) j (q i) (t i)) T) (hz : c ≠ 0) :
    ∃ (a : ℂ) (Q T : ℂ[X]), Tendsto b atTop (𝓝 a) ∧ Converges q Q ∧
      Converges (fun i => C (δ m (e i))*t i) T := by
  have hq' := hq.unscale hc hz
  have hG := (ht.smul hc).add (hq'.smul (hc.mul (ht.2 D)).neg)
  refine ⟨_,_,_,(ha.mul (hc.pow 2)).congr' ?_,hq',hG.eq ?_⟩
  · exact Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (hu i))
  · exact Eventually.of_forall fun i => ((H i).restore (hu i) j).symm

end XXZ.Step61.Orbit


import ProofUniformLimit
import Bridge.StepsLocalLimit

/-! Thermal/03_gibbs.tex:3–4 and 98–106. The exact asymptotic at
free ends, uniformly in b, Δ and the density away from 0 and 1. -/
noncomputable section
open Filter Metric Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original.Uniform
open Gibbs Gibbs.Bond StringsIX.SlopeIX TBA.Bridge.Steps
set_option maxHeartbeats 1200000

variable {q : Pair} {z : ℝ} {Q : ℕ → Pair} {Z : ℕ → ℝ} {L M : ℕ → ℕ}

theorem moving (hQ : Tendsto Q atTop (𝓝 q)) (hZ : Tendsto Z atTop (𝓝 z))
    (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, HasDerivAt (pressure (Q n).2 (Q n).1)
      ((M n:ℝ)/L n - 1/2) (Z n)) :
    Tendsto (fun n => √(2*π*L n*deriv (deriv (pressure (Q n).2 (Q n).1)) (Z n)) *
      mass (M n) (freeExponent (Q n).2 (Z n) (Q n).1 (L n))) atTop (𝓝 1) := by
  obtain ⟨p,A,h⟩ := family q z
  obtain ⟨δ,C,c,hC,hc,hn,hf⟩ := h.arcs hQ hZ hL hd
  let v := varianceAt q z
  have hv : 0 < v := pressure_curvature q.2 q.1 z
  have hl := gaussian_lengths (F := fun n => centred (Q n).2 (Q n).1 (Z n) (L n) (M n))
    hL hC.le hc hv (fun _ => centred_measurable _ _ _ _ _) hn hf (h.small hQ hZ hL hd)
  have he (n : ℕ) :
      ((√(L n:ℝ) * mass (M n) (freeExponent (Q n).2 (Z n) (Q n).1 (L n)) : ℝ) : ℂ) =
        (√(L n:ℝ):ℂ) * (1 / (2 * π)) * ∫ θ in Set.Icc (-π) π,
          centred (Q n).2 (Q n).1 (Z n) (L n) (M n) θ := by
    rw [Complex.ofReal_mul,centred_integral,mul_assoc]
  simp_rw [← he] at hl
  rw [← Complex.ofReal_one,← Complex.ofReal_div] at hl
  have hm : Tendsto (fun n => √(L n:ℝ) *
      mass (M n) (freeExponent (Q n).2 (Z n) (Q n).1 (L n))) atTop (𝓝 (1 / √(2*π*v))) :=
    (Complex.continuous_re.tendsto _).comp hl
  have hx := hQ.prodMk_nhds ((Complex.continuous_ofReal.tendsto _).comp hZ)
  have ht : Tendsto (fun n => ((varianceAt (Q n) (Z n) : ℝ) : ℂ)) atTop (𝓝 (v:ℂ)) := by
    refine (h.curvature.comp hx).congr' ?_
    filter_upwards [(hQ.prodMk_nhds hZ).eventually h.extensions] with n he'
    exact he'.2
  have hv' : Tendsto (fun n => varianceAt (Q n) (Z n)) atTop (𝓝 v) :=
    (Complex.continuous_re.tendsto _).comp ht
  have hnorm := ((hv'.const_mul (2*π)).sqrt).mul hm
  rw [mul_one_div,div_self (by positivity)] at hnorm
  refine hnorm.congr' (Eventually.of_forall fun n => ?_)
  rw [← mul_assoc,← Real.sqrt_mul' _ (Nat.cast_nonneg (L n)),mul_right_comm (2 * π)]
  rfl

theorem compact {K : Set (Pair × ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ x ∈ K, ∀ M : ℕ, HasDerivAt (pressure x.1.2 x.1.1)
      ((M:ℝ)/L - 1/2) x.2 →
      |√(2*π*L*deriv (deriv (pressure x.1.2 x.1.1)) x.2) *
        mass M (freeExponent x.1.2 x.2 x.1.1 L) - 1| < ε := by
  by_contra! h
  choose L hL x hx M hd hbad using h
  obtain ⟨u,_,φ,hφ,hx'⟩ := hK.tendsto_subseq hx
  have hL' : Tendsto (fun n => L (φ n)) atTop atTop :=
    (tendsto_atTop_mono hL tendsto_id).comp hφ.tendsto_atTop
  have hl := moving (Q:=fun n => (x (φ n)).1) (Z:=fun n => (x (φ n)).2)
    (M:=fun n => M (φ n)) ((continuous_fst.tendsto u).comp hx') ((continuous_snd.tendsto u).comp hx') hL' (.of_forall fun n => hd (φ n))
  obtain ⟨n,hn⟩ := (hl.eventually (ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq] at hn
  exact (not_lt_of_ge (hbad (φ n))) hn

/-- The field is selected separately for every length. Neither b, Δ
nor the ratio M/L is required to converge. -/
theorem free_local_clt (R : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ b Δ : ℝ, |b| ≤ R → |Δ| ≤ R → ∀ M : ℕ,
      η*L ≤ M → (M:ℝ) ≤ (1-η)*L → ∀ z : ℝ,
      HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
      |√(2*π*L*deriv (deriv (pressure b Δ)) z) *
        mass M (freeExponent b z Δ L) - 1| < ε := by
  let B := (Real.log 2 + 2*pairBound R R)/η
  let I := Set.Icc (-R) R
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨N,h⟩ := compact ((hI.prod hI).prod (isCompact_Icc (a:=-B) (b:=B))) hε
  refine ⟨N+1,?_⟩
  intro L hL b Δ hb hΔ M hM hM' z hz
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : |z| ≤ B := by
    refine field_le hη (pairBound_mono hb hΔ)
      (subgradient_of_hasDerivAt (pressure_convex b Δ) hz) ?_
    exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hL').mpr hM],
      by linarith [(div_le_iff₀ hL').mpr hM']⟩
  exact h L (by omega) ((Δ,b),z) ⟨⟨abs_le.mp hΔ,abs_le.mp hb⟩,abs_le.mp hB⟩ M hz

/-- One choice of field, made for each individual sector, gives both the
sharp free-end estimate and the two-sided bounds for every boundary. -/
theorem selected (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ L : ℕ, N ≤ L → ∀ b Δ : ℝ, |b| ≤ R → |Δ| ≤ R → ∀ M : ℕ,
    η*L ≤ M → (M:ℝ) ≤ (1-η)*L → ∃ z : ℝ,
    HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z ∧
    (∀ u, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) u → u = z) ∧
    |√(2*π*L*deriv (deriv (pressure b Δ)) z) * mass M (freeExponent b z Δ L) - 1| < ε ∧
    ∀ gL gR φ : ℝ, |gL| ≤ R → |gR| ≤ R → ∀ per : Bool,
      c/√(L:ℝ) ≤ mass M (exponent b z Δ gL gR φ per L) ∧
      mass M (exponent b z Δ gL gR φ per L) ≤ C/√(L:ℝ) := by
  obtain ⟨c,C,N,hc,hC,h⟩ := local_limit R hη
  refine ⟨c,C,hc,hC,fun ε hε => ?_⟩
  obtain ⟨N',h'⟩ := free_local_clt R hη hε
  refine ⟨N+N'+1,?_⟩
  intro L hL b Δ hb hΔ M hM hM'
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hmono,hrange⟩ := field_range b Δ
  have hm : (M:ℝ)/L - 1/2 ∈ Set.range (deriv (pressure b Δ)) := by
    rw [hrange]
    exact ⟨by linarith [(le_div_iff₀ hL').mpr hM],by linarith [(div_le_iff₀ hL').mpr hM']⟩
  obtain ⟨z,hz⟩ := hm
  have hd : HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z := by
    rw [← hz]
    exact (pressure_analytic_field b Δ z).differentiableAt.hasDerivAt
  refine ⟨z,hd,fun u hu => hmono.injective (hu.deriv.trans hd.deriv.symm),
    h' L (by omega) b Δ hb hΔ M hM hM' z hd,?_⟩
  exact fun gL gR φ hgL hgR per =>
    h b Δ gL gR φ hb hΔ hgL hgR per L (by omega) M hM hM' z hd

#print axioms selected

#print axioms moving
#print axioms compact
#print axioms free_local_clt
end XXZ.AnnalsGibbs.Original.Uniform
end

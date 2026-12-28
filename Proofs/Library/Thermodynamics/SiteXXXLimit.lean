import XXZ.PhaseFourSiteXXXCycle
import XXZ.PhaseFourSitePoints
import XXZ.PhaseFourDetRatDistinct

/-! Step 60 isotropic (6), before taking a limit of eigenvectors.
Divide the scalar Baxter equation by η(η²)^(2n+m). The common
nonzero factor V(0) in the limit will cancel. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step37.FcWronskian Step60.Fusion Chart Auxiliary Step65.Det.Isotropic
open Step65.Det.Isotropic.Rational

variable {n m : ℕ} {θ : Fin (2*n) → ℂ} {x : Point n m} {w : ℂ → Index n → ℂ}
    {z : ℂ} {τ : ℂ → ℂ}

def arg (z b : ℂ) := (sinh (z*b)/z)^2
def q (m : ℕ) (y : Index n → ℂ) (z b : ℂ) := (Q n y).eval (FcWronskian.s (z*b))/(z^2)^m
def den (n : ℕ) (z b : ℂ) := sinh (z*(2*b))/z * (sinh z/z)^(2*(2*n))
def num (θ : Fin (2*n) → ℂ) (z a b : ℂ) :=
  2*(sinh (z*a)/z)*cosh (z*b)*(sites θ).eval (arg z a)

theorem arg_mul (hz : z ≠ 0) (b : ℂ) : z^2*arg z b = FcWronskian.s (z*b) := by
  rw [arg,←mul_pow,mul_div_cancel₀ _ hz]
  rfl

theorem scaled_sites (θ : Fin (2*n) → ℂ) (hz : z ≠ 0) (b : ℂ) :
    sitePower (n:=n) (shifts θ z) (z*b) = (z^2)^(2*n) * (sites θ).eval (arg z b) := by
  simp only [sitePower,sites,eval_prod,eval_sub,eval_X,eval_C]
  have he (i : Fin (2*n)) : FcWronskian.s (z*b)-FcWronskian.s (shifts θ z i) =
      z^2*(arg z b - θ i ^ 2) := by
    rw [mul_sub,arg_mul hz,shifts]
    simp only [FcWronskian.s,fcDirectionShift_sinh,mul_pow]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem scaled_equation {y : Index n → ℂ} (hz : z ≠ 0)
    (h : ScalarEquation n z (shifts θ z) y τ) (m : ℕ) (b : ℂ) :
    τ (z*(b-1/2)) * den n z b * q m y z b =
      num θ z (b+1/2) (b-1/2) * q m y z (b-1) +
      num θ z (b-1/2) (b+1/2) * q m y z (b+1) := by
  have he := h.2 (z*(b-1/2))
  rw [normDen,numeratorA,numeratorD,
    show z*(b-1/2)+z/2 = z*b by ring,show z*(b-1/2)-z/2 = z*(b-1) by ring,
    show z*(b-1/2)+3*z/2 = z*(b+1) by ring,show z*(b-1/2)+z = z*(b+1/2) by ring,
    show 2*(z*(b-1/2))+z = z*(2*b) by ring,scaled_sites θ hz,scaled_sites θ hz] at he
  unfold den num q
  rw [div_pow,pow_mul z 2 (2*n)]
  linear_combination (norm := (field_simp; ring)) he / (z*(z^2)^(2*n)*(z^2)^m)

theorem arg_limit (b : ℂ) :
    Tendsto (fun z => arg z b) (𝓝[≠] (0:ℂ)) (𝓝 (b^2)) :=
  (sinh_linear (linear b) (zero_mul _)).pow 2

theorem den_limit (n : ℕ) (b : ℂ) :
    Tendsto (fun z => den n z b) (𝓝[≠] (0:ℂ)) (𝓝 (2*b)) := by
  have he := (sinh_linear (linear (2*b)) (zero_mul _)).mul
    ((sinh_linear (hasDerivAt_id' _) rfl).pow (2*(2*n)))
  rw [one_pow,mul_one] at he
  exact he

theorem num_limit (θ : Fin (2*n) → ℂ) (a b : ℂ) :
    Tendsto (fun z => num θ z a b) (𝓝[≠] (0:ℂ)) (𝓝 (2*a*(sites θ).eval (a^2))) := by
  have hv : Tendsto (fun z => cosh (z*b)) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have hc : Continuous (fun z => cosh (z*b)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  have hs := (sites θ).continuous.tendsto (a^2)
  have he := (((sinh_linear (linear a) (zero_mul _)).const_mul 2).mul hv).mul
    (hs.comp (arg_limit a))
  rw [mul_one] at he
  exact he

theorem eval_limit {p : ℂ → ℂ[X]} (hp : Family p 0) {f : ℂ → ℂ} {a : ℂ}
    (hf : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 a)) :
    Tendsto (fun z => (p z).eval (f z)) (𝓝[≠] (0:ℂ)) (𝓝 ((p 0).eval a)) := by
  obtain ⟨N,hN⟩ := hp.bounded
  simp only [fun z => eval_eq_sum_range' (Nat.lt_succ_of_le (hN z))]
  exact tendsto_finsetSum _ fun j _ =>
    ((hp.coeff j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hf.pow j)

theorem q_limit (h : Factor x w) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ b, Tendsto (fun z => q m (w z) z b) (𝓝[≠] (0:ℂ))
      (𝓝 ((first x).eval (b^2)*a)) := by
  obtain ⟨U,V,hU,hV,hu,hv,he⟩ := h
  refine ⟨_,hv,fun b => ?_⟩
  have ht : Tendsto (fun z => FcWronskian.s (z*b)) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have hc : Continuous (fun z => FcWronskian.s (z*b)) := by unfold FcWronskian.s;fun_prop
    simpa [FcWronskian.s] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  rw [←hu]
  apply ((eval_limit hU (arg_limit b)).mul (eval_limit hV ht)).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  have hn' : z ≠ 0 := hn
  rw [q,hz.2,small,eval_mul,←arg_mul hn',scaleRoots_eval_mul,hz.1.1]
  apply (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hn'))).mpr
  rw [arg_mul hn']
  ring

end XXZ.Step61.Site.XXX

end



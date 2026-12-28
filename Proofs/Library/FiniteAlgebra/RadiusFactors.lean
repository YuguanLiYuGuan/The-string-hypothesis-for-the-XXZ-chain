import XXZ.PhaseThreeRadiusSigns
import XXZ.PhaseThreeRadiusEquations

/-! Passage to the frozen row, cf. FusionPhysicalFrozenMovingCells
and FusionFrozenPolynomialLimit. To retain multiplicities it suffices
to take a limit of divisibility by the monic product over the chosen
zeros. Its leading coefficient is known. No simplicity is required. -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor
variable {n k : ℕ} {p : ℕ → Line n} {s : Sheet p}

def factors (u : Fin k → ℂ) := ∏ i, (X - C (u i))

theorem factors_monic (u : Fin k → ℂ) : (factors u).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem factors_degree (u : Fin k → ℂ) : (factors u).natDegree = k := by
  rw [factors,natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp

theorem factors_limit {v : ℕ → Fin k → ℂ} {u : Fin k → ℂ}
    (l : Tendsto v atTop (𝓝 u)) (z : ℂ) :
    Tendsto (fun i => (factors (v i)).eval z) atTop (𝓝 ((factors u).eval z)) := by
  simp only [factors,eval_prod,eval_sub,eval_X,eval_C]
  exact tendsto_finsetProd _ fun j _ => tendsto_const_nhds.sub (tendsto_pi_nhds.mp l j)

private theorem factor_limit {u : Fin k → ℂ} {v : ℕ → Fin k → ℂ}
    {B : ℂ[X]} {R : ℕ → ℂ[X]} {m d : ℕ}
    (nv : ∀ i, u i ≠ 0) (l : Tendsto v atTop (𝓝 u))
    (dvd : ∀ i, factors (v i) ∣ R i) (hd : ∀ i, (R i).natDegree ≤ d)
    (ht : ∀ᶠ z in cofinite, Tendsto (fun i => (R i).eval z) atTop (𝓝 (z^m * B.eval z))) :
    factors u ∣ B := by
  choose H hH using dvd
  have bound : ∀ᶠ i in atTop, (H i).natDegree ≤ d := by
    filter_upwards with i
    by_cases he : H i = 0
    · simp [he]
    have h := hd i
    rw [hH,natDegree_mul (factors_monic _).ne_zero he] at h
    omega
  let S := {z : ℂ | (factors u).eval z ≠ 0 ∧
    Tendsto (fun i => (R i).eval z) atTop (𝓝 (z^m * B.eval z))}
  have hf : ∀ᶠ z in cofinite, (factors u).eval z ≠ 0 := by
    filter_upwards [((factors u).roots.toFinset.finite_toSet).compl_mem_cofinite] with z hz
    intro e
    exact hz (Multiset.mem_toFinset.mpr ((mem_roots (factors_monic u).ne_zero).mpr e))
  have hs : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr (hf.and ht).frequently
  have lim : ∀ z ∈ S, Tendsto (fun i => (H i).eval z) atTop
      (𝓝 (z^m * B.eval z / (factors u).eval z)) := by
    intro z hz
    apply (hz.2.div (factors_limit l z) hz.1).congr'
    filter_upwards [(factors_limit l z).eventually_ne hz.1] with i hi
    simp only [Pi.div_apply]
    rw [hH,eval_mul,mul_div_cancel_left₀ _ hi]
  obtain ⟨T,hT⟩ := FusionFrozenPolynomialLimit.interpolate hs bound lim
  have e : factors u ∣ X^m*B := by
    refine ⟨T,Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono ?_)⟩
    intro z hz
    simp only [Set.mem_ofPred_eq,eval_mul,eval_X,eval_pow,hT z hz]
    field_simp [hz.1]
  have h0 : (factors u).eval 0 ≠ 0 := by
    simp only [factors,eval_prod,eval_sub,eval_X,eval_C,zero_sub]
    exact prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (nv i)
  have cop : IsCoprime (factors u) X := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases h : z = 0
    · subst z;exact Or.inl (by simpa using h0)
    · exact Or.inr (by simpa using h)
  exact cop.pow_right.dvd_of_dvd_mul_left e

open Step61.Fixed.Comparison.Fused.AtSign

theorem divides_hole (s : Sheet p) (j : Fin (2*n))
    (live : 0 < FusionPhysicalFrozenShift.height s.f j.val)
    {u : Fin k → ℂ} {v : ℕ → Fin k → ℂ}
    (nv : ∀ i, u i ≠ 0) (l : Tendsto v atTop (𝓝 u))
    (dvd : ∀ i, factors (v i) ∣ P (p i) (j.val+1)) : factors u ∣ s.B j := by
  let r := j.val+1
  let R (i : ℕ) := C ((p i).q ^ (-(H s.shape j:ℤ))) * P (p i) r
  have hd (i : ℕ) : (R i).natDegree ≤ (2+(r+1))+(2*n+2*n) :=
    (natDegree_C_mul_le ..).trans (P_degree _ _)
  apply factor_limit (m:=offsetD r + (2*n-H s.shape j)) nv l
    (fun i => dvd_mul_of_dvd_right (dvd i) _) hd
  filter_upwards [s.low j (s.live.mpr live),eventually_cofinite_ne 0,eventually_cofinite_ne 1,
    eventually_cofinite_ne (-1)] with z hl hz hp hm
  rw [pow_add,mul_assoc]
  apply ((D_limit s.small r z).mul hl).congr'
  filter_upwards [eventually_regular s.small hz hp hm] with i hi
  simp only [eval_mul,eval_C,r,P_annulus _ hi.1 hi.2.1 hi.2.2]
  ring

end XXZ.Arithmetic.Exterior

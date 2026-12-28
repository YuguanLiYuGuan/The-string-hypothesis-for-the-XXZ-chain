import XXZ.PhaseThreePrimitiveTable

/-! Step 60 §1. Recover the initial coefficient from the weighted table.
The power of q depends on the column. Separate the total integer exponent
into its positive and negative parts before applying polynomial division. -/

noncomputable section
open Polynomial Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ}

private theorem power_weight (D w : ℕ) (z : ℤ) (q d x : ℂ) (hq : q ≠ 0)
    (hw : w = (-z).toNat) :
    ((d / q^D) * (q^z * x))^2 =
      q^(2*z.toNat) * (d*x)^2 / q^(2*(w+D)) := by
  have he : q^z = q^z.toNat / q^w := by
    have h : z = (z.toNat:ℤ) - (w:ℤ) := by omega
    conv_lhs => rhs; rw [h]
    rw [zpow_sub₀ hq,zpow_natCast,zpow_natCast]
  rw [he,Nat.mul_comm 2 z.toNat,Nat.mul_comm 2 (w+D),pow_mul,pow_mul,pow_add]
  field_simp

theorem test_initial (p : ℕ → Frame n) (W : Word n → ℤ) (f : Word n → Line n → ℂ)
    (V : Sq n ℂ) (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hf : ∀ a, Realized (f a)) (hV : WeightedLimit p W f V) (hne : V.det ≠ 0) :
    ∃ B : Family n, Tests B ∧ traceGram B ≠ 0 ∧
      ((traceGram B).trailingCoeff : ℂ) = V.det^2 := by
  obtain ⟨B,D,hB,hD,he⟩ := test_table f hf
  have hl := limit_trailing D hq (fun i => (p i).q_ne)
  rw [hD,Int.cast_one] at hl
  have ht := (hl.mul hV.det).pow 2
  rw [one_mul] at ht
  let z := ∑ j, W j
  let P := X^(2*z.toNat) * traceGram B
  let d := 2*((-z).toNat + D.natTrailingDegree)
  have hlim : Tendsto (fun i => numericC (p i).q P / (p i).q^d) atTop (𝓝 (V.det^2)) := by
    apply ht.congr'
    filter_upwards with i
    unfold P
    rw [map_mul, map_pow, numericC_X, he]
    exact power_weight D.natTrailingDegree _ z _ _ _ (p i).q_ne rfl
  obtain ⟨hp,_,hc⟩ := trailing_of_limit hq (fun i => (p i).q_ne) (pow_ne_zero 2 hne) hlim
  refine ⟨B,hB,?_,?_⟩
  · exact right_ne_zero_of_mul hp
  · unfold P at hc
    rwa [trailingCoeff_mul, trailingCoeff_X_pow, one_mul] at hc

theorem limit_det_sq (p : ℕ → Frame n) (W : Word n → ℤ) (f : Word n → Line n → ℂ)
    (V : Sq n ℂ) (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hf : ∀ a, Realized (f a)) (hV : WeightedLimit p W f V)
    {a : OrderBasis n} (ha : PrimitiveCoordinates a) :
    ∃ t : ℤ, V.det^2 = (t:ℂ)^2 * ((orderGram a).leadingCoeff:ℂ) := by
  by_cases hne : V.det = 0
  · exact ⟨0,by simp [hne]⟩
  obtain ⟨B,hB,h,ht⟩ := test_initial p W f V hq hf hV hne
  obtain ⟨t,_,he⟩ := hB.trailing_eq h ha
  have hc := congrArg (fun x : ℚ => (x:ℂ)) he
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] at hc
  exact ⟨t,ht.symm.trans hc⟩

end XXZ.Step61.Fixed.Comparison

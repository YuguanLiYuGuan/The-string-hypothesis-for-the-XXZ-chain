import XXZ.PhaseThreeFreeLimit
import XXZ.PhaseThreeFreeNodes
import XXZ.PhaseThreeFreeTest

/-! Step 60, free point (1), and distribution §3. This entry point
uses the leading tables of the actual test determinants (8)–(9).
The simple joint spectrum of the compressed derivatives and the
identification of those tables are not assumed elsewhere here. -/
noncomputable section
open Filter Polynomial NumberField
open scoped Topology
namespace XXZ.Step60.Free
open Step33 Arithmetic

/-- The input left from (9) and the individual factor bounds.
The three lists give the spectral parameters in the three products
of (8). The integer k is the order of vanishing in X. -/
def TestProducts : Prop :=
  ∃ c : ℕ, ∀ᶠ n in atTop, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (s b t : Word n → List (𝓞 K)) (k : ℕ),
    (∀ j < k, (testGram s b t).coeff j = 0) ∧ (testGram s b t).coeff k ≠ 0 ∧
    ∀ σ : K →+* ℂ, Tables n c (σ ((testGram s b t).coeff k))

theorem TestProducts.productBound (h : TestProducts) : ProductBound := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨K,_,_,s,b,t,k,hk,hne,hprod⟩ := hn
  have hnz : testGram s b t ≠ 0 := by
    intro h0
    exact hne (by rw [h0,coeff_zero])
  have he : (testGram s b t).natTrailingDegree = k := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero hne) ?_
    exact le_of_not_gt fun hlt => trailingCoeff_ne_zero.mpr hnz (hk _ hlt)
  apply productAt_of_test s b t hnz
  intro σ
  rw [trailingCoeff,he]
  exact hprod _

theorem TestProducts.angle_two (h : TestProducts) (hl : LeadingBound) :
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) :=
  angle_two_tendsto h.productBound hl

def geometricMean (n : ℕ) : ℝ :=
  (((polyC (xxzPoly n)).roots.map (fun z => ‖z/2‖)).prod) ^
    (1 / ((xxzPoly n).natDegree : ℝ))

theorem geometricMean_eq (n : ℕ) (hn : 2 ≤ n) :
    geometricMean n = (1/2 : ℝ) * Real.exp (angleValue (xxzPoly n) 2) := by
  let P := xxzPoly n
  have hp : P ≠ 0 := leadingCoeff_ne_zero.mp (leading_pos n).ne'
  have hM : (P.natDegree : ℝ) ≠ 0 := by exact_mod_cast (xxzPoly_pos hn).ne'
  have hz (z : ℂ) (h : z ∈ (polyC P).roots) : z ≠ 0 := by
    intro he
    exact xxzPoly_noReal _ z h (by rw [he]; simp)
  have hpos : ∀ x ∈ (polyC P).roots.map (fun z => ‖z/2‖), 0 < x := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := Multiset.mem_map.mp hx
    exact norm_pos_iff.mpr (div_ne_zero (hz z hz') (by norm_num))
  have ha : angleValue P 2 = ((polyC P).roots.map (fun z => Real.log ‖z‖)).sum /
      (P.natDegree:ℝ) := by
    rw [angleValue_eq_sum hp (xxzPoly_noReal n) (by norm_num),
      show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
      Nat.cast_one,one_mul,Nat.cast_ofNat,Real.cos_pi_div_two,potential_eq hp (xxzPoly_noReal n)]
    simp [rootAvg,mul_div_cancel₀]
  have hlog :
      (((polyC P).roots.map (fun z => ‖z/2‖)).map Real.log).sum =
      ((polyC P).roots.map (fun z => Real.log ‖z‖)).sum - P.natDegree * Real.log 2 := by
    rw [Multiset.map_map]
    have he : ((polyC P).roots.map (Real.log ∘ fun z => ‖z/2‖)) =
        (polyC P).roots.map (fun z => Real.log ‖z‖ - Real.log 2) := by
      refine Multiset.map_congr rfl fun z h => ?_
      rw [Function.comp_apply,norm_div,Complex.norm_ofNat,Real.log_div
        (norm_ne_zero_iff.mpr (hz _ h)) (by norm_num)]
    rw [he,Multiset.sum_map_sub,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,
      card_roots_polyC]
  unfold geometricMean
  rw [Real.rpow_def_of_pos (Multiset.prod_pos hpos), Real.log_multiset_prod (fun x hx =>
    (hpos x hx).ne'), hlog, ha, ←div_eq_mul_one_div,sub_div,mul_div_cancel_left₀ _ hM,
    Real.exp_sub,Real.exp_log (by norm_num),div_eq_mul_inv,one_div,mul_comm]

theorem TestProducts.geometricMean_tendsto (h : TestProducts) (hl : LeadingBound) :
    Tendsto geometricMean atTop (𝓝 (1/2)) := by
  have he := (h.angle_two hl).rexp.const_mul (1/2:ℝ)
  rw [Real.exp_zero,mul_one] at he
  exact he.congr' ((eventually_ge_atTop 2).mono fun n hn => (geometricMean_eq _ hn).symm)

end XXZ.Step60.Free

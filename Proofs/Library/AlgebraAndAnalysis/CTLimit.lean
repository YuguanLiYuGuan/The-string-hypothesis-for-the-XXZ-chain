import XXZ.Paper93BCTTest
import XXZ.PhaseThreeFreeSpecializes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform averaging in Lemma 5.4

An enumeration of the lines by their groups identifies each pair of
polynomials with the corresponding lists of roots. The estimate at
the group level is uniform, so summing over the groups does not
introduce their number into the normalized estimate.
-/

noncomputable section
open Finset Polynomial Lagrange Filter MeasureTheory
open scoped Topology
namespace XXZ.Paper93B.CT

variable {ι κ Γ Ω : Type} [Fintype ι] [Fintype κ]

def polynomialChi (f P : ℂ[X]) (z : ℂ) :=
  ((derivative f).eval z / f.eval z - z⁻¹) / 2 - (derivative P).eval z / P.eval z

/-- Agreement with the logarithmic derivative in the paper, including
    its derivative at every point away from the two lists of roots. -/
theorem Lambda_eq (l : ι → ℂ) (b : κ → ℂ) {z : ℂ}
    (hf : (nodal univ l).eval z ≠ 0) (hp : (nodal univ b).eval z ≠ 0) :
    let u := polynomialChi (nodal univ l) (nodal univ b)
    Lambda l b z = u z ^ 2 - deriv u z := by
  classical
  let u := polynomialChi (nodal univ l) (nodal univ b)
  have h : u =ᶠ[𝓝 z] chi l b := by
    filter_upwards [(nodal univ l).continuous.continuousAt.eventually_ne hf,
      (nodal univ b).continuous.continuousAt.eventually_ne hp] with w hw hb
    unfold u polynomialChi chi transform
    rw [XXZ.Step60.Free.nodal_log hw,XXZ.Step60.Free.nodal_log hb]
  change _ = u z ^ 2 - deriv u z
  rw [h.eq_of_nhds,h.deriv_eq,Lambda]

/-- The pairing of the normalized zero counting measures, with multiplicities. -/
def testRoots (n : ℕ) (φ : ℂ → ℂ) (f P : ℂ[X]) :=
  ((P.roots.map φ).sum - (f.roots.map φ).sum / 2) / (n:ℂ)

theorem nodal_sum (a : ι → ℂ) (φ : ℂ → ℂ) :
    ((nodal univ a).roots.map φ).sum = ∑ i, φ (a i) := by
  have h : (nodal univ a).roots = univ.val.map a := by
    rw [nodal_eq, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (univ.val.map a)
  rw [h,Multiset.map_map,Finset.sum_eq_multiset_sum]
  rfl

theorem testRoots_nodal (n : ℕ) (φ : ℂ → ℂ) (l : ι → ℂ) (b : κ → ℂ) :
    testRoots n φ (nodal univ l) (nodal univ b) = pairing n φ l b := by
  rw [testRoots,nodal_sum,nodal_sum,pairing_eq]

/-- The finite data used in the conditional expectation. The indexing
    equivalence records the weight of a group when sampling uniformly. -/
structure Groups (n : ℕ) (Γ Ω : Type) (f P : Ω → ℂ[X]) where
  k : Γ → ℕ
  bound : ∀ g, k g ≤ n
  l : (g : Γ) → Fin (2*k g) → ℂ
  b : (g : Γ) → Fin ((k g).centralBinom) → Fin (k g) → ℂ
  index : (Σ g, Fin ((k g).centralBinom)) ≃ Ω
  nodes : ∀ g w, f (index ⟨g,w⟩) = nodal univ (l g)
  roots : ∀ g w, P (index ⟨g,w⟩) = nodal univ (b g w)

variable {n : ℕ} {φ : ℂ → ℂ} {C M : ℝ} {f P : Ω → ℂ[X]}

def mean [Fintype Ω] (n : ℕ) (φ : ℂ → ℂ) (f P : Ω → ℂ[X]) :=
  (∑ w, ‖testRoots n φ (f w) (P w)‖) / (Fintype.card Ω:ℝ)

theorem mean_nonneg [Fintype Ω] : 0 ≤ mean n φ f P :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem mean_le [Fintype Γ] [Fintype Ω] [Nonempty Ω]
    (d : Groups n Γ Ω f P) (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ)
    (hm : 0 ≤ M) (hM : ∀ z, ‖dbar φ z‖ ≤ M) (hC : 0 ≤ C)
    (ht : ∀ g, TraceBound (d.l g) (d.b g) C) (hn : 0 < n) :
    mean n φ f P ≤ cost φ C M * (n:ℝ) ^ (-(1/3:ℝ)) := by
  have hΩ : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,div_le_iff₀ hΩ,mul_comm _ (Fintype.card Ω:ℝ),
    ← Equiv.sum_comp d.index (fun w => ‖testRoots n φ (f w) (P w)‖),
    Fintype.sum_sigma,← Fintype.card_congr d.index,Fintype.card_sigma,Nat.cast_sum,
    Finset.sum_mul]
  apply sum_le_sum
  intro g _
  simp only [d.nodes,d.roots,testRoots_nodal]
  exact sum_pairing hc hd hm hM (d.l g) (d.b g) (by simp) hC (ht g) hn (by
    simpa using d.bound g)

/-- The conclusion of Lemma 5.4 for any supplied family of groups and
    polynomial lines satisfying the trace estimate. -/
theorem cauchy {I L : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, Fintype (L r)]
    [∀ r, Nonempty (L r)] {N : ℕ → ℕ} {F Q : (r : ℕ) → L r → ℂ[X]}
    (d : ∀ r, Groups (N r) (I r) (L r) (F r) (Q r))
    (hN : Tendsto N atTop atTop) (hC : 0 ≤ C)
    (ht : ∀ r g, TraceBound ((d r).l g) ((d r).b g) C)
    (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ) :
    Tendsto (fun r => mean (N r) φ (F r) (Q r)) atTop (𝓝 0) := by
  obtain ⟨M,hm,hM⟩ := dbar_bounded hc hd
  have h : Tendsto (fun r => cost φ C M * (N r:ℝ) ^ (-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
        (tendsto_natCast_atTop_atTop.comp hN)).const_mul (cost φ C M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => mean_nonneg) ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with r hr
  exact mean_le (d r) hc hd hm hM hC (ht r) hr

end XXZ.Paper93B.CT
end

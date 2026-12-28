import XXZ.FcWronskianDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! The roots of a monic site polynomial, counted with multiplicities.
We only need continuity of a numbering of the roots at the polynomial
s^(2n), where every root is zero. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open FcWronskian

/-- Away from the disk of radius ε, each step of Horner evaluation keeps
at least half of the factor ε when the input coefficients are small. -/
private theorem input_lower (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : Fin n → ℂ in 𝓝 0, ∀ z : ℂ, ε ≤ ‖z‖ →
      (ε/2)^n ≤ ‖(input n 1 u).eval z‖ := by
  induction n with
  | zero => simp [input]
  | succ n ih =>
    have ht : Tendsto (fun u : Fin (n+1) → ℂ => fun i : Fin n => u i.succ) (𝓝 0) (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i => (continuous_apply i.succ).tendsto _
    have hc : Tendsto (fun u : Fin (n+1) → ℂ => ‖u 0‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_apply (0 : Fin (n+1))).norm.tendsto (0 : Fin (n+1) → ℂ))
    have he := half_pos hε
    filter_upwards [ht.eventually ih, hc.eventually (gt_mem_nhds (pow_pos he (n+1)))]
      with u hu h0
    intro z hz
    let b := (input n 1 (fun i => u i.succ)).eval z
    have hb : (ε/2)^n ≤ ‖b‖ := hu z hz
    have hh : ‖z*b‖ - ‖u 0‖ ≤ ‖z*b + u 0‖ := by
      simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (z*b) (-(u 0))
    rw [norm_mul] at hh
    rw [input, eval_add, eval_mul, eval_X, eval_C]
    apply le_trans _ hh
    have hk := mul_le_mul hz hb (pow_pos he n).le (norm_nonneg z)
    change ‖u 0‖ < (ε/2)^(n+1) at h0
    rw [pow_succ] at h0 ⊢
    linarith

/-- Monic polynomial with the 2n free site coefficients in the order
used for the output of (F). -/
def fcSitePolynomial (n : ℕ) (y : Index n → ℂ) : ℂ[X] :=
  input (n+n) 1 (y ∘ finSumFinEquiv.symm)

theorem fcSitePolynomial_leading (n : ℕ) (y : Index n → ℂ) :
    (fcSitePolynomial n y).Monic ∧ (fcSitePolynomial n y).natDegree = 2*n := by
  have hd : (fcSitePolynomial n y).natDegree ≤ n+n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => input_high (n+n) 1 _ i hi)
  have hc : (fcSitePolynomial n y).coeff (n+n) = 1 := input_top (n+n) 1 _
  rw [two_mul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hc, hd.antisymm (le_of_not_gt
    fun h => one_ne_zero (hc.symm.trans (coeff_eq_zero_of_natDegree_lt h)))⟩

private theorem number_roots {d : ℕ} (m : Multiset ℂ) (h : m.card = d) :
    ∃ v : Fin d → ℂ, Finset.univ.val.map v = m := by
  subst d
  induction m using Quotient.inductionOn with
  | _ l =>
    change ∃ v : Fin l.length → ℂ, Finset.univ.val.map v = (l : Multiset ℂ)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

private theorem root_count (n : ℕ) (y : Index n → ℂ) :
    (fcSitePolynomial n y).roots.card = 2*n :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (fcSitePolynomial_leading n y).2

/-- Numbering repeated roots separately, with no prescribed order. -/
def fcSiteRoots (n : ℕ) (y : Index n → ℂ) : Fin (2*n) → ℂ :=
  Classical.choose (number_roots _ (root_count n y))

theorem fcSiteRoots_map (n : ℕ) (y : Index n → ℂ) :
    Finset.univ.val.map (fcSiteRoots n y) = (fcSitePolynomial n y).roots :=
  Classical.choose_spec (number_roots _ (root_count n y))

theorem fcSiteRoots_prod (n : ℕ) (y : Index n → ℂ) :
    (∏ i, (X - C (fcSiteRoots n y i))) = fcSitePolynomial n y := by
  have h := (IsAlgClosed.splits _).eq_prod_roots_of_monic (fcSitePolynomial_leading n y).1
  rw [← fcSiteRoots_map] at h
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using h.symm

theorem fcSiteRoots_isRoot (n : ℕ) (y : Index n → ℂ) (j : Fin (2*n)) :
    (fcSitePolynomial n y).IsRoot (fcSiteRoots n y j) := by
  rw [← mem_roots (fcSitePolynomial_leading n y).1.ne_zero, ← fcSiteRoots_map]
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_def.mp (Finset.mem_univ j), rfl⟩

theorem fcSiteRoots_tendsto (n : ℕ) :
    Tendsto (fcSiteRoots n) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun y : Index n → ℂ => y ∘ finSumFinEquiv.symm) (𝓝 0)
      (𝓝 (0 : Fin (n+n) → ℂ)) :=
    tendsto_pi_nhds.mpr fun i => (continuous_apply (finSumFinEquiv.symm i)).tendsto _
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (input_lower _ hε)] with y hy
  rw [Pi.zero_apply, dist_zero_right]
  by_contra! he
  have hb : (ε/2)^(n+n) ≤ ‖(fcSitePolynomial n y).eval (fcSiteRoots n y i)‖ :=
    hy _ he
  rw [(fcSiteRoots_isRoot n y i).eq_zero, norm_zero] at hb
  exact (pow_pos (half_pos hε) _).not_ge hb

end XXZ.Step37

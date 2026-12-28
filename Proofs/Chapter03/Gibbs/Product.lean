import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Section 3, Lemma 3.1. Propagate a one-cut estimate from one length
to all lengths. Only finitely many lengths need continuity. The limit
for the averaged replacement of a fixed interval is taken first.

Uses mathlib4 v4.36.0 (Apache 2.0), Analysis/SpecificLimits/Basic.lean
and Analysis/SpecialFunctions/Log/Basic.lean.
-/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.AnnalsGibbs.Product
variable {a : ℕ → ℝ} {B C : ℝ} {d : ℕ}

/-- Choose a block with contraction coefficient at most exp (-1).
The discarded final block costs at most exp 1. -/
theorem decay_of_block (ha : ∀ n, 0 ≤ a n) (hd : 0 < d)
    (hstep : ∀ n, a (n+d) ≤ a n * exp (-1))
    (hb : ∀ n < d, a n ≤ B) :
    ∀ n : ℕ, a n ≤ B * exp 1 * exp (-(1 / (d:ℝ))*n) := by
  have hB := (ha 0).trans (hb 0 hd)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < d
    · refine (hb n hn).trans ?_
      rw [mul_assoc, ← exp_add]
      apply le_mul_of_one_le_right hB
      rw [Real.one_le_exp_iff, neg_mul, one_div, inv_mul_eq_div]
      have : (n:ℝ) / d < 1 := (div_lt_one hd').mpr (by exact_mod_cast hn)
      linarith
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    refine (hstep k).trans ((mul_le_mul_of_nonneg_right (ih k (by omega))
      (exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← exp_add, Nat.cast_add]
    congr 2
    field_simp
    ring

theorem block_of_cut (ha : ∀ n, 0 ≤ a n)
    (hcut : ∀ n d, a (n+d) ≤ C * a n * a d)
    (hd : C * a d ≤ exp (-1)) : ∀ n, a (n+d) ≤ a n * exp (-1) := by
  intro n
  refine (hcut n d).trans ?_
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (ha n)

/-- For a parameter family the local rate depends on only one
successful cut at the reference point. -/
theorem local_decay_of_cut {T : Type*} [TopologicalSpace T] {s : T}
    {f : T → ℕ → ℝ} {K : T → ℝ}
    (ha : ∀ t n, 0 ≤ f t n)
    (hcut : ∀ t n d, f t (n+d) ≤ K t * f t n * f t d)
    (ht : Tendsto (f s) atTop (𝓝 0))
    (hf : ∀ n, ContinuousAt (fun t => f t n) s) (hk : ContinuousAt K s) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, ∀ n : ℕ, f t n ≤ B * exp (-γ*n) := by
  have hz : Tendsto (fun d => K s * f s d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (K s)
  obtain ⟨d, hd, hsmall⟩ := ((eventually_gt_atTop 0).and
    (hz.eventually (gt_mem_nhds (exp_pos (-1))))).exists
  let A := (∑ n ∈ range d, f s n) + 1
  have hA : 0 < A :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun n _ => ha s n) one_pos
  have hv : ∀ᶠ t in 𝓝 s, K t * f t d ≤ exp (-1) :=
    (hk.mul (hf d)).eventually (ge_mem_nhds hsmall)
  have hb : ∀ᶠ t in 𝓝 s, ∀ n ∈ range d, f t n ≤ A := by
    apply (eventually_all_finset (range d)).mpr
    intro n hn
    have hl : f s n < A := lt_add_of_le_of_pos
      (single_le_sum (f:=f s) (fun k _ => ha s k) hn) one_pos
    exact (hf n).eventually (ge_mem_nhds hl)
  refine ⟨A * exp 1, 1/(d:ℝ), by positivity, by positivity, ?_⟩
  filter_upwards [hv,hb] with t hv' hb'
  exact decay_of_block (ha t) hd (block_of_cut (ha t) (hcut t) hv')
    (fun n hn => hb' n (mem_range.mpr hn))

theorem decay_of_cut (ha : ∀ n, 0 ≤ a n) (_hc : 0 < C)
    (hcut : ∀ n d, a (n+d) ≤ C * a n * a d)
    (ht : Tendsto a atTop (𝓝 0)) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n : ℕ, a n ≤ B * exp (-γ*n) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := local_decay_of_cut (s:=()) (f:=fun _ => a)
    (K:=fun _ => C) (fun _ => ha) (fun _ => hcut) ht (fun _ => continuousAt_const)
    continuousAt_const
  exact ⟨B,γ,hB,hγ,h.self_of_nhds⟩

/-- A fixed interval is replaced before its length is sent to infinity.
Here a is the maximum of the free-end norms, so replacement controls its square. -/
theorem tendsto_of_replacement {b : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0))
    (hrep : ∀ d, 0 < d → ∀ᶠ n in atTop, a n ^ 2 ≤ e d n + b d) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hsmall⟩ := ((eventually_gt_atTop 0).and
    (hb.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity)))).exists
  filter_upwards [hrep d hd, (he d hd).eventually
    (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity))] with n hn hen
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ha n)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

#print axioms decay_of_block
#print axioms block_of_cut
#print axioms local_decay_of_cut
#print axioms decay_of_cut
#print axioms tendsto_of_replacement
end XXZ.AnnalsGibbs.Product
end

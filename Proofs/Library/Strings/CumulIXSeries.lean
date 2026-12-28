import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-! Recover the Taylor series of a pointwise limit. For each order the
finite derivative is eventually constant. The additional input is a
geometric Taylor remainder, uniform in the length. It is a finite-volume
statement and makes no assertion about the limit or its derivatives. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}

def series (a : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (a k / k.factorial)

theorem series_coeff (a : ℕ → ℂ) (k : ℕ) :
    (series a).coeff k = a k / k.factorial := by
  simp [FormalMultilinearSeries.coeff,series]

def polynomial (a : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ k ∈ range N, x^k • (a k / k.factorial)

def values (f : ℝ → ℂ) (k : ℕ) := iteratedDeriv k f 0

/-- This version only asks for a geometric bound on Taylor tails. A
fixed number of initial lengths and initial degrees may be omitted. -/
def Tail (F : ℕ → ℝ → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (0:ℝ), ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ‖F L x - polynomial (values (F L)) N x‖ ≤ C * q^N

theorem hasSum_of_tail {c : ℕ → ℂ} {s : ℂ} {C q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ N in atTop, ‖s - ∑ k ∈ range N, c k‖ ≤ C * q^N) :
    HasSum c s := by
  let E (N : ℕ) := s - ∑ k ∈ range N, c k
  have he : Summable E := Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hq hq').mul_left C) h
  have hs : Summable (fun k => E (k+1)) := (summable_nat_add_iff 1).mpr he
  have hc : Summable c := by
    refine (he.sub hs).congr ?_
    intro k
    simp only [E,sum_range_succ]
    abel
  have ht : Tendsto (fun N => ∑ k ∈ range N, c k) atTop (𝓝 s) := by
    have e := he.tendsto_atTop_zero.const_sub s
    simpa [E] using e
  exact (tendsto_nhds_unique hc.hasSum.tendsto_sum_nat ht) ▸ hc.hasSum

variable {F : ℕ → ℝ → ℂ} {p : ℝ → ℂ} {a : ℕ → ℂ}

theorem finite_polynomial (h : ∀ k, ∀ᶠ L in atTop, values (F L) k = a k) (N : ℕ) :
    ∀ᶠ L in atTop, polynomial (values (F L)) N = polynomial a N := by
  have hh : ∀ᶠ L in atTop, ∀ k ∈ range N, values (F L) k = a k :=
    (eventually_all_finset (range N)).mpr fun k _ => h k
  filter_upwards [hh] with L hL
  funext x
  unfold polynomial
  exact sum_congr rfl fun k hk => by rw [hL k hk]

theorem series_of_limit (h : ∀ k, ∀ᶠ L in atTop, values (F L) k = a k)
    (ht : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (p x))) (he : Tail F) :
    HasFPowerSeriesAt p (series a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [he] with x hx
  obtain ⟨C,q,hq,hq',hh⟩ := hx
  simp only [zero_add,series_coeff]
  apply hasSum_of_tail (C:=C) hq hq'
  filter_upwards [hh] with N hN
  change ‖p x - polynomial a N x‖ ≤ _
  apply le_of_tendsto ((ht x).sub_const (polynomial a N x)).norm
  filter_upwards [hN,finite_polynomial h N] with L hl hL
  rwa [hL] at hl

theorem derivative_of_series (hp : HasFPowerSeriesAt p (series a) 0) (k : ℕ) :
    iteratedDeriv k p 0 = a k := by
  obtain ⟨r,hr⟩ := hp
  have h := hr.factorial_smul 1 k
  rw [←iteratedDeriv_eq_iteratedFDeriv] at h
  have hc : (series a) k (fun _ => 1) = a k / k.factorial := series_coeff a k
  rw [hc,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)] at h
  exact h.symm

theorem identify (h : ∀ k, ∀ᶠ L in atTop, values (F L) k = a k)
    (ht : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (p x))) (he : Tail F) :
    AnalyticAt ℝ p 0 ∧ ∀ k, iteratedDeriv k p 0 = a k :=
  ⟨⟨_,series_of_limit h ht he⟩,derivative_of_series (series_of_limit h ht he)⟩

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.series_coeff
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.hasSum_of_tail
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.finite_polynomial
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.series_of_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.derivative_of_series
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.identify
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end

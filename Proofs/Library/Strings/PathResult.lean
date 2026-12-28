import StringsIX.PathScalar
import StringsIX.PathXi

/-! Section 5.1 for actual canonical Gibbs measures. A single
exceptional set works for all path parameters, lengths and shifts.
The remaining input is the left part of the logarithmic limit,
its continuity and its value at the initial point of the path. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 490000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {ν : Measure (AddCircle (2*Real.pi))} [ν.IsAddHaarMeasure]
  {J : ℕ → T → Point → ℝ}

namespace Family
variable (f : Family T ι)

structure Results (J : ℕ → T → Point → ℝ) (z : Point) : Prop where
  small : f.Xi z
  along : ∀ t D, f.Along t D (normalized J D t) z
  around : ∀ n k : ℕ, 2 ≤ n → (n:ℝ)*f.e.α = k*Real.pi →
    ∀ t D, f.Around t n D (normalized J D t) z

variable {f} {S : Sigma ι → ℂ → ℕ → ℂ}

theorem Represents.results (hS : f.Represents S) (hs : f.Strips)
    (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z) (hr : ∀ᵐ z ∂μ.prod ν, f.LeftLimit S J z) :
    ∀ᵐ z ∂μ.prod ν, f.Results J z := by
  have hj := hS.single hs hq hr
  have hh (n : ℤ) : MeasurePreserving (slide f.e.α n) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod
      (measurePreserving_add_right ν (n • ((2*f.e.α:ℝ) : AddCircle (2*Real.pi))))
  have ha : ∀ᵐ z ∂μ.prod ν, ∀ n : ℤ, f.Single (normalized J) (slide f.e.α n z) :=
    ae_all_iff.mpr fun n => (hh n).quasiMeasurePreserving.ae hj
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hn,ha,hs.all hq,periodic_heights μ ν f.e.α] with z hz h hp he
  have hf := hs.move.forward hz h
  exact ⟨(hf f.start 1).xi hz hp.1 he,
    fun t D => f.along_of_inversion hp.1 (hf t D),
    fun n k hN hk t D => f.around_of_inversion hp.1 (hp.2 n k hN hk) (hf t D)⟩

variable [IsProbabilityMeasure ν]

/-- Equation (diff), integrated against the product of area and
sampling law on the set where the observation segment is strict. -/
theorem difference (ha : f.e.α ∈ Set.Ioo (0:ℝ) Real.pi)
    (hp : ∀ᵐ z ∂μ.prod ν, f.Results J z)
    {t : T} {D : ℕ} (hm : Measurable (J D t)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫ z, Prob.event_probability (f.w t)
      (discrepancy (test f.e.α D) D (f.Q t) f.scale (normalized J D t) ε) L z ∂μ.prod ν)
        atTop (𝓝 0) := by
  have hI : Measurable (normalized J D t) := by
    unfold normalized
    by_cases h : D = 1
    · simp only [ite_eq_left h]
      exact measurable_const
    simpa only [ite_eq_right h] using hm
  by_cases h : Irrational (f.e.α / Real.pi)
  · exact f.irrational_difference h hI (hp.mono fun _ hz => hz.along t D) hε
  obtain ⟨r,hr⟩ := exists_rat_of_not_irrational h
  have he : f.e.α = r * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hr
  have hlo : 0 < r := by
    have hh : (0:ℝ) < r := by rw [← hr]; exact div_pos ha.1 Real.pi_pos
    exact_mod_cast hh
  have hhi : r < 1 := by
    have hh : (r:ℝ) < 1 := by rw [← hr]; exact (div_lt_one Real.pi_pos).mpr ha.2
    exact_mod_cast hh
  have hd : 2 ≤ r.den := by
    by_contra! hden
    have ho := Rat.intCast_num_of_den_eq_one (q:=r) (by have := r.pos; omega)
    have hn : 0 < r.num := Rat.num_pos.mpr hlo
    have hl : (r.num:ℚ) < 1 := by rw [ho]; exact hhi
    have : r.num < 1 := by exact_mod_cast hl
    omega
  have hperiod : (r.den:ℝ)*f.e.α = r.num.natAbs*Real.pi := by
    have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hlo.le
    rw [he,Rat.cast_def,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast r.pos.ne'),
      Nat.cast_natAbs,abs_of_nonneg hn]
  exact f.rational_difference hlo.le he hI
    (hp.mono fun _ hz => hz.around r.den r.num.natAbs hd hperiod t D) hε

#print axioms XXZ.StringsIX.Segment.Plane.Family.Represents.results
#print axioms XXZ.StringsIX.Segment.Plane.Family.difference
end Family

namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}

theorem open_results (h : g.Open e) (ha : 0 ≤ e.α)
    (hr : ∀ᵐ z ∂μ.prod ν, (g.openSystem d t₀ e).LeftLimit (g.openValue e) J z) :
    ∀ᵐ z ∂μ.prod ν, (g.openSystem d t₀ e).Results J z :=
  (g.open_represents d t₀ h).results (g.open_strips d t₀ h ha)
    (g.open_regular d t₀ h) hr

theorem periodic_results (h : g.Periodic a φ)
    (hr : ∀ᵐ z ∂μ.prod ν, (g.periodicSystem d t₀ a φ).LeftLimit (g.periodicValue a φ) J z) :
    ∀ᵐ z ∂μ.prod ν, (g.periodicSystem d t₀ a φ).Results J z :=
  (g.periodic_represents d t₀ h).results (g.periodic_strips d t₀ h)
    (g.periodic_regular d t₀ h) hr

#print axioms XXZ.StringsIX.Segment.Plane.Table.open_results
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_results
end Table
end XXZ.StringsIX.Segment.Plane
end

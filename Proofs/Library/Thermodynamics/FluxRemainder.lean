import XXZ.PhaseFourFluxExact
import XXZ.PhaseFourSmoothChord
import XXZ.PhaseFourDetGramSeparation

/-! Bounds independent of the gap between adjacent members. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}
namespace Window

open Smooth Filter
open scoped Topology
variable {l M : ℝ}

def remBound (l M : ℝ) :=
  |log ((l/2)^2)| + |log ((Real.exp M)^2)| + |log (l/8)| + |log (Real.exp (2*M))|

theorem rem_nonneg (l M : ℝ) : 0 ≤ remBound l M := by
  unfold remBound
  positivity

theorem log_between {x d u : ℝ} (hd : 0 < d) (h : d ≤ x) (h' : x ≤ u) :
    |log x| ≤ |log d| + |log u| := by
  have h₁ := Real.log_le_log hd h
  have h₂ := Real.log_le_log (hd.trans_le h) h'
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log d),abs_nonneg (log u)],
    by linarith [le_abs_self (log u),abs_nonneg (log d)]⟩

theorem boundary_rem {y : ℂ} (hl : 0 < l) (hy : l ≤ y.re) (hu : y.re ≤ M) :
    1+base y ≠ 0 ∧ |log ‖1+base y‖| ≤ remBound l M := by
  have hc := (hyperbolic (hl.le.trans hy)).2.2
  have he : l/2 ≤ ‖Complex.cosh y‖ := by linarith [hc.1,Real.add_one_le_exp y.re]
  rw [show 1+base y = Complex.cosh y^2 by rw [base,Complex.cosh_sq,add_comm]]
  have hp := (half_pos hl).trans_le he
  refine ⟨pow_ne_zero _ (norm_pos_iff.mp hp),?_⟩
  rw [norm_pow]
  have hb := hc.2.trans (exp_le_exp.mpr hu)
  apply (log_between (by positivity : 0 < (l/2)^2)
    (pow_le_pow_left₀ (by positivity) he 2) (pow_le_pow_left₀ hp.le hb 2)).trans
  unfold remBound
  linarith [abs_nonneg (log (l/8)),abs_nonneg (log (exp (2*M)))]

theorem sinc_rem : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → 1/4 ≤ ‖sincH z‖ ∧ ‖sincH z‖ ≤ 1 := by
  have ht : Tendsto (fun z => ‖sincH z‖) (𝓝 0) (𝓝 (1/2:ℝ)) := by
    simpa only [sincH_zero,norm_div,norm_one,Complex.norm_ofNat] using
      (sincH_analytic 0).continuousAt.tendsto.norm
  have hh := (ht.eventually_const_lt (by norm_num : (1/4:ℝ) < 1/2)).and
    (ht.eventually_lt_const (by norm_num : (1/2:ℝ) < 1))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hh
  exact ⟨δ,hδ,fun z hz => by
    obtain ⟨u,v⟩ := h (y:=z) (by simpa using hz)
    exact ⟨u.le,v.le⟩⟩

theorem adj_quotient {u v γ : ℂ} (hl : 0 < l)
    (hd : l ≤ (u+v).re) (hu : (u+v).re ≤ 2*M)
    (h : γ = 2*(u-v) ∨ γ = -(2*(u-v))) (hγ : γ ≠ 0)
    (hs : 1/4 ≤ ‖sincH γ‖ ∧ ‖sincH γ‖ ≤ 1) :
    base v ≠ base u ∧ |log ‖(base v-base u)/γ‖| ≤ remBound l M := by
  have eq : base v-base u = Complex.sinh (v-u)*Complex.sinh (u+v) := by
    rw [base,base,Complex.sinh_sub,Complex.sinh_add]
    linear_combination (Complex.sinh u)^2 * Complex.cosh_sq v -
      (Complex.sinh v)^2 * Complex.cosh_sq u
  have h₁ : ‖Complex.sinh (v-u)‖=‖γ‖*‖sincH γ‖ := by
    rw [←norm_mul,sincH_identity]
    rcases h with h|h
    · rw [h,show 2*(u-v)/2=-(v-u) by ring,Complex.sinh_neg,norm_neg]
    rw [h,show -(2*(u-v))/2=v-u by ring]
  have he : ‖(base v-base u)/γ‖ = ‖sincH γ‖*‖Complex.sinh (u+v)‖ := by
    rw [eq,norm_div,norm_mul,h₁]
    field_simp
  have hh := hyperbolic (hl.le.trans hd)
  have h₀ : l/2 ≤ ‖Complex.sinh (u+v)‖ := by linarith [hh.1,Real.add_one_le_exp (u+v).re]
  have hx : l/8 ≤ ‖(base v-base u)/γ‖ := by
    rw [he,show l/8=1/4*(l/2) by ring]
    exact mul_le_mul hs.1 h₀ (by positivity) (norm_nonneg _)
  have hy : ‖(base v-base u)/γ‖ ≤ exp (2*M) := by
    rw [he]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hh.2.1.trans (exp_le_exp.mpr hu))
  have hp : 0 < l/8 := by positivity
  constructor
  · intro h₁
    have := hp.trans_le hx
    simp [h₁] at this
  apply (log_between hp hx hy).trans
  unfold remBound
  linarith [abs_nonneg (log ((l/2)^2)),abs_nonneg (log ((exp M)^2))]

end Window
end XXZ.Step70.Volume
end


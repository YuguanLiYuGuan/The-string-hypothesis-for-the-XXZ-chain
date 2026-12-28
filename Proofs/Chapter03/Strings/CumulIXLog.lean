import StringsIX.SpinImpReverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Logarithms preserve the mixed coefficients in square-zero variables
when the common constant lies in the slit plane.  Apply the derivative in
the largest index first, then the finite Leibniz rule to f'/f. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Jets
variable {i : Fin n} {S : Finset (Fin n)} {f g : Variables n → ℂ}

theorem insert_max (hi : ∀ j ∈ S, j < i) (f : Variables n → ℂ) :
    mixed direction (insert i S) f = mixed direction S (partialAt (direction i) f) := by
  induction S using Finset.induction_on_min with
  | empty =>
    rw [insert_min direction (by simp : ∀ j ∈ (∅:Finset (Fin n)), i < j),Jets.empty,Jets.empty]
  | insert a s ha ih =>
    have h : ∀ j ∈ insert i s, a < j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi _ (mem_insert_self _ _)
      exact ha _ hj
    rw [insert_comm,insert_min direction h,insert_min direction ha,
      ih (fun j hj => hi j (mem_insert_of_mem hj))]

theorem log_derivative (hf : AnalyticAt ℂ f 0) (h0 : f 0 ∈ slitPlane) (i : Fin n) :
    partialAt (direction i) (fun b => log (f b)) =ᶠ[𝓝 0]
      (fun b => (f b)⁻¹) * partialAt (direction i) f := by
  filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually
    (isOpen_slitPlane.eventually_mem h0)] with b hb hz
  simp only [partialAt,Pi.mul_apply,(hb.differentiableAt.hasFDerivAt.clog hz).fderiv,
    _root_.smul_apply,smul_eq_mul]

theorem value (h : Same f g) : f 0 = g 0 := by
  simpa only [Jets.empty] using h.equal ∅

theorem log_same (h : Same f g) (h0 : f 0 ∈ slitPlane) :
    Same (fun b => log (f b)) (fun b => log (g b)) := by
  have hg : g 0 ∈ slitPlane := (value h) ▸ h0
  have hn : f 0 ≠ 0 := slitPlane_ne_zero h0
  have hinv := h.inverse hn
  refine ⟨h.left.clog h0,h.right.clog hg,?_⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp only [Jets.empty,value h]
  | insert i S hi _ =>
    have hd : ∀ T : Finset (Fin n), T ⊆ S →
        mixed direction T (partialAt (direction i) f) 0 =
          mixed direction T (partialAt (direction i) g) 0 := by
      intro T hT
      have hh : ∀ j ∈ T, j < i := fun j hj => hi j (hT hj)
      rw [← insert_max hh,← insert_max hh,h.equal]
    rw [insert_max hi,insert_max hi,
      (Jets.congr direction (log_derivative h.left h0 i) S).self_of_nhds,
      (Jets.congr direction (log_derivative h.right hg i) S).self_of_nhds,
      Jets.mul direction hinv.left (partial_analytic h.left _),
      Jets.mul direction hinv.right (partial_analytic h.right _)]
    exact sum_congr rfl fun T _ => by rw [hinv.equal,hd _ sdiff_subset]

theorem log_rows {I : Type} [Fintype I] [DecidableEq I]
    {P : ℂ → Square I ℂ} {J : Square I ℂ} (h : FirstOrder P J) (z : I → ℂ)
    (h0 : partitionC J z 0 ∈ slitPlane) (S : Finset (Fin n)) :
    mixed direction S (fun b => log (rows z P b)) 0 =
      iteratedDeriv S.card (fun t : ℝ => log (partitionC J z t)) 0 := by
  have hh := h.same z n
  have hv := value hh
  simp only [Pi.zero_apply,sum_const_zero] at hv
  exact (jets_to_real ((partition_analytic J z).clog h0)
    (log_same hh (by simpa only [Pi.zero_apply,hv] using h0)) S).symm

theorem positive_slit {x : ℝ} (hx : 0 < x) : (x:ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by simpa using hx))

theorem log_power (hf : AnalyticAt ℂ f 0) {x : ℝ} (hx : 0 < x) (he : f 0 = x)
    (R : ℕ) :
    (fun b => log ((f b)^R)) =ᶠ[𝓝 0] fun b => (R:ℂ) * log (f b) := by
  have hz : f 0 ∈ slitPlane := by rw [he]; exact positive_slit hx
  let g (b : Variables n) := ((R:ℂ) * log (f b)).im
  have hc : ContinuousAt g 0 := Complex.continuous_im.continuousAt.comp
    (continuousAt_const.mul (hf.clog hz).continuousAt)
  have hg : g 0 = 0 := by simp [g,he,← Complex.ofReal_log hx.le]
  have hp : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (g 0) := by
    rw [hg]
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [hc hp,hf.continuousAt.eventually_ne (slitPlane_ne_zero hz)] with b hb hn
  have hh : log (exp ((R:ℂ) * log (f b))) = (R:ℂ) * log (f b) :=
    Complex.log_exp hb.1 hb.2.le
  rwa [Complex.exp_nat_mul,Complex.exp_log hn] at hh

theorem log_at_power (hf : AnalyticAt ℂ f 0) {x : ℝ} (hx : 0 < x) (he : f 0 = x)
    (h : Same g (fun b => f b^R)) (S : Finset (Fin n)) :
    mixed direction S (fun b => log (g b)) 0 =
      (R:ℂ) * mixed direction S (fun b => log (f b)) 0 := by
  have hz : g 0 ∈ slitPlane := by
    rw [value h,he,←Complex.ofReal_pow]
    exact positive_slit (pow_pos hx R)
  have h0 : f 0 ∈ slitPlane := by rw [he]; exact positive_slit hx
  rw [(log_same h hz).equal,
    (Jets.congr direction (log_power hf hx he R) S).self_of_nhds,
    jet_scale (hf.clog h0)]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.insert_max
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.log_derivative
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.value
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.log_same
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.log_rows
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.positive_slit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.log_power
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.log_at_power
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end

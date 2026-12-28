import Kernel

/-! Empty paths are atoms of mass one. The real kernels are nonnegative
even for negative b, and twisting changes only the phase. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

def base (n : Bool) : Triple := (empty, empty, n)
theorem legal_base (n : Bool) : legal (base n) := (atom n).ok

theorem mass_tail (n : Bool) : tailLaw {(empty,n)} = 1 := by
  rw [← singleton_prod_singleton, Measure.prod_prod, empty_mass, Measure.count_singleton, one_mul]

theorem mass_base (n : Bool) : siteLaw {base n} = 1 := by
  unfold base
  rw [← singleton_prod_singleton, Measure.prod_prod, empty_mass, mass_tail, one_mul]

theorem at_atom {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α}
    (hm : μ {a} = 1) {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) : p a := by
  by_contra hn
  have hf : μ {a} ≤ 0 := (measure_mono (singleton_subset_iff.mpr
    (show a ∈ {x | ¬ p x} from hn))).trans_eq (ae_iff.mp h)
  simp [hm] at hf

def rate (b Δ z : ℝ) (s t : Triple) : ℝ :=
  if legal s ∧ legal t then
    b ^ t.2.1.events.length * Real.exp ((if t.2.2 then z else 0) - b*Δ*interaction s t)
  else 0

theorem rate_nonneg (b Δ z : ℝ) (s t : Triple) : 0 ≤ rate b Δ z s t := by
  unfold rate
  split
  · exact mul_nonneg ((even_events t.2.1.balanced).pow_nonneg b) (Real.exp_pos _).le
  · exact le_rfl

theorem rate_pos {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ) {s t : Triple}
    (hs : legal s) (ht : legal t) : 0 < rate b Δ z s t := by
  rw [rate, ite_eq_left ⟨hs,ht⟩]
  exact mul_pos (positive_weight _ hb) (Real.exp_pos _)

theorem link_rate (b Δ z : ℝ) (s t : Triple) :
    link b Δ z s t = ↑(rate b Δ z s t) := by
  simp [rate,link,Complex.ofReal_exp, apply_ite Complex.ofReal]

theorem link_twisted (b Δ z θ : ℝ) (s t : Triple) :
    link b Δ (z + θ * Complex.I) s t =
      ↑(rate b Δ z s t) * (if t.2.2 then Complex.exp (θ * Complex.I) else 1) := by
  rw [← link_rate]
  by_cases hs : legal s ∧ legal t
  · simp only [link, ite_eq_left hs]
    split
    · rw [mul_assoc _ (Complex.exp _) _, ← Complex.exp_add]
      congr 2
      ring
    · simp
  · simp [link,hs]

theorem twist_norm (b Δ z θ : ℝ) (s t : Triple) :
    ‖link b Δ (z + θ * Complex.I) s t‖ = rate b Δ z s t := by
  rw [link_twisted, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rate_nonneg _ _ _ _ _)]
  split <;> simp

theorem base_link (b Δ z : ℝ) (n : Bool) :
    rate b Δ z (base n) (base n) = Real.exp (if n then z else 0) := by
  rw [rate, ite_eq_left ⟨legal_base n, legal_base n⟩]
  cases n <;> simp [interaction, base, empty]

theorem empty_to_empty (b Δ z : ℝ) (n m : Bool) :
    0 < rate b Δ z (base n) (base m) := by
  rw [rate, ite_eq_left ⟨legal_base n, legal_base m⟩]
  simp [base,empty,Real.exp_pos]

abbrev RSpace := Lp ℝ 2 siteLaw
def unitPath (n : Bool) : Triple → ℝ :=
  ({base n} : Set Triple).indicator (fun _ => 1)

theorem unitPath_mem (n : Bool) : MemLp (unitPath n) 2 siteLaw :=
  (memLp_const (1:ℝ)).indicator (measurableSet_singleton _)

def deltaPath (n : Bool) : RSpace := (unitPath_mem n).toLp (unitPath n)
theorem deltaPath_ae (n : Bool) : ⇑(deltaPath n) =ᵐ[siteLaw] unitPath n :=
  (unitPath_mem n).coeFn_toLp

theorem deltaPath_pos (n : Bool) : 0 ≤ deltaPath n := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [deltaPath_ae n] with s hs
  simp only [hs,unitPath,Pi.zero_apply,indicator]
  split <;> simp

theorem deltaPath_ne (n : Bool) : deltaPath n ≠ 0 := by
  intro h
  have he : ∀ᵐ s ∂siteLaw, unitPath n s = 0 := (deltaPath_ae n).symm.trans
    (by rw [h]; exact Lp.coeFn_zero _ _ _)
  have := at_atom (mass_base n) he
  simp [unitPath] at this

end XXZ.AnnalsGibbs.Original


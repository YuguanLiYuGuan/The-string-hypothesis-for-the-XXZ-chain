import XXZ.PhaseThreePrimitiveLimit
import Mathlib.LinearAlgebra.Trace

/-! The trace determinant of the realized matrices. Since the basis
need not be orthonormal, compute the trace as the trace of its matrix
in this basis. Compare the joint trace calculation of Step 37. -/

noncomputable section
open Polynomial Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ}

theorem gram_basis (B : Word n → Sq n ℂ) (v : Module.Basis (Word n) ℂ (Word n → ℂ))
    (V : Sq n ℂ) (he : ∀ a j, B a *ᵥ v j = V a j • v j) :
    traceGram B = V.det^2 := by
  have h : Matrix.of (fun a b => (B a * B b).trace) = V * V.transpose := by
    apply Matrix.ext
    intro a b
    rw [of_apply, ← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℂ v, trace,
      Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    rw [diag_apply,LinearMap.toMatrix_apply,Matrix.toLin'_apply,← mulVec_mulVec,
      he,mulVec_smul,he,smul_smul,map_smul]
    simp [mul_comm]
  rw [traceGram,h,det_mul,det_transpose,sq]

def table (f : Word n → Line n → ℂ) (p : Frame n) : Sq n ℂ :=
  Matrix.of (fun a b => f a (p.line b))

theorem test_table (f : Word n → Line n → ℂ) (hf : ∀ a, Realized (f a)) :
    ∃ (B : Family n) (D : ℤ[X]), Tests B ∧ D.trailingCoeff = 1 ∧
      ∀ p : Frame n, numericC p.q (traceGram B) =
        (numericC p.q D * (table f p).det)^2 := by
  choose B d hb hd he using hf
  refine ⟨B,∏ a, d a,tests_of_mem hb,?_,?_⟩
  · suffices ∀ s : Finset (Word n), (∏ i ∈ s, d i).trailingCoeff = 1 from this _
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, ← pow_zero (X : ℤ[X]),trailingCoeff_X_pow]
    | @insert i s hi ih => rw [prod_insert hi,trailingCoeff_mul,hd,ih,mul_one]
  intro p
  let V := Matrix.of (fun a b => numericC p.q (d a) * table f p a b)
  have hV : ∀ a j, specializeC p.q (B a) *ᵥ p.basis j = V a j • p.basis j := by
    intro a j
    have hx := he a (p.line j)
    rw [p.q_eq,p.v_eq] at hx
    exact hx
  have hdet : V.det = (∏ a, numericC p.q (d a)) * (table f p).det :=
    det_mul_column (fun a => numericC p.q (d a)) (table f p)
  rw [← traceGram_map, map_prod,← hdet]
  exact gram_basis _ p.basis V hV

private theorem prod_weight (W : Word n → ℤ) (p : Frame n) (s : Finset (Word n)) :
    ∏ i ∈ s, p.q ^ (W i) = p.q ^ (∑ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,zpow_zero]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ p.q_ne]

theorem WeightedLimit.det {p : ℕ → Frame n} {W : Word n → ℤ}
    {f : Word n → Line n → ℂ} {V : Sq n ℂ} (h : WeightedLimit p W f V) :
    Tendsto (fun i => (p i).q ^ (∑ j, W j) * (table f (p i)).det) atTop (𝓝 V.det) := by
  let M := fun i => Matrix.of fun a b => (p i).q ^ W b * table f (p i) a b
  have ht : Tendsto M atTop (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    simpa only [M,table,of_apply,Frame.q_eq] using h a b
  apply ((continuous_id.matrix_det : Continuous (Matrix.det : Sq n ℂ → ℂ)).continuousAt.tendsto.comp
    ht).congr'
  filter_upwards with i
  exact (det_mul_row (fun b => (p i).q ^ W b) (table f (p i))).trans (by rw [prod_weight])

end XXZ.Step61.Fixed.Comparison

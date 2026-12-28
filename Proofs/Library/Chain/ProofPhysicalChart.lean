import ProofLimitProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Order.Interval.Set.Infinite

/-! 02_spectrum.tex:235–237. Real product charts for the Zariski open set.
Multiplicative arcs give q, twists and exponentiated real site shifts.
Affine segments give boundary ratios. The centre and the multipliers may
depend on the approximation index. -/
noncomputable section
open Set MvPolynomial Complex Filter
open scoped Topology Real
namespace XXZ.Annals55.RegularLimit

inductive Chart where
  | mulArc (z a : ℂ) (hz : z ≠ 0) (ha : a ≠ 0)
  | line (z a : ℂ) (ha : a ≠ 0)

def Chart.param : Chart → ℝ → ℂ
  | .mulArc z a _ _, x => z * Complex.exp (a*x)
  | .line z a _, x => z + a*x

theorem Chart.arbitrarily_small (C : Chart) {ε : ℝ} (hε : 0 < ε) :
    (C.param '' Ioo (-ε) ε).Infinite := by
  cases C with
  | line z a ha =>
    apply (Ioo_infinite (show -ε < ε by linarith)).image
    intro x _ y _ he
    simp only [param, add_right_inj, mul_right_inj' ha, Complex.ofReal_inj] at he
    exact he
  | mulArc z a hz ha =>
    have hc : Continuous (fun x : ℝ => (a*x).im) := by fun_prop
    have he := hc.continuousAt (x := 0) |>.preimage_mem_nhds
      (Ioo_mem_nhds (by simp [Real.pi_pos] : -π < (a * ((0:ℝ):ℂ)).im)
        (by simp [Real.pi_pos] : (a * ((0:ℝ):ℂ)).im < π))
    obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) he)
    apply Infinite.mono (image_mono (show Ioo l r ⊆ Ioo (-ε) ε from fun _ hx => (hsub hx).1))
    apply (Ioo_infinite (hl.trans hr)).image
    intro x hx y hy hf
    have h1 : -π < (a*x).im ∧ (a*x).im < π := (hsub hx).2
    have h2 : -π < (a*y).im ∧ (a*y).im < π := (hsub hy).2
    apply ofReal_injective
    apply mul_left_cancel₀ ha
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi h1.1 h1.2.le h2.1 h2.2.le (mul_left_cancel₀ hz hf)

variable {σ τ : Type} [Fintype σ] [Fintype τ]

theorem real_perturbation (P D : Finset (MvPolynomial (σ ⊕ τ) ℂ))
    {U : Set (σ → ℂ)} (ho : IsOpen U) (hu : U.Nonempty)
    (hs : ∀ y ∈ U, HasSolutions P D y)
    (C : σ → Chart) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : σ → ℝ, (∀ i, |x i| < ε) ∧ HasSolutions P D (fun i => (C i).param (x i)) := by
  obtain ⟨p,hp,_,hx⟩ := generic P D ho hu hs
  obtain ⟨y,hs',hy⟩ := avoid_on_product p hp (fun i => (C i).param '' Ioo (-ε) ε)
    (fun i => (C i).arbitrarily_small hε)
  choose x h1 h2 using hs'
  exact ⟨x,fun i => abs_lt.mpr (h1 i), by rw [funext h2]; exact hx y hy⟩

#print axioms Chart.arbitrarily_small
#print axioms real_perturbation
end XXZ.Annals55.RegularLimit
end

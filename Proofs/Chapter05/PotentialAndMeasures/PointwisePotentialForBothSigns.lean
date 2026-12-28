import AFYPotential
import AFYIntegrable

/-! The formula of Prop. 5.10(2) with denominator s, using the prescribed
primitive from the equilibrium solution. No input of a family of primitives. -/
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1800000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Inv (dimR)
open Smooth (mulC)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed Prescribed Nonresonant)
open Gibbs.Bond (pressure)

section Limits
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} {p s J : ℕ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hps hα h0 h1 hJ hF hr hm hν hν' hn hz

/-- Both signs, every point including the central vertical line, the same constant. -/
theorem prop510_abs : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    (∀ θ x, Integrable (Axis.kerCyl θ x) μ) ∧ (∀ p : Cyl, μ {p} = 0) ∧
    (∀ x y : ℝ, |y| < π / s → Integrable fun u => WE α J b z u * kG s x y u) ∧
    ∃ c : ℝ, ∀ p : ℝ × ℝ, |p.2| < π / s →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + JD α (hE (len α) α b z) J p.1 p.2) -
        GP s (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - JD α (hE (len α) α b z) J p.1 p.2) -
        GP s (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c := by
  have hL := hJ.isLen
  have hI : ∀ j : ℕ, 1 ≤ j → j ≤ J → DataRow α b z j (JD α (hE (len α) α b z) j) :=
    fun j hl hu => data_plane h0 h1 b z j hl (by rw [← hL.eq_len]; exact_mod_cast hu)
  have he := potential_plane_pointwise hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI
  obtain ⟨K, c, hK, _, _, hsK, _, heq⟩ := Rational.model_of hps hα h0 h1
  obtain rfl : J = K := by exact_mod_cast hL.eq_len.trans hK.isLen.eq_len.symm
  have hd : (row α J).u + (row α J).v = s := hsK.symm.trans heq
  rw [(Original.last_s hJ).2, hd, mul_one_div] at he
  refine Original.weak_mono he ?_
  rintro μ _ ⟨heq',h⟩
  refine ⟨?_, ?_, ?_, h⟩
  · rw [heq']
    exact cylT_ker_integrable hJ b z
  · rw [heq']
    exact cylT_singleton α J (rhoE J α b z) (tauE J α b z)
  · intro x y hy
    rw [← hd]
    apply terminal_kG_integrable hJ
    rwa [(Original.last_s hJ).2, hd, mul_one_div]

end Limits
#print axioms prop510_abs
end XXZ.AnnalsGibbs.TBA.Bridge.Steps

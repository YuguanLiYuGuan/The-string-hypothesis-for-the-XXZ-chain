import Bridge.StepsAngleLine
import Original56.EndLaw
import Original56.DiffPlane
import AnnalsGibbs.ClaudeTBATiePV

/-! Annals final, Proposition 5.10(2). Both signs share the same constant.
Identification of the measure uses the derivative identities. -/
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 2200000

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
open InnerProductSpace Original Har

private theorem pointwise_on_strip {μ : Measure Cyl}
    (hv : Continuous fun q : Circ × ℝ => VC μ q.1 q.2)
    {r : ℝ} {σ : ℝ → ℝ} (hs : Continuous σ)
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f {w | |w.im| < r})
    (he : ∀ᵐ p : ℝ × ℝ, |p.2| < r → VP μ (σ p.2) p.1 = f (pt p.1 p.2)) :
    ∀ p : ℝ × ℝ, |p.2| < r → VP μ (σ p.2) p.1 = f (pt p.1 p.2) := by
  let U : Set (ℝ × ℝ) := {p | |p.2| < r}
  have ho : IsOpen U := isOpen_lt continuous_snd.abs continuous_const
  have hv' : Continuous (fun p : ℝ × ℝ => VP μ (σ p.2) p.1) :=
    (VP_cont hv).comp (f := fun p : ℝ × ℝ => (σ p.2, p.1)) (by fun_prop)
  have hh : ContinuousOn (fun p : ℝ × ℝ => f (pt p.1 p.2)) U := by
    intro p hp
    have h : |(pt p.1 p.2).im| < r := by rw [pt_im]; exact hp
    exact (((hf _ h).1.continuousAt).comp (x := p) pt_cont.continuousAt).continuousWithinAt
  intro p hp
  exact Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' ho.measurableSet).2 he)
    ho hv'.continuousOn hh (show p ∈ U from hp)

theorem pointwise_edge {α b z : ℝ} {J : ℕ} (hJ : Complete α J)
    {I : ℝ → ℝ → ℝ} (hI : DataRow α b z J I) {μ : Measure Cyl}
    (hv : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) {c : ℝ}
    (hV : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c) :
    ∀ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c := by
  obtain ⟨hc0, hc1, -⟩ := last_c hJ
  obtain ⟨hs, es⟩ := last_s hJ
  have hπ := Real.pi_pos
  have hcπ : π * (row α J).c ≤ π := by nlinarith
  have h1 : HarmonicOnNhd (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖) {w | |w.im| < π * (row α J).c} :=
    fun w hw => Ang.harm_pi (lt_of_lt_of_le (show |w.im| < _ from hw) hcπ)
  have h2 := GP_harm hs (WE_int hJ.isLen b z)
  rw [← es] at h2
  have ha := pointwise_on_strip hv (r := π * (row α J).c) (σ := fun y => y - π*α) (by fun_prop)
    (f := fun w => 1/2 * (Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖ + I w.re w.im) -
      GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) w.re w.im + c)
    (fun w hw => ((((h1 w hw).add (hI.harm w hw)).const_smul (c := (1/2 : ℝ))).sub (h2 w hw)).add (harmonicAt_const c))
    (by filter_upwards [hV] with p h hp; rw [pt_re, pt_im]; exact (h hp).1)
  have hb := pointwise_on_strip hv (r := π * (row α J).c) (σ := fun y => y + π*α) (by fun_prop)
    (f := fun w => 1/2 * (Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖ - I w.re w.im) -
      GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) w.re w.im + c)
    (fun w hw => ((((h1 w hw).sub (hI.harm w hw)).const_smul (c := (1/2 : ℝ))).sub (h2 w hw)).add (harmonicAt_const c))
    (by filter_upwards [hV] with p h hp; rw [pt_re, pt_im]; exact (h hp).2)
  intro p hp
  simpa only [pt_re, pt_im, VP] using And.intro (ha p hp) (hb p hp)

section Limits
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} {p s J : ℕ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} {I : ℕ → ℝ → ℝ → ℝ}
  (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
  (hI : ∀ j : ℕ, 1 ≤ j → j ≤ J → DataRow α b z j (I j))
include hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI

/-- Full strip, including x=0, for every weak limit in the prescribed ensemble. -/
theorem potential_plane_pointwise : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    μ = cylT α J (rhoE J α b z) (tauE J α b z) ∧
    ∃ c : ℝ, ∀ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c :=
  weak_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI fun n ω μ _ hμ h2 h3 h4 h5 => by
    have hL := hJ.isLen
    have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := fun j h6 h7 => hI j h6 (by exact_mod_cast h7)
    have hP := eq_prim hL b z (fun j h6 h7 => (hI' j h6 h7).harm) (fun j h6 h7 => (hI' j h6 h7).zero)
      fun j h6 h7 => (hI' j h6 h7).normal
    have hE : EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) μ := edge_of_KV hJ (eqComp hL b z)
      (fun x y hy => hP.deriv J hJ.one_le le_rfl x y hy)
      (KV_shift (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h5)
    have hmass := mass_plane h0 h1 hν hν' hz
    rw [← hJ.isLen.eq_len] at hmass
    have heq : μ = cylT α J (rhoE J α b z) (tauE J α b z) :=
      Ang.strings_rational hJ (eqComp hL b z) (eq_reg hL b z)
        (fun j h6 h7 => dRow hL (eq_reg hL b z) hP h4 h6 (by exact_mod_cast h7)) hE h2 (h3.trans hmass.symm).le
    have hc : Continuous fun q' : Circ × ℝ => VC μ q'.1 q'.2 := by
      rw [heq]
      exact potE_cont hL b z (Or.inl (ENat.natCast_ne_top J))
    obtain ⟨c,H⟩ := edge_pot hJ b z (fun j h6 h7 => (hI' j h6 h7).harm) (fun j h6 h7 => (hI' j h6 h7).zero)
      (fun j h6 h7 => (hI' j h6 h7).normal) (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h2 h5
    exact ⟨heq, c, pointwise_edge hJ (hI J hJ.one_le le_rfl) hc H⟩
end Limits
#print axioms potential_plane_pointwise
end XXZ.AnnalsGibbs.TBA.Bridge.Steps

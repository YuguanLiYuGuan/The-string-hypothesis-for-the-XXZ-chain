import Bridge.StepsAngleSeg
import Bridge.StepsNode
import AnnalsGibbs.ClaudeTBAGapC7
import StringsIX.CoreIXActualResonant

/-!
The root of unity for the finite chains: 11_resonance.tex, 12_endpoints.tex:259-278 and 13_matching.tex:41-67.

`c` contains the parameters of a chain and a point w: periodic with the twist c.b or open with the end fields c.b, c.d (c.per),
c.t = πp/s, w = c.w, Re w ≠ 0.  `c.strip` means that p, s are coprime and |Im w - π| < π/s.  `c.withLength m L` is the chain of
length L in the sector m_L.  The joint eigenvectors V_L, the transfer eigenvalues f_L and the projective Baxter polynomials q_L
are those of the prescription 02_spectrum.tex:197-211 (`Selection.Prescribed`).  The law is the Gibbs law e^{-bE} of the sector,
with M_L/L → ν ∈ (0,1/2] and p_z(b,z) = ν - 1/2 for all real b.

* `identity_chain`: Lemma 5.4.
* `returns_chain`: Proposition 5.5, (5.18), with μ_0, μ_s from (5.17).
* `split_chain`, `sum_chain`, `nav_chain`, `target_chain`: the limit of the operator U of (5.16), (5.20), (5.19), (5.21).
* (5.22) is the identity `StringsIX.Boundary.periodprod`, (5.23) is `node_plane` in `StepsNode.lean`.
* `limits_rational`: (5.3) and (5.23) along almost every sequence of samples.
* `edge_plane`: (5.27) differentiated in the height, `potential_plane`: (5.27), `exit_plane`: the potentials at the exit height of
  the terminal pair, for all weak limits of the root measures.

There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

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

/-! ### The identities and limits of Sections 5.3 and 5.4 -/

section Operators
open XXZ.StringsIX.Resonance (derivM)
open Inversion.Reorder.Fusion.Selection (select_angle)

/-- Convergence of first moments as an integral over the law. -/
theorem mean_of_vanishing {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
    {w : XXZ.StringsIX.Prob.Weights ι} {X : ∀ L, ι L → ℂ} (h : XXZ.StringsIX.Prob.Vanishing w X) :
    Tendsto (fun L => ∫⁻ i, ‖X L i‖ₑ ∂lawM w L) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h1
  refine h1.congr fun L => ?_
  rw [lint_lawM, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (w.pos L i) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (w.pos L i), ofReal_norm]

variable {m : ℕ → ℕ} {c : XXZ.StringsIX.Resonance.Model} {b z ν : ℝ}
  {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}

/-- **Lemma 5.4 for the finite chain** (11_resonance.tex:34-93): M_0 = (1+m)I; the joint eigenvectors ψ_i of the prescription are
eigenvectors of N_* with the eigenvalue (1-m)p_sQ_i'(w-η₀)/Q_i(w-η₀), here multiplied by Q_i(w-η₀), and of M_1' with the
eigenvalue `dValue`; and N_* = 0 at resonance. The identities hold for every length L, also where Q_i(w-η₀) = 0. -/
theorem identity_chain (hm : ∀ L, m L ≤ L) (hF : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) (L : ℕ) :
    let u := c.withLength m L
    u.M 0 = (1 + u.m) • 1 ∧
    (∀ i, u.poly (q L i) (u.w - Complex.I * u.t) • Matrix.mulVec u.op (V L i).ofLp =
      ((1 - u.m) * u.product (f L i) * deriv (u.poly (q L i)) (u.w - Complex.I * u.t)) • (V L i).ofLp) ∧
    (∀ i, Matrix.mulVec (derivM u.M) (V L i).ofLp = c.dValue m V L i • (V L i).ofLp) ∧
    (¬ Nonresonant c.per L c.p c.s c.t c.b c.d → u.op = 0) := by
  intro u
  have hR := Rel.rellich_sector L ⟨m L, Nat.lt_succ_of_le (hm L)⟩
  have hf : Fixed u.per u.L u.N u.t u.b u.d (V L) (f L) (q L) := (hF L).fixed c.hn
  have h1 : ∀ᶠ x in 𝓝[≠] (0:ℂ), (u.slide x).Conclusion (V L) (f L) (q L) := by
    by_cases hn : Nonresonant u.per u.L u.p u.s u.t u.b u.d
    · exact u.punctured ((hF L).1 hn)
    · obtain ⟨B, g, a, hg⟩ := select_angle (L := u.L) (M := u.N) hR u.hn u.per u.b u.d
      refine (u.punctured hg).mono fun x h => ?_
      have h2 : (u.slide x).m = 1 := (u.slide x).resonance_m hn
      refine ⟨h.1, fun i => ?_, h.2.2⟩
      rw [h.2.2 h2, Matrix.zero_mulVec, h2, sub_self, zero_mul, zero_mul, zero_smul]
  have h3 := u.pointwise hf h1
  exact ⟨h3.1, h3.2.1, fun i => u.prescribed_derivative hR (hF L) i, h3.2.2⟩

/-- Joint eigenvectors and Baxter polynomials of the chains with free ends. -/
theorem free_frames (c : XXZ.StringsIX.Resonance.Model) (hm : ∀ L, m L ≤ L) : ∃ (W : ∀ L, Frame L (m L))
    (g : Inversion.Reorder.Fusion.Ends.Values m) (a : ∀ L, Coeff L (m L)),
      ∀ L, Fixed false L (m L) c.t 0 0 (W L) (g L) (a L) := by
  choose W g a h using fun L => select_angle (L := L) (M := m L) (Rel.rellich_sector L ⟨m L, Nat.lt_succ_of_le (hm L)⟩)
    c.hn false 0 0
  exact ⟨W, g, a, fun L => (h L).fixed⟩

variable [∀ L, Nonempty (Sector L (m L))]

section Mean
variable (hs : c.strip) (hF : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
include hs hF hν hν' hn hz

/-- **Proposition 5.5, (5.18), for the finite chain** (11_resonance.tex:119-124): E|M_1'/(rL) - (mμ_0+μ_s)| → 0 for the
eigenvalues M_1' of `identity_chain`, with μ_0, μ_s given by (5.17). -/
theorem returns_chain : Tendsto (fun L => ∫⁻ i, ‖c.dValue m V L i / (c.multiplicity * (L:ℂ)) -
      ((c.withLength m L).m * c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t))‖ₑ
        ∂gibbs c.per c.t c.b c.d V b L) atTop (𝓝 0) :=
  mean_of_vanishing (hs.prescribed (clusters b z _) hF hν hν' hn hz)

/-- **The limit U of the operator 𝐔 of (5.16)** (11_resonance.tex:172-179): the eigenvalues p_sA'/A of 𝐔, interpreted after
cancellation, satisfy E|p_sA'/(rLA) - U| → 0 with U = φ'(w)/φ(w) - d_s(w-iπ), where d_s is the function of (3.15), (3.16) at the
length s. -/
theorem split_chain : Tendsto (fun L => ∫⁻ i, ‖(c.withLength m L).auxU (f L i) / (c.multiplicity * (L:ℂ)) -
      (c.jSite - hs.meanOpp b z)‖ₑ ∂gibbs c.per c.t c.b c.d V b L) atTop (𝓝 0) := by
  have hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L) := fun L => (hF L).fixed c.hn
  exact mean_of_vanishing (hs.scaledMean_of_opposite hf hν hν' hn hz
    (((hs.control_derivative (clusters b z _)).common hs hν hν' hn hz).2.1 V f q hf))

end Mean

/-- **(5.20)** (11_resonance.tex:191-195): μ_0 + μ_s = j - U, j = φ'(w)/φ(w), U = j - d_s(w-iπ), for all real b and
p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2, from the chain with free ends in the sector of the same density. -/
theorem sum_chain (hs : c.strip) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    let U := c.jSite - hs.meanOpp b z
    c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t) = c.jSite - U := by
  intro U
  set n : ℕ → ℕ := fun L => ⌊ν * L⌋₊ with hn
  have h1 : ∀ L, n L ≤ L := fun L => Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (by linarith))
  have h2 : Tendsto (fun L : ℕ => (n L : ℝ) / L) atTop (𝓝 ν) :=
    (tendsto_nat_floor_mul_div_atTop hν.le).comp tendsto_natCast_atTop_atTop
  have : ∀ L, Nonempty (Sector L (n L)) := fun L => Q.Generic.sector_index_nonempty (h1 L)
  obtain ⟨W, g, a, hf⟩ := free_frames c h1
  have hp : c.plain.strip := hs
  have h3 := hp.scaledMean_of_opposite (V := W) (f := g) (q := a) hf hν hν' h2 hz
    (((hs.control_derivative (clusters b z _)).common hs hν hν' h2 hz).1 W g a hf)
  exact c.free_rule (fun L => Rel.rellich_sector L ⟨n L, Nat.lt_succ_of_le (h1 L)⟩) hs (clusters b z _) hf
    (hp.splitting (V := W) (q := a) hf hν hν' h2 hz h3) hν hν' h2 hz

/-- **(5.19) and (5.21) for the finite chain** (11_resonance.tex:172-199): the eigenvalues N_* of `identity_chain` satisfy
E|N_*/(rL) - [mμ_0 + μ_s - (1+m)j/2 + U]| → 0, and the bracket is (1-m)𝒫 with 𝒫 = (U+μ_s-μ_0)/2. -/
theorem nav_chain (hs : c.strip) (hF : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    let μ₀ := c.mu false b z (Real.cos c.t)
    let μₛ := c.mu true b z (Real.cos c.t)
    let U := c.jSite - hs.meanOpp b z
    Tendsto (fun L => ∫⁻ i, ‖(c.withLength m L).element (V L) i (c.withLength m L).op / (c.multiplicity * (L:ℂ)) -
      ((c.withLength m L).m * μ₀ + μₛ - (1 + (c.withLength m L).m) * c.jSite / 2 + U)‖ₑ ∂gibbs c.per c.t c.b c.d V b L)
        atTop (𝓝 0) ∧
    ∀ x : ℂ, x * μ₀ + μₛ - (1 + x) * c.jSite / 2 + U = (1 - x) * ((U + μₛ - μ₀) / 2) := by
  have hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L) := fun L => (hF L).fixed c.hn
  have h1 := hs.scaledMean_of_opposite hf hν hν' hn hz
    (((hs.control_derivative (clusters b z _)).common hs hν hν' hn hz).2.1 V f q hf)
  exact ⟨mean_of_vanishing (c.average_N hf (hs.splitting hf hν hν' hn hz h1) (hs.prescribed (clusters b z _) hF hν hν' hn hz)),
    fun x => XXZ.StringsIX.Prob.nav_target (sum_chain hs hν hν' hz) x⟩

/-- **𝒫 of (5.21) in terms of the solution of (4.22)** (11_resonance.tex:196-199, 12_endpoints.tex:6-13), for all real b, z: with
μ_0, μ_s from (5.17) and U as in `split_chain`, (U+μ_s-μ_0)/2 at w = x + i(π+y), x ≠ 0, |y| < π/s, equals
½(∂(ℋ+I_s) - (s/2)∫W(u)tanh(s(x+iy-u)/2)du), ∂ = ∂_x - i∂_y, where I_s is the function of (3.16), (4.28) and
W = T_J - ρ_+ - ρ_-.  Here α = p/s ≤ 1/2 has a table of J rows. -/
theorem target_chain {α : ℝ} {J : ℕ} (hs : c.strip) (hα : c.t = π * α) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
    (b z : ℝ) {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    ((c.jSite - hs.meanOpp b z) + c.mu true b z (Real.cos c.t) - c.mu false b z (Real.cos c.t)) / 2 =
      calP ((row α J).u + (row α J).v : ℕ) Is (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
        c.w.re (c.w.im - π) := by
  have hs0 : (c.s:ℝ) ≠ 0 := by exact_mod_cast c.hs.ne'
  have e1 : α = c.p / c.s := by
    have e2 := c.hp
    rw [hα] at e2
    rw [eq_div_iff hs0]
    exact mul_right_cancel₀ Real.pi_ne_zero (by linear_combination e2)
  obtain ⟨K, c', hK, -, -, hsK, -, e3⟩ := Rational.model_of hs.1 e1 h0 h1
  obtain rfl : J = K := by exact_mod_cast hJ.isLen.eq_len.trans hK.isLen.eq_len.symm
  have hsJ : c.s = Src.dimD α J := e3.symm.trans hsK
  obtain ⟨ν, n, hν, hν', hn, hn2, hz⟩ := AxPass.exists_density b z (Real.cos c.t)
  have : ∀ L, Nonempty (Sector L (n L)) := fun L => Q.Generic.sector_index_nonempty (hn L)
  obtain ⟨W, g, a, hf⟩ := free_frames c hn
  have hD := XXZ.StringsIX.Resonance.Opp.Primitive.field_data hs hf hν hν' hn2 hz (clusters b z _)
  have hcs : (c.s : ℝ) = (dimR α J : ℕ) := by rw [hsJ]; rfl
  have hx : ((c.w.re, c.w.im - π) : ℝ × ℝ) ∈ Res.Dom (dimR α J) := ⟨by rw [← hcs]; exact hs.2, c.hw⟩
  have e4 : Res.wp (c.w.re, c.w.im - π) = c.w := Complex.ext (Res.wp_re _) (by rw [Res.wp_im]; ring)
  have h5 := Rows.node_calP hJ hs hα hsJ hD (mid428 h0 h1 hJ.isLen) (Rows.returns524_actual hJ hs hα hsJ b z) hIs hx
  rw [e4] at h5
  exact (Rows.node_eq hs b z (w := c.w) ⟨c.hw, hs.2⟩).trans h5

end Operators

/-! ### (5.3) and (5.23) along sample sequences -/

section Both
variable {α : ℝ} {Λ : ℕ∞} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]
  (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- One choice of the subsequence (09_segments.tex:32-45) for (3.15) in all rows and for (5.23): along it both hold at almost
every point for almost every sequence of samples. -/
theorem both_product (hL : IsLen α Λ) {I : ℕ → ℝ → ℝ → ℝ} {N : ℕ → ℝ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : LimitABp Λ α I P N F) {t : ℝ} (ht : 0 < t) {Pc : ℝ → ℝ → ℂ} {Q : ∀ L, Ω L → ℂ → ℂ} (hQ : LimitDp α t Pc P N Q)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)),
      (∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → |p.2| < π * (row α j).c →
        ((∀ᶠ k in atTop, F (φ (ψ k)) (ω k) 0 ((row α j).u + (row α j).v) (wP α j p) ≠ 0) ∧
          Tendsto (fun k => lg (N (φ (ψ k))) (F (φ (ψ k)) (ω k) 0 ((row α j).u + (row α j).v) (wP α j p))) atTop
            (𝓝 (edgeH α 0 (wP α j p) + I j p.1 p.2))) ∧
        ((∀ᶠ k in atTop, F (φ (ψ k)) (ω k) 1 ((row α j).u + (row α j).v + 1) (wP α j p) ≠ 0) ∧
          Tendsto (fun k => lg (N (φ (ψ k))) (F (φ (ψ k)) (ω k) 1 ((row α j).u + (row α j).v + 1) (wP α j p))) atTop
            (𝓝 (edgeH α ((row α j).u + (row α j).v) (wP α j p) - I j p.1 p.2)))) ∧
      ∀ᵐ p : ℝ × ℝ, |p.2| < t → p.1 ≠ 0 → Tendsto (fun k => ((N (φ (ψ k)) : ℝ) : ℂ)⁻¹ *
        logDeriv (Q (φ (ψ k)) (ω k)) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (Pc p.1 p.2)) := by
  classical
  have hw : ∀ j : ℕ, 1 ≤ j ∧ (j:ℕ∞) ≤ Λ → 0 < π * (row α j).c := fun j hj => mul_pos Real.pi_pos (hL.c_pos hj.1 hj.2)
  obtain ⟨g, hg⟩ := exists_surjective_nat ((ℕ × ℕ) ⊕ ℕ)
  let S : ℕ → ∀ L, Ω L → Set (ℝ × ℝ) := fun i L ω => Sum.elim
    (fun a : ℕ × ℕ => if 1 ≤ a.1 ∧ (a.1:ℕ∞) ≤ Λ then
      FailP α I (N L) (F L ω) a.1 (Kbox (π * (row α a.1).c) a.2) (1/((a.2:ℝ)+1)) else ∅)
    (fun n : ℕ => FailD α Pc (N L) (Q L ω) (Kpun t n) (1/((n:ℝ)+1))) (g i)
  have h1 : ∀ i, Tendsto (fun L => ∫⁻ ω, volume (S i L ω) ∂P L) atTop (𝓝 0) := fun i => by
    rcases h2 : g i with a | n
    · by_cases hr : 1 ≤ a.1 ∧ (a.1:ℕ∞) ≤ Λ
      · simp only [S, h2, Sum.elim_inl, ite_eq_left hr]
        exact hF _ hr.1 hr.2 _ (Kbox_compact _ _) (fun p hp => Kbox_lt (hw _ hr) hp) _ (by positivity)
      · simp only [S, h2, Sum.elim_inl, ite_eq_right hr, measure_empty, lintegral_zero]
        exact tendsto_const_nhds
    · simp only [S, h2, Sum.elim_inr]
      exact hQ _ (Kpun_compact _ _) (fun p hp => ⟨Kbox_lt ht hp.1, abs_pos.1 (lt_of_lt_of_le (by positivity) hp.2)⟩) _
        (by positivity)
  obtain ⟨ψ, hψ, h2⟩ := extract_two_pow P h1 hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [product_ae P (F := S) (ψ := fun k => φ (ψ k)) (fun i L => Measurable.of_discrete) h2] with ω hω
  constructor
  · filter_upwards [hω] with p hp j hj hj2 hy
    refine lim_of_fail (N := fun k => N (φ (ψ k))) (F := fun k => F (φ (ψ k)) (ω k)) (hw j ⟨hj, hj2⟩) hy fun n => ?_
    obtain ⟨i, hi⟩ := hg (.inl (j, n))
    have h3 := hp i
    simp only [S, hi, Sum.elim_inl, ite_eq_left (show 1 ≤ j ∧ (j:ℕ∞) ≤ Λ from ⟨hj, hj2⟩)] at h3
    exact h3
  · filter_upwards [hω] with p hp hy hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, h3, h4⟩ := ((Kpun_mem ht hy hx).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
    obtain ⟨i, hi⟩ := hg (.inr n)
    have h5 := hp i
    simp only [S, hi, Sum.elim_inr] at h5
    filter_upwards [h5] with k hk
    rw [dist_eq_norm]
    by_contra h6
    exact hk ⟨h3, fun h7 => h6 (h7.2.trans h4)⟩
end Both

/-- The property S of all weak limits of random measures M_L(ω) on the cylinder with its two ends, where ω has the law P_L: every
subsequence φ of the lengths has a further one ψ such that, for almost every sequence of samples (ω_k), ω_k with the law
P_{φ(ψ(k))}, S(μ) holds for every μ to which the measures converge weakly along a further subsequence χ. For the root measures
such χ and μ exist for every sequence of samples (`exists_weak`). -/
def WeakLimits {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]
    (M : ∀ L, Ω L → Measure Cyl) [∀ L ω, IsFiniteMeasure (M L ω)] (S : Measure Cyl → Prop) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)),
    ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
      Tendsto (fun k => sph (M (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 (sph μ)) → S μ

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

/-- **(5.3) and (5.23) for the weak limits at a rational angle** (09_segments.tex:32-45, 143-148, 11_resonance.tex:258-265). Every
subsequence φ of the lengths has a further one ψ such that, for almost every sequence of samples and every weak limit μ of the
root measures along a further subsequence χ: μ is invariant under conjugation, has mass ν and satisfies (5.3) in all rows j ≤ J,
and along χ (5.23) holds at almost every point of the strip |y| < π/s. -/
theorem limits_rational {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        (μ.map reflCyl = μ ∧ μ.real univ = ν ∧ Diff (J:ℕ∞) α I μ) ∧
        ∀ᵐ x : ℝ × ℝ, |x.2| < π * (row α J).c → x.1 ≠ 0 →
          Tendsto (fun k => ((((ends per a g).r * φ (ψ (χ k)) : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r (φ (ψ (χ k))) (ω (χ k))))
            (wL (x.1, π + x.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop
              (𝓝 (calP ((row α J).u + (row α J).v : ℕ) (I J)
                (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2)) := by
  have e1 := hJ.isLen.eq_len
  have hf := fixed_preset h0 h1 hF
  have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j) := fun j h2 h3 =>
    hI j h2 (by rw [← e1] at h3; exact_mod_cast h3)
  have h2 := lim_plane hf hr h0 h1 hm hν (by linarith) hn hz hI'
  have h3 := node_plane hps hα h0 h1 hJ hF hm hν hν' hn hz hr (hI J hJ.one_le le_rfl)
  obtain ⟨ψ, hψ, h4⟩ := both_product (gibbs per (π*α) a g V b) (isLen_len h0 h1) h2
    (mul_pos Real.pi_pos (hJ.isLen.c_pos hJ.one_le le_rfl)) h3 hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [h4] with ω hω χ μ _ hχ hμ
  refine ⟨?_, hω.2.mono fun x hx hy h5 => (hx hy h5).comp hχ.tendsto_atTop⟩
  rw [e1]
  exact diff_of_limits hf hr h0 h1 hm hν (by linarith) hn hz hI' ((hφ.comp hψ).comp hχ) (fun k => ω (χ k))
    (hω.1.mono fun x hx j hj hj2 hy => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx j hj hj2 hy
      exact ⟨⟨hχ.tendsto_atTop.eventually a1, a2.comp hχ.tendsto_atTop⟩, hχ.tendsto_atTop.eventually a3,
        a4.comp hχ.tendsto_atTop⟩) hμ

/-- A property of all weak limits of the root measures at a rational angle from the four properties of `limits_rational`. -/
theorem weak_rational {S : Measure Cyl → Prop}
    (hS : ∀ (n : ℕ → ℕ) (ω : ∀ k, Sector (n k) (m (n k))) (μ : Measure Cyl) [IsFiniteMeasure μ],
      Tendsto (fun k => sph (rootM ((ends per a g).r * n k) (cylP ∘ r (n k) (ω k)))) atTop (𝓝 (sph μ)) →
      μ.map reflCyl = μ → μ.real univ = ν → Diff (J:ℕ∞) α I μ →
      (∀ᵐ x : ℝ × ℝ, |x.2| < π * (row α J).c → x.1 ≠ 0 →
        Tendsto (fun k => ((((ends per a g).r * n k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r (n k) (ω k)))
          (wL (x.1, π + x.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (calP ((row α J).u + (row α J).v : ℕ) (I J)
            (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2))) → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := fun φ hφ => by
  obtain ⟨ψ, hψ, h⟩ := limits_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, h.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hω χ μ hχ hμ
  exact hS (fun k => φ (ψ (χ k))) (fun k => ω (χ k)) μ hμ a1 a2 a3 a4

/-- **(5.27) differentiated in the height, for the finite chains at a rational angle** (11_resonance.tex:190-196, 258-263,
12_endpoints.tex:259-278).  Let μ be a weak limit of the root measures and K_μ(θ,x) the derivative of its potential in θ.  Let
s = D_J, W = T_J - ρ_+ - ρ_-.  For almost all x and |y| < π/s = πc_J, K_μ(π+y∓a, x) is the derivative in y of ½(ℋ ± I_s) - G:
½∂_yℋ ± ½πC_{y/π}X_s(x) + (s/4)∫W(u) sin(sy)/(cosh(s(x-u)) + cos(sy)) du.  `EdgeV` is the upper sign.  The difference of the two
derivatives is ∂_yI_s, as in (5.3). -/
theorem edge_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) μ ∧
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → KV μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
      Th' p.1 p.2 / 2 - π/2 * (mulC (XDh α (hE J α b z) J) p.2 p.1).re +
        1/(4*(row α J).c) * ∫ u, (TE α b z J u - rhoE J α b z J u - tauE J α b z u) *
          (Real.sin (p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (p.2/(row α J).c)))) ∧
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      HasDerivAt (I J p.1) (KV μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - KV μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1) p.2 :=
  weak_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI fun n ω μ _ hμ h2 _ _ h5 => by
    have hL := hJ.isLen
    have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := fun j h6 h7 => hI j h6 (by exact_mod_cast h7)
    have hP := eq_prim hL b z (fun j h6 h7 => (hI' j h6 h7).harm) (fun j h6 h7 => (hI' j h6 h7).zero)
      fun j h6 h7 => (hI' j h6 h7).normal
    have hE : EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) μ := edge_of_KV hJ (eqComp hL b z)
      (fun x y hy => hP.deriv J hJ.one_le le_rfl x y hy)
      (KV_shift (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h5)
    refine ⟨hE, edge_second h2 hE, (edge_diff h2 hE).mono fun p hp hy => ?_⟩
    rw [hp hy]
    exact hP.deriv J hJ.one_le le_rfl p.1 p.2 hy

/-- **(5.27) for the finite chains at a rational angle** (12_endpoints.tex:259-278).  Let μ be a weak limit of the root measures
and V its potential on ℂ/2πiℤ.  There is a constant c with V(w∓η₀) = ½(ℋ(w) ± I_s(x,y)) - G(w̃) + c, where w = x + i(π+y) and
w̃ = x + iy, at almost every point of the strip |y| < π/s.  Here G is the function (5.26) with W = T_J - ρ_+ - ρ_-, and c is the
same for both signs and on both sides of x = 0. -/
theorem potential_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c :=
  weak_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI fun n ω μ _ hμ h2 _ _ h5 => by
    have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := fun j h6 h7 => hI j h6 (by exact_mod_cast h7)
    exact edge_pot hJ b z (fun j h6 h7 => (hI' j h6 h7).harm) (fun j h6 h7 => (hI' j h6 h7).zero)
      (fun j h6 h7 => (hI' j h6 h7).normal) (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h2 h5

/-- **The two potentials at the exit height of the terminal pair, for the finite chains** (13_matching.tex:41-49). Let μ be a weak
limit of the root measures, V its potential, t_u = π(1-σ/s). There is a constant c such that at almost every point: for σy > 0,
|y| < 2π/s, V(x+i(t_u+y∓a)) = ½(ℋ(x+i(t_u+y)) ± I_s(x,y-σπ/s)) - G(x,y-σπ/s) + c (`exitN`); for σy < 0, |y| < π/s, the two
potentials are ½(ℋ(x+i(-t_u+y)) ∓ I_s(x,y+σπ/s)) ± I_{u,v}(x,y) - G(x,y+σπ/s) + c (`exitU`, `exitV`). The jumps of the normal
derivatives of these functions at y = 0, divided by 2π, are ρ_+ and ρ_-, the right sides of (5.30): `Ang.terminal_jump`, without
premise. -/
theorem exit_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    let G := GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ,
      (0 < (row α J).σ * p.2 → |p.2| < 2 * (π * (row α J).c) →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitN α (hE J α b z) J 1 p.1 p.2 -
          G p.1 (p.2 - (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitN α (hE J α b z) J (-1) p.1 p.2 -
          G p.1 (p.2 - (row α J).σ * π * (row α J).c) + c) ∧
      ((row α J).σ * p.2 < 0 → |p.2| < π * (row α J).c →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitU α (hE J α b z) J p.1 p.2 -
          G p.1 (p.2 + (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitV α (hE J α b z) J p.1 p.2 -
          G p.1 (p.2 + (row α J).σ * π * (row α J).c) + c) :=
  weak_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI fun n ω μ _ hμ h2 _ h4 h5 => by
    have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := fun j h6 h7 => hI j h6 (by exact_mod_cast h7)
    exact terminal_pot hJ b z (fun j h6 h7 => (hI' j h6 h7).harm) (fun j h6 h7 => (hI' j h6 h7).zero)
      (fun j h6 h7 => (hI' j h6 h7).normal) (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h2 h5 h4
end Limits

#print axioms target_chain
#print axioms identity_chain
#print axioms returns_chain
#print axioms split_chain
#print axioms sum_chain
#print axioms nav_chain
#print axioms both_product
#print axioms limits_rational
#print axioms edge_plane
#print axioms potential_plane
#print axioms exit_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

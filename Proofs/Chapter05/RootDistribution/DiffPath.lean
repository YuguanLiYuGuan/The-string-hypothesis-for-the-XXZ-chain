import Original56.DiffGap
import Original56.EdgeGap
import Original56.RateSeq
import Bridge.StepsAngleLine

/-!
(5.3) for the finite chains from Lemma 5.1 along the path (09_segments.tex:102-167), Δ = cos πα, 0 < α ≤ 1/2, 0 < ν ≤ 1/2.

The signs of [a_L], [a_R] come from Proposition 3.2 and the selection of the root ξ → 0 along the path from b = z = 0
(`gap_path`), not from the positivity of the densities.

* `ptF_seq`: the limits (3.15) at all strict segments of almost every vertical line, along one sequence of samples.
* `cstar_exponent`: at a rational angle lim [C_*] < lim [h_0] at the closest edge, from Proposition 3.2 (l. 143-145).
* `diff_path`: every weak limit μ along such a sequence is conjugation invariant, has mass ν and satisfies (5.3) in all rows; at
  an irrational angle by the count of the exceptional segments under translation (l. 150-167, `Ang.ED_count`), at a rational one
  by descent from the period (l. 143-149, `zero_of_gaps`).
* `rows_path`: the same for almost every sequence of samples, as a property of all weak limits.
* `ends_path`: at a rational angle, (5.3) together with the limit (5.23) of the logarithmic derivative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Bridge Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

set_option quotPrecheck false in
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)
set_option quotPrecheck false in
/-- The numbers Q_l at w = x + i(π+s). -/
local notation "𝐐[" L "," i "," x "," s "]" =>
  fun l : ℕ => Qplane (r L i) (wL (x, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)

variable (per α a g r) in
/-- (3.15) in all rows with the functions I_j, along one sequence of samples. -/
def Lim315 (I : ℕ → ℝ → ℝ → ℝ) (φ : ℕ → ℕ) (ω : ∀ k, Sector (φ k) (m (φ k))) : Prop :=
  ∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → |p.2| < π * (row α j).c →
    ((∀ᶠ k in atTop, fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 0 ((row α j).u + (row α j).v) (wP α j p) ≠ 0) ∧
      Tendsto (fun k => lg 𝐍[φ k] (fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 0 ((row α j).u + (row α j).v) (wP α j p)))
        atTop (𝓝 (edgeH α 0 (wP α j p) + I j p.1 p.2))) ∧
    ((∀ᶠ k in atTop, fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 1 ((row α j).u + (row α j).v + 1) (wP α j p) ≠ 0) ∧
      Tendsto (fun k => lg 𝐍[φ k] (fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 1 ((row α j).u + (row α j).v + 1) (wP α j p)))
        atTop (𝓝 (edgeH α ((row α j).u + (row α j).v) (wP α j p) - I j p.1 p.2)))

theorem Lim315.sub {I : ℕ → ℝ → ℝ → ℝ} {φ : ℕ → ℕ} {ω : ∀ k, Sector (φ k) (m (φ k))} (h : Lim315 per α a g r I φ ω)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : Lim315 per α a g r I (fun k => φ (χ k)) fun k => ω (χ k) :=
  h.mono fun p hp j hj hj2 hy => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp j hj hj2 hy
    exact ⟨⟨hχ.tendsto_atTop.eventually a1, a2.comp hχ.tendsto_atTop⟩, hχ.tendsto_atTop.eventually a3,
      a4.comp hχ.tendsto_atTop⟩

/-- The limits (3.15) at the strict segments of the vertical line through almost every point. -/
theorem ptF_seq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ω : ∀ k, Sector (φ k) (m (φ k))}
    (h : Lim315 per α a g r (JD α (hE (len α) α b z)) φ ω) :
    ∀ᵐ p : ℝ × ℝ, PtF α (hE (len α) α b z) (len α) p.1 p.2 (fun k => 𝐍[φ k]) (fun k l => 𝐡[φ k] l (wL (p.1, π + p.2)))
      (fun k => 𝐐[φ k, ω k, p.1, p.2]) :=
  ptF_ae (α := α) (Λ := len α) (H := hE (len α) α b z) (N := fun k => 𝐍[φ k])
    ((tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ) (e := fun k => 𝐡[φ k])
    (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g))
    (fun k => Edge.edgeP (ends per a g) (π*α) (φ k))
    (fun l => (Edge.lim (ends per a g) α l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hφ⟩)
    (fun i => (Edge.fac_ae (ends per a g) _ i).mono fun p hp =>
      ⟨fun _ => hp, (edge_fixed (ends per a g).tendsto_rL _).comp hφ⟩)
    (Q := fun k => Qplane (r (φ k) (ω k)))
    (fun k => (ae_not_rootP _).mono fun p hp => (Qplane_lg_wL ((ends per a g).r * φ k) _ hp).1) (fun k => Qplane_per _) h

section Chain
variable (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hm hν hν' hn hz

/-- (3.15) along almost every sequence of samples. -/
theorem lim_seq {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      Lim315 per α a g r (JD α (hE (len α) α b z)) (fun k => φ (ψ k)) ω :=
  seq_plane hF hr h0 h1 hm hν (by linarith) hn hz (data_plane h0 h1 b z) hφ

/-- **Proposition 3.2 for C_* at the closest edge of a rational angle** (09_segments.tex:143-145): the exponent of
C_* = F_{1,s}, s = D_J, is smaller than that of h_0 at almost every point, |y| < πc_J. -/
theorem cstar_exponent {J : ℕ} (hJ : Complete α J) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α J).c →
    gaD α (hE (len α) α b z) J p.1 |p.2| < Th p.1 |p.2| := by
  have hL := isLen_len h0 h1
  have h2J : (J:ℕ∞) ≤ len α := hJ.isLen.eq_len.le
  obtain ⟨ψ₁, hψ₁, n1⟩ := cstar_seq hF hr h0 h1 hm hν (by linarith) hn hz hJ strictMono_id
  obtain ⟨ψ₂, hψ₂, h2⟩ := lim_seq hF hr h0 h1 hm hν hν' hn hz (φ := fun k => id (ψ₁ k)) hψ₁
  obtain ⟨ω, w1, w2⟩ := ((n1 ψ₂ hψ₂).and h2).exists
  have hφ : Tendsto (fun k => id (ψ₁ (ψ₂ k))) atTop atTop := (hψ₁.comp hψ₂).tendsto_atTop
  have hN : Tendsto (fun k => 𝐍[id (ψ₁ (ψ₂ k))]) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a2 := ae_of_near (S := {p : ℝ × ℝ | p.1 ≠ 0 ∧ |p.2| < π * (row α J).c})
    (P := fun p => ∃ γ C : ℝ, 0 < γ ∧ ∀ᶠ k in atTop,
      ‖Fu (fun l : ℕ => 𝐡[id (ψ₁ (ψ₂ k))] l (wL (p.1, π + p.2))) (𝐐[id (ψ₁ (ψ₂ k)), ω k, p.1, p.2]) 1
        ((row α J).u + (row α J).v) / 𝐡[id (ψ₁ (ψ₂ k))] 0 (wL (p.1, π + p.2))‖ ≤ C * Real.exp (-(γ * 𝐍[id (ψ₁ (ψ₂ k))])))
    fun x hx => by
      obtain ⟨ε, γ, C, e1, e2, e3⟩ := w1 x.1 x.2 hx.1 hx.2
      exact ⟨ε, e1, e3.mono fun p hp hd => ⟨γ, C, e2, hp hd⟩⟩
  filter_upwards [a1, a2, ptF_seq hφ w2, pos_path h0 h1 hν hν' hz] with p b1 b2 b3 b4 y0 y1
  obtain ⟨γ, C, e1, e2⟩ := b2 ⟨b1, y1⟩
  have c1 := (gaps_small hL b3 hJ.one_le h2J (b4 J h2J) y0 y1 (by rw [hJ.d_last]; ring)).2
  have c2 : Lm (fun k => 𝐍[id (ψ₁ (ψ₂ k))]) (fun k => 𝐡[id (ψ₁ (ψ₂ k))] 0 (wL (p.1, π + p.2))) (Th p.1 p.2) :=
    ⟨Eventually.of_forall fun k => b3.he k 0, by simpa using b3.le 0⟩
  have c3 := le_of_exp_const hN (c1.div c2) e2
  rw [Th_abs]
  linarith

/-- **(5.3) along one sequence of samples from Lemma 5.1 by the path** (09_segments.tex:102-167): if (3.15) holds along the
sequence at almost every point in all rows, then every weak limit μ of its root measures is invariant under conjugation, has mass
ν and satisfies (5.3) in all rows. -/
theorem diff_path {φ : ℕ → ℕ} (hφ : StrictMono φ) (ω : ∀ k, Sector (φ k) (m (φ k)))
    (h : Lim315 per α a g r (JD α (hE (len α) α b z)) φ ω) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hμ : Tendsto (fun k => sph (rootM ((ends per a g).r * φ k) (cylP ∘ r (φ k) (ω k)))) atTop (𝓝 (sph μ))) :
    μ.map reflCyl = μ ∧ μ.real univ = ν ∧ Diff (len α) α (JD α (hE (len α) α b z)) μ := by
  have hL := isLen_len h0 h1
  obtain ⟨χ, m₀, hm₀, hχ, h4, h5, h6, h7⟩ := exists_weak hF hr hn hφ ω
  obtain rfl : m₀ = μ := sph_injective (tendsto_nhds_unique h4 (hμ.comp hχ.tendsto_atTop))
  have hφ' : Tendsto (fun k => φ (χ k)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have h8 := ptL_ae (α := α) (H := hE (len α) α b z) (I := JD α (hE (len α) α b z)) (fun _ _ _ _ _ _ => rfl)
    (N := fun k => 𝐍[φ (χ k)]) ((tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ')
    (e := fun k => 𝐡[φ (χ k)]) (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g))
    (fun k => Edge.edgeP (ends per a g) (π*α) (φ (χ k)))
    (fun l => (Edge.lim (ends per a g) α l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hφ'⟩)
    (fun i => (Edge.fac_ae (ends per a g) _ i).mono fun p hp =>
      ⟨fun _ => hp, (edge_fixed (ends per a g).tendsto_rL _).comp hφ'⟩)
    (Q := fun k => Qplane (r (φ (χ k)) (ω (χ k))))
    (Vk := fun k x u => VC (rootM ((ends per a g).r * φ (χ k)) (cylP ∘ r (φ (χ k)) (ω (χ k)))) ((u : ℝ) : Circ) x)
    (V₀ := fun x u => VC m₀ ((u : ℝ) : Circ) x)
    (κ := fun k => κplane ((ends per a g).r * φ (χ k)) (r (φ (χ k)) (ω (χ k))))
    (fun k => (ae_not_rootP _).mono fun p hp => Qplane_lg_wL _ _ hp) (fun k => Qplane_per _) (ae_cover h7)
    (fun j hj hj2 => (h.sub hχ).mono fun p hp hy => hp j hj hj2 hy)
  refine ⟨h5, h6, fun R hR hR2 => ?_⟩
  have hG := fun (R : ℕ) (h2 : 1 ≤ R) (h3 : (R:ℕ∞) ≤ len α) => gap_path h0 h1 hν hν' hz h2 h3
  have h9 : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c →
      ED α (hE (len α) α b z) ((fun x s => VP m₀ s x) p.1) R p.1 p.2 = 0 := by
    by_cases hi : Irrational α
    · have e1 := (len_eq_top_iff h0 h1).2 hi
      rw [e1] at h8 hL hG ⊢
      exact ED_count hL (V := fun x s => VP m₀ s x) (fun k => Edge.edgeP (ends per a g) (π*α) (φ (χ k)))
        (fun j hj => hG j hj le_top) (fun k => Qplane_per _) (fun k l => XiP.h_meas _ _ _ l) (fun k => XiP.Qplane_meas _)
        (VC_meas₂ m₀) (fun x s j => VP_per m₀ j rfl x) h8 hR
    · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 fun h2 => hi ((len_eq_top_iff h0 h1).1 h2)
      have hC := fun h2 : Complete α J => cstar_exponent hF hr h0 h1 hm hν hν' hn hz h2
      rw [← hJ] at h8 hL hG hC hR2 ⊢
      exact zero_of_gaps (V := fun x s => VP m₀ s x) hL.complete hG (hC hL.complete) (fun x s j => VP_per m₀ j rfl x)
        (h8.mono fun p hp => ⟨_, _, _, _, hp, fun s p₀ h3 => by
          choose ς e1 e2 using fun k => XiP.per_int (Qplane_per (r (φ (χ k)) (ω (χ k)))) p₀
          have h4 := congrArg (fun u : ℝ => (u : ℂ) * (2 * π * Complex.I)) h3
          refine ⟨ς, fun k => ⟨e1 k, ?_, ?_⟩⟩
          all_goals
            rw [← e2]
            congr 1
            push_cast at h4 ⊢
            linear_combination h4⟩) hR (by exact_mod_cast hR2)
  filter_upwards [h9] with p hp hy
  have h10 := hp hy
  unfold ED at h10
  rw [XiP.VP_diff] at h10
  linarith

/-- **(5.3) for the weak limits of the root measures from Lemma 5.1 by the path** (09_segments.tex:1-5, 102-167): a property of
all weak limits μ from the conjugation symmetry, the mass ν and (5.3) in all rows. -/
theorem rows_path {S : Measure Cyl → Prop}
    (hS : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], μ.map reflCyl = μ → μ.real univ = ν →
      (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (hE (len α) α b z) μ j) → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := fun φ hφ => by
  have hL := isLen_len h0 h1
  obtain ⟨ψ, hψ, h2⟩ := lim_seq hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := diff_path hF hr h0 h1 hm hν hν' hn hz (φ := fun k => φ (ψ (χ k))) ((hφ.comp hψ).comp hχ)
    (fun k => ω (χ k)) (hω.sub hχ) hμ
  exact hS μ a1 a2 fun j h2 h3 => dRow hL (eq_reg hL b z) (eq_prim_J hL b z) a3 h2 h3
end Chain

section Rational
variable {p s J : ℕ} (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hps hα h0 h1 hJ hF hr hm hν hν' hn hz

/-- **(5.3) and (5.23) for the weak limits at a rational angle, by the path** (09_segments.tex:102-149, 11_resonance.tex:258-265):
a property of all weak limits μ along the lengths n_k from the conjugation symmetry, the mass ν, (5.3) in all rows j ≤ J and
(5.23) at almost every point of the strip |y| < π/s. -/
theorem ends_path {S : Measure Cyl → Prop}
    (hS : ∀ (n : ℕ → ℕ) (ω : ∀ k, Sector (n k) (m (n k))) (μ : Measure Cyl) [IsFiniteMeasure μ],
      Tendsto (fun k => sph (rootM ((ends per a g).r * n k) (cylP ∘ r (n k) (ω k)))) atTop (𝓝 (sph μ)) →
      μ.map reflCyl = μ → μ.real univ = ν → Diff (J:ℕ∞) α (JD α (hE J α b z)) μ →
      (∀ᵐ x : ℝ × ℝ, |x.2| < π * (row α J).c → x.1 ≠ 0 →
        Tendsto (fun k => ((((ends per a g).r * n k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r (n k) (ω k)))
          (wL (x.1, π + x.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (calP ((row α J).u + (row α J).v : ℕ)
            (JD α (hE J α b z) J) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2))) → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := fun φ hφ => by
  have e1 := hJ.isLen.eq_len
  have hf := fixed_preset h0 h1 hF
  have hI := data_plane h0 h1 b z
  have hIJ : DataRow α b z J (JD α (hE J α b z) J) := by
    have h4 := hI J hJ.one_le e1.le
    rwa [← e1] at h4
  have h3 := node_plane hps hα h0 h1 hJ hF hm hν hν' hn hz hr hIJ
  obtain ⟨ψ, hψ, h4⟩ := both_product (gibbs per (π*α) a g V b) (isLen_len h0 h1)
    (lim_plane hf hr h0 h1 hm hν (by linarith) hn hz hI) (mul_pos Real.pi_pos (hJ.isLen.c_pos hJ.one_le le_rfl)) h3 hφ
  refine ⟨ψ, hψ, h4.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  have h5 : Lim315 per α a g r (JD α (hE (len α) α b z)) (fun k => φ (ψ k)) ω := hω.1
  obtain ⟨a1, a2, a3⟩ := diff_path hf hr h0 h1 hm hν hν' hn hz (φ := fun k => φ (ψ (χ k))) ((hφ.comp hψ).comp hχ)
    (fun k => ω (χ k)) (h5.sub hχ) hμ
  rw [← e1] at a3
  exact hS (fun k => φ (ψ (χ k))) (fun k => ω (χ k)) μ hμ a1 a2 a3
    (hω.2.mono fun x hx hy h5 => (hx hy h5).comp hχ.tendsto_atTop)
end Rational

#print axioms ptF_seq
#print axioms cstar_exponent
#print axioms diff_path
#print axioms rows_path
#print axioms ends_path

end XXZ.AnnalsGibbs.TBA.Original

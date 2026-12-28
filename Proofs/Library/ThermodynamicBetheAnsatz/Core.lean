import AnnalsGibbs.ClaudeTBAExtr
import AnnalsGibbs.ClaudeTBASegm

/-!
Section 5.1 and 5.2 (09_segments.tex, 10_axisroots.tex) for Δ ≥ 1: the limits (3.15) of the fused eigenvalues
F_ij = Q_i Q_j Σ_{i≤l<j} h_l/(Q_l Q_{l+1}), Q_l = Q(w + (2l-1)η), at almost every point of the strip, together with
the potentials (5.2), give the property of Lemma 5.2 almost everywhere.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg

/-- The fused sum (eq:finite) as a function of w: F_ij = Q_i Q_j Σ_{i≤l<j} h_l/(Q_l Q_{l+1}) with Q_l = Q(w + (2l-1)η), η = it. -/
def fused (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (i j : ℕ) (w : ℂ) : ℂ :=
  Fu (fun l => e l w) (fun l => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) i j

theorem ae_shift {mX : Measure ℝ} [SFinite mX] {P : ℝ × ℝ → Prop} (hP : ∀ᵐ p ∂(mX.prod volume), P p) (c : ℝ) :
    ∀ᵐ p ∂(mX.prod volume), P (p.1, p.2 + c) := by
  have h1 : MeasurePreserving (fun u : ℝ => u + c) volume volume := measurePreserving_add_right volume c
  have h2 := (MeasurePreserving.id mX).prod h1
  exact h2.quasiMeasurePreserving.ae hP

theorem wL_add (x u c : ℝ) : wL (x, u) + (c : ℝ) * Complex.I = wL (x, u + c) := by
  unfold wL; push_cast; ring

section Core
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ} (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] {pr : ℝ → X} {I : ℕ → X → ℝ → ℝ} {V₀ : X → ℝ → ℝ} {Vk : ℕ → X → ℝ → ℝ} {N κ : ℕ → ℝ}
  {e : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}

theorem segLimits_ae (hN : Tendsto N atTop atTop)
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ k, e k l (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    (hQ : ∀ k, ∀ᵐ p ∂(mX.prod volume), Q k (wL p) ≠ 0 ∧ lg (N k) (Q k (wL p)) = Vk k (pr p.1) p.2 + κ k)
    (hV : ∀ᵐ p ∂(mX.prod volume), Tendsto (fun k => Vk k (pr p.1) p.2) atTop (𝓝 (V₀ (pr p.1) p.2)))
    (hF : ∀ i j : ℕ, i < j → ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t →
      (∀ᶠ k in atTop, fused (e k) (Q k) h.t i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (fused (e k) (Q k) h.t i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
        (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2))) :
    ∀ᵐ p ∂(mX.prod volume), 0 < p.2 → p.2 < h.t → ∀ n, 2 ≤ n → h.SegLimits V₀ I n (pr p.1) p.2 := by
  have ht := h.t_pos
  have h1 : ∀ᵐ p ∂(mX.prod volume), ∀ n l : ℕ, (∀ k, e k l (wL (p.1, p.2 + -((n+1)*h.t))) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL (p.1, p.2 + -((n+1)*h.t))))) atTop (𝓝 (h.U (pr p.1) (p.2 + -((n+1)*h.t) + 2*l*h.t))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_shift (hE l) _
  have h2 : ∀ᵐ p ∂(mX.prod volume), ∀ n l k : ℕ, Q k (wL (p.1, p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t))) ≠ 0 ∧
      lg (N k) (Q k (wL (p.1, p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t)))) =
        Vk k (pr p.1) (p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t)) + κ k :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_shift (hQ k) _
  have h3 : ∀ᵐ p ∂(mX.prod volume), ∀ n l : ℕ, Tendsto (fun k => Vk k (pr p.1) (p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t))) atTop
      (𝓝 (V₀ (pr p.1) (p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t)))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_shift hV _
  have h4 : ∀ᵐ p ∂(mX.prod volume), ∀ n i j : ℕ, i < j → |p.2 + ((i:ℝ) + j - (n+1))*h.t| < h.t →
      (∀ᶠ k in atTop, fused (e k) (Q k) h.t i j (wL (p.1, p.2 + ((i:ℝ) + j - (n+1))*h.t - (i+j)*h.t)) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (fused (e k) (Q k) h.t i j (wL (p.1, p.2 + ((i:ℝ) + j - (n+1))*h.t - (i+j)*h.t)))) atTop
        (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) + j - (n+1))*h.t + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) (p.2 + ((i:ℝ) + j - (n+1))*h.t))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i < j
    · filter_upwards [ae_shift (hF i j hij) (((i:ℝ) + j - (n+1))*h.t)] with p hp _ using hp
    · exact ae_of_all _ fun p h' => absurd h' hij
  filter_upwards [h1, h2, h3, h4] with p a1 a2 a3 a4 h0 hy n hn
  refine ⟨N, κ, fun k l => e k l (wL (p.1, p.2 + -((n+1)*h.t))),
    fun k l => Q k (wL (p.1, p.2 + -((n+1)*h.t)) + ((2*(l:ℝ) - 1) * h.t : ℝ) * Complex.I), hN, fun k l => (a1 n l).1 k, fun k l => ?_, fun l _ => ?_, fun l _ _ => ?_, ?_⟩
  · beta_reduce
    rw [wL_add, add_assoc]; exact (a2 n l k).1
  · have := (a1 n l).2
    convert this using 3
    ring
  · have b1 := a3 n l
    have b2 : (p.2 + (2*(l:ℝ) - (n+2)) * h.t) = p.2 + (-((n+1)*h.t) + (2*(l:ℝ) - 1)*h.t) := by ring
    rw [b2]
    refine b1.congr fun k => ?_
    beta_reduce
    rw [wL_add, add_assoc, (a2 n l k).2]
    ring
  · intro i j hij
    have hlt : i < j := by omega
    have hs : |p.2 + ((i:ℝ) + j - (n+1))*h.t| < h.t := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast; rw [abs_lt]; constructor <;> nlinarith
      · push_cast; rw [abs_lt]; constructor <;> nlinarith
      · push_cast; rw [abs_lt]; constructor <;> nlinarith
    have b1 := a4 n i j hlt hs
    have b2 : p.2 + ((i:ℝ) + j - (n+1))*h.t - (i+j)*h.t = p.2 + -((n+1)*h.t) := by ring
    have b3 : p.2 + ((i:ℝ) + j - (n+1))*h.t + ((i:ℝ) - j)*h.t = p.2 + (2*(i:ℝ) - (n+1)) * h.t := by ring
    rw [b2, b3] at b1
    exact b1

/-- The property of Lemma 5.2 almost everywhere, from (3.15) and (5.2) almost everywhere. -/
theorem propagates_ae {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x) (hI : h.Momentum H I)
    (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x) (hU : ∀ x u, h.U x (-u) = h.U x u) (hVe : ∀ x u, V₀ x (-u) = V₀ x u)
    {sec : X → ℝ} (hsec : QuasiMeasurePreserving sec μ mX) (hps : ∀ x, pr (sec x) = x)
    (hL : ∀ᵐ p ∂(mX.prod volume), 0 < p.2 → p.2 < h.t → ∀ n, 2 ≤ n → h.SegLimits V₀ I n (pr p.1) p.2) :
    ∀ᵐ q ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), h.Propagates V₀ I q.1 q.2 := by
  have h1 : QuasiMeasurePreserving (Prod.map sec (id : ℝ → ℝ)) (μ.prod (volume.restrict (Ioo (0:ℝ) h.t))) (mX.prod volume) :=
    hsec.prodMap ⟨measurable_id.aemeasurable, by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous⟩
  have h2 : ∀ᵐ q ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), q.2 ∈ Ioo (0:ℝ) h.t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h1.ae hL, h2] with q hq hq2
  have h3 := hq hq2.1 hq2.2
  simp only [Prod.map_fst, Prod.map_snd, hps, id] at h3
  exact h.propagate_of_limits hH hp hI hK hU hVe hq2.1 hq2.2 h3

end Core

#print axioms segLimits_ae
#print axioms propagates_ae

end XXZ.AnnalsGibbs.TBA.Lim

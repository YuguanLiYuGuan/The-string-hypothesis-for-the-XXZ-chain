import Bridge.StepsSeq
import AnnalsGibbs.ClaudeTBAGapC20
import AnnalsGibbs.ClaudeTBACheckE

/-!
The limits of Section 5.2 along almost every sample sequence, Δ ≥ 1 (09_segments.tex:2-45, 10_axisroots.tex:5-40): the parts that
are common to Δ = 1 and Δ > 1.  The statements for the finite chains are in `StepsAxisSeg.lean`.

* `events_ae`, `rate_seq`: events with probabilities tending to zero, and Proposition 3.2 with its rate, along almost every
  sample sequence.
* `segLim_ae`, `near_ae`, `exponents_seq`: the limits of the normalized logarithms of h_l, Q_l, F_ij, Z_ij and a_L at almost every
  observation point (`Exponents`).
* `wrong_ae`: (5.6) at almost every point, from the property of Lemma 5.2.
* `edge_axis`: the limits of the normalized logarithms of the edge factors (eq:edge).
* `weak_line`, `weak_circ`: weak limits of conjugation invariant measures and of their potentials.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

/-! ### Events and rates along almost every sample sequence -/

section Sequence
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- Countably many events whose probabilities tend to zero: every subsequence has a further one such that, along it and along
each of its subsequences, for almost every sample sequence each event occurs only finitely often (09_segments.tex:37-42). -/
theorem events_ae {B : ℕ → ∀ L, Set (Ω L)} (hm : ∀ i L, MeasurableSet (B i L))
    (hB : ∀ i, Tendsto (fun L => P L (B i L)) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' →
      ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ (ψ' k))), ∀ i, ∀ᶠ k in atTop, ω k ∉ B i (φ (ψ (ψ' k))) := by
  let F : ℕ → ∀ L, Ω L → Set Unit := fun i L ω => {_x | ω ∈ B i L}
  have e : ∀ i L, (fun ω => (Measure.dirac ()) (F i L ω)) = (B i L).indicator 1 := fun i L => by
    funext ω
    by_cases hω : ω ∈ B i L <;> simp [F, hω]
  have h1 : ∀ i, Tendsto (fun L => ∫⁻ ω, (Measure.dirac ()) (F i L ω) ∂P L) atTop (𝓝 0) := fun i => by
    refine (hB i).congr fun L => ?_
    rw [e i L, lintegral_indicator_one (hm i L)]
  obtain ⟨ψ, hψ, h2⟩ := extract_two_pow P h1 hφ
  refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
  have h3 := product_ae P (m := Measure.dirac ()) (F := F) (ψ := fun k => φ (ψ (ψ' k)))
    (fun i L => by rw [e i L]; exact measurable_one.indicator (hm i L)) fun n =>
      (Finset.sum_le_sum_of_subset (Finset.range_mono (hψ'.id_le n))).trans ((h2 (ψ' n)).trans
        (pow_le_pow_right_of_le_one' (by simp) (hψ'.id_le n)))
  filter_upwards [h3] with ω hω
  rw [ae_dirac_eq] at hω
  exact hω

variable [∀ L, DiscreteMeasurableSpace (Ω L)]

/-- **Proposition 3.2 along almost every sample sequence**: at every point ζ of the strip without the excluded lines and for every
D ≥ 2 there are C and γ > 0 with |p_D(ζ) - 1| ≤ Ce^{-γL} for all large members L of the sequence. -/
theorem rate_seq {t : ℝ} {E : Set ℝ} (hE : IsClosed E) {hh : ℕ → ℕ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hR : ∀ D : ℕ, 2 ≤ D → RateP P t 0 t E hh F D) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' →
      ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ (ψ' k))), ∀ D : ℕ, 2 ≤ D → ∀ ζ ∈ offLines t E, ∃ C γ : ℝ, 0 < γ ∧
        ∀ᶠ k in atTop, ‖relP (hh (φ (ψ (ψ' k)))) (F (φ (ψ (ψ' k))) (ω k)) 0 D (shiftD t 0 D ζ) - 1‖ ≤
          C * Real.exp (-(γ * (φ (ψ (ψ' k)) : ℕ))) := by
  have : LocallyCompactSpace (offLines t E) := (offLines_open t hE).locallyCompactSpace
  obtain ⟨K, hK, hKU⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace (offLines t E))
  choose C γ hγ hT using fun D n => hR (D+2) (by omega) (K n) (hK n) (hKU ▸ subset_iUnion K n)
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℕ × ℕ)
  obtain ⟨ψ, hψ, h1⟩ := events_ae P (fun _ _ => MeasurableSet.of_discrete) (fun i => hT (u i).1 (u i).2) hφ
  refine ⟨ψ, hψ, fun ψ' hψ' => (h1 ψ' hψ').mono fun ω hω D hD ζ hζ => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [← hKU] at hζ
  obtain ⟨n, hn⟩ := mem_iUnion.1 hζ
  obtain ⟨i, hi⟩ := hu (d, n)
  refine ⟨C d n, γ d n, hγ d n, (hω i).mono fun k hk => ?_⟩
  have h2 := not_not.1 hk
  rw [hi] at h2
  exact h2 ζ hn
end Sequence

/-- The numbers Q_l = Q(w + (2l-1)η), η = it, of (eq:finite). -/
def vert (Q : ℂ → ℂ) (t : ℝ) (w : ℂ) (l : ℕ) : ℂ := Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ) {mX : Measure ℝ} [SFinite mX] {pr : ℝ → X} {I : ℕ → X → ℝ → ℝ} {V₀ : X → ℝ → ℝ}

/-- (5.6) at almost every point, with y_{n₀} = y and y_{n+1} = t - y_n, from the property of Lemma 5.2 at almost every point. -/
theorem wrong_ae {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x) (hI : h.Momentum H I)
    (hP : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), h.Propagates V₀ I p.1 p.2) :
    ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), ∀ n₀ : ℕ, 1 ≤ n₀ → h.E V₀ I n₀ p.1 p.2 ≠ 0 → ∀ n : ℕ, n₀ + 2 ≤ n →
      V₀ p.1 (n*h.t + h.alt n₀ n p.2) - V₀ p.1 (n*h.t - h.alt n₀ n p.2) =
        I (n+1) p.1 (h.alt n₀ n p.2) + h.G I n p.1 (h.alt n₀ n p.2) := by
  filter_upwards [hP, Axis.ae_reflect hP, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 h.t) measurableSet_Ioo)] with p a1 a2 a3 n₀ hn₀ hE n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : |h.alt n₀ (n₀ + 2 + k) p.2| < h.t := by
    rcases h.alt_mem n₀ (n₀ + 2 + k) p.2 with e | e <;> rw [e, abs_lt] <;> constructor <;> linarith [a3.1, a3.2]
  have h2 := h.I_add_G hH hI (n₀ + k) p.1 h1
  rw [show n₀ + k + 3 = n₀ + 2 + k + 1 by ring, show n₀ + k + 2 = n₀ + 2 + k by ring] at h2
  rw [h.wrong_branch hH hp hI a3.1 a3.2 a1 a2 hn₀ hE k, h2]

/-- The limits of the normalized logarithms of h_l, Q_l and Z_{0,n+1} at almost every point, for given samples. -/
theorem segLim_ae {Vk : ℕ → X → ℝ → ℝ} {N κ : ℕ → ℝ} {e : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ} (hN : Tendsto N atTop atTop)
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ k, e k l (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    (hQ : ∀ k, ∀ᵐ p ∂(mX.prod volume), Q k (wL p) ≠ 0 ∧ lg (N k) (Q k (wL p)) = Vk k (pr p.1) p.2 + κ k)
    (hV : ∀ᵐ p ∂(mX.prod volume), Tendsto (fun k => Vk k (pr p.1) p.2) atTop (𝓝 (V₀ (pr p.1) p.2)))
    (hF : ∀ i j : ℕ, i < j → ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t →
      Lm N (fun k => fused (e k) (Q k) h.t i j (wL (p.1, p.2 - (i+j)*h.t)))
        (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)) (hVe : ∀ x u, V₀ x (-u) = V₀ x u) :
    ∀ᵐ p ∂(mX.prod volume), 0 < p.2 → p.2 < h.t → ∀ n : ℕ, 1 ≤ n →
      let w := wL (p.1, p.2 - (n+1)*h.t)
      (∀ k l, e k l w ≠ 0) ∧ (∀ k l, vert (Q k) h.t w l ≠ 0) ∧
        Lm N (fun k => Zl (fun l => e k l w) (vert (Q k) h.t w) 0 (n+1)) (h.E V₀ I n (pr p.1) p.2) ∧
        (2 ≤ n → h.SegLim N κ (fun k l => e k l w) (fun k => vert (Q k) h.t w) V₀ I n (pr p.1) p.2) := by
  have ht := h.t_pos
  have h1 : ∀ᵐ p ∂(mX.prod volume), ∀ n l : ℕ, (∀ k, e k l (wL (p.1, p.2 - (n+1)*h.t)) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL (p.1, p.2 - (n+1)*h.t)))) atTop (𝓝 (h.U (pr p.1) (p.2 - (n+1)*h.t + 2*l*h.t))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => by simpa only [← sub_eq_add_neg] using ae_shift (hE l) (-((n+1)*h.t))
  have e1 : ∀ (n l : ℕ) (x y : ℝ), wL (x, y - (n+1)*h.t) + ((2*(l:ℝ) - 1) * h.t : ℝ) * Complex.I =
      wL (x, y + (2*(l:ℝ) - (n+2)) * h.t) := fun n l x y => by rw [wL_add]; congr 2; ring
  have h2 : ∀ᵐ p ∂(mX.prod volume), ∀ n l k : ℕ, Q k (wL (p.1, p.2 + (2*(l:ℝ) - (n+2)) * h.t)) ≠ 0 ∧
      lg (N k) (Q k (wL (p.1, p.2 + (2*(l:ℝ) - (n+2)) * h.t))) = Vk k (pr p.1) (p.2 + (2*(l:ℝ) - (n+2)) * h.t) + κ k :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_shift (hQ k) _
  have h3 : ∀ᵐ p ∂(mX.prod volume), ∀ n l : ℕ, Tendsto (fun k => Vk k (pr p.1) (p.2 + (2*(l:ℝ) - (n+2)) * h.t)) atTop
      (𝓝 (V₀ (pr p.1) (p.2 + (2*(l:ℝ) - (n+2)) * h.t))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_shift hV _
  have h4 : ∀ᵐ p ∂(mX.prod volume), ∀ n i j : ℕ, i < j → |p.2 + ((i:ℝ) + j - (n+1))*h.t| < h.t →
      Lm N (fun k => fused (e k) (Q k) h.t i j (wL (p.1, p.2 + ((i:ℝ) + j - (n+1))*h.t - (i+j)*h.t)))
        (h.U (pr p.1) (p.2 + ((i:ℝ) + j - (n+1))*h.t + ((i:ℝ) - j)*h.t) +
          I (j-i) (pr p.1) (p.2 + ((i:ℝ) + j - (n+1))*h.t)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i < j
    · filter_upwards [ae_shift (hF i j hij) (((i:ℝ) + j - (n+1))*h.t)] with p hp _ using hp
    · exact ae_of_all _ fun p h' => absurd h' hij
  filter_upwards [h1, h2, h3, h4] with p a1 a2 a3 a4 h0 hy n hn w
  have hq0 : ∀ k l, vert (Q k) h.t w l ≠ 0 := fun k l => by
    unfold vert; rw [e1]; exact (a2 n l k).1
  have le : ∀ l : ℕ, Tendsto (fun k => lg (N k) (e k l w)) atTop (𝓝 (h.U (pr p.1) (p.2 + (2*(l:ℝ) - (n+1)) * h.t))) := fun l => by
    have := (a1 n l).2
    rwa [show p.2 - (n+1)*h.t + 2*l*h.t = p.2 + (2*(l:ℝ) - (n+1)) * h.t by ring] at this
  have lq : ∀ l : ℕ, Tendsto (fun k => lg (N k) (vert (Q k) h.t w l) - κ k) atTop
      (𝓝 (V₀ (pr p.1) (p.2 + (2*(l:ℝ) - (n+2)) * h.t))) := fun l => (a3 n l).congr fun k => by
    unfold vert; rw [e1, (a2 n l k).2, add_sub_cancel_right]
  have lF : ∀ i j : ℕ, i < j → |p.2 + ((i:ℝ) + j - (n+1))*h.t| < h.t →
      Lm N (fun k => Fu (fun l => e k l w) (vert (Q k) h.t w) i j)
        (h.U (pr p.1) (p.2 + (2*(i:ℝ) - (n+1)) * h.t) + I (j-i) (pr p.1) (p.2 + ((i:ℝ) + j - (n+1))*h.t)) := fun i j hij hs => by
    have b1 := a4 n i j hij hs
    rw [show p.2 + ((i:ℝ) + j - (n+1))*h.t - (i+j)*h.t = p.2 - (n+1)*h.t by ring,
      show p.2 + ((i:ℝ) + j - (n+1))*h.t + ((i:ℝ) - j)*h.t = p.2 + (2*(i:ℝ) - (n+1)) * h.t by ring] at b1
    exact b1
  refine ⟨fun k l => (a1 n l).1 k, hq0, ?_, fun _ => ⟨hN, fun k l => (a1 n l).1 k, hq0, fun l _ => le l, fun l _ _ => lq l, ?_⟩⟩
  · refine h.Z_exponent (κ := κ) hVe (fun k l => (a1 n l).1 k) hq0 ?_ ?_ ?_ ?_
    · have := le 0
      rwa [show p.2 + (2*((0:ℕ):ℝ) - (n+1)) * h.t = p.2 - (n+1)*h.t by push_cast; ring] at this
    · have := lq 1
      rwa [show p.2 + (2*((1:ℕ):ℝ) - (n+2)) * h.t = p.2 - n*h.t by push_cast; ring] at this
    · have := lq (n+1)
      rwa [show p.2 + (2*((n+1:ℕ):ℝ) - (n+2)) * h.t = p.2 + n*h.t by push_cast; ring] at this
    · have := lF 0 (n+1) (by omega) (by push_cast; rw [abs_lt]; constructor <;> nlinarith)
      rwa [show p.2 + (2*((0:ℕ):ℝ) - (n+1)) * h.t = p.2 - (n+1)*h.t by push_cast; ring,
        show p.2 + (((0:ℕ):ℝ) + ((n+1:ℕ):ℝ) - (n+1)) * h.t = p.2 by push_cast; ring, Nat.sub_zero] at this
  · intro i j hij
    refine lF i j (by omega) ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · push_cast; rw [abs_lt]; constructor <;> nlinarith
    · push_cast; rw [abs_lt]; constructor <;> nlinarith
    · push_cast; rw [abs_lt]; constructor <;> nlinarith
/-- p_{0D} = 1 + O(e^{-γN}) at almost every point of the strip, for given samples (Proposition 3.2). -/
theorem near_ae {a : ℕ → ℕ} {ρ : ℕ} (hρ : 0 < ρ) {E : Set ℝ} (hE0 : mX E = 0) {e : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
    {F : ℕ → ℕ → ℕ → ℂ → ℂ} (hX : ∀ k, HolExt (e k) (Q k) h.t E (F k)) (hQ : ∀ k, ∀ᵐ p ∂(mX.prod volume), Q k (wL p) ≠ 0)
    (hR : ∀ D : ℕ, 2 ≤ D → ∀ ζ ∈ offLines h.t E, ∃ C γ : ℝ, 0 < γ ∧
      ∀ᶠ k in atTop, ‖relP (e k) (F k) 0 D (shiftD h.t 0 D ζ) - 1‖ ≤ C * Real.exp (-(γ * (a k : ℕ)))) :
    ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t → ∀ D : ℕ, 2 ≤ D → ∃ γ : ℝ, 0 < γ ∧ NearOne (fun k => ((ρ * a k : ℕ) : ℝ)) γ fun k =>
      Seg.p (fun l => e k l (wL (p.1, p.2 - D*h.t))) (vert (Q k) h.t (wL (p.1, p.2 - D*h.t))) 0 D := by
  have h1 : ∀ᵐ p ∂(mX.prod volume), ∀ D l k : ℕ, Q k (wL (p.1, p.2 + (2*(l:ℝ) - 1 - D) * h.t)) ≠ 0 :=
    ae_all_iff.2 fun D => ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_shift (hQ k) _
  have h2 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), p.1 ∉ E :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hE0)
  filter_upwards [h1, h2] with p a1 a2 hy D hD
  have e0 : ∀ y : ℝ, (wL (p.1, y)).re = p.1 := fun y => by simp [wL]
  obtain ⟨C, γ, hγ, h3⟩ := hR D hD (wL p) ⟨by simpa [wL] using hy, by rw [show p = (p.1, p.2) from rfl, e0]; exact a2⟩
  have e1 : shiftD h.t 0 D (wL p) = wL (p.1, p.2 - D*h.t) := by unfold shiftD wL; push_cast; ring
  have hq : ∀ k l, vert (Q k) h.t (wL (p.1, p.2 - D*h.t)) l ≠ 0 := fun k l => by
    unfold vert
    rw [wL_add, show p.2 - D*h.t + (2*(l:ℝ) - 1)*h.t = p.2 + (2*(l:ℝ) - 1 - D) * h.t by ring]
    exact a1 D l k
  refine ⟨γ/ρ, by positivity, C, h3.mono fun k hk => ?_⟩
  have e2 : γ/ρ * ((ρ * a k : ℕ) : ℝ) = γ * (a k : ℕ) := by push_cast; field_simp
  rw [e1] at hk
  rw [e2]
  have e3 := (hX k).eq 0 D (by omega) _ (by rw [e0]; exact a2) (hq k)
  have e4 := (hX k).eq (0+1) (D+1) (by omega) _ (by rw [e0]; exact a2) (hq k)
  unfold relP at hk
  rw [e3, e4] at hk
  exact hk

/-- The limits in the proof of Lemma 5.2 (10_axisroots.tex:9-19, 25-27) at the point (x,y) for the segment (0,n+1) and the
values H_l = h_l(w), q_l = Q_l(w) of a sequence of samples: ξ = 0 and a_L = p_{0n} - 1; [Z_{0,n+1}] → E_n(y); for n ≥ 2 the limits
(3.15), (5.2) at this point, [a_L] → -G_n(y), [Z_{0n}] → -E_{n-1}(t-y), and p_{0n} = 1 + O(e^{-γN}) with 0 < γ ≤ G_n(y). -/
def Exponents (N κ : ℕ → ℝ) (H q : ℕ → ℕ → ℂ) (V : X → ℝ → ℝ) (I : ℕ → X → ℝ → ℝ) (n : ℕ) (x : X) (y : ℝ) : Prop :=
  (∀ k, xi (H k) (q k) 0 n (n+1) = 0 ∧ aL (H k) (q k) 0 n (n+1) = Seg.p (H k) (q k) 0 n - 1) ∧
  Lm N (fun k => Zl (H k) (q k) 0 (n+1)) (h.E V I n x y) ∧
  (2 ≤ n → h.SegLim N κ H q V I n x y ∧ Lm N (fun k => aL (H k) (q k) 0 n (n+1)) (-h.G I n x y) ∧
    Lm N (fun k => Zl (H k) (q k) 0 n) (-h.E V I (n-1) x (h.t - y)) ∧
    ∃ γ : ℝ, 0 < γ ∧ NearOne N γ (fun k => Seg.p (H k) (q k) 0 n) ∧ γ ≤ h.G I n x y)

variable {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I) (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x)
  (hU : ∀ x u, h.U x (-u) = h.U x u)
include hH hI hK hU

/-- The limits `Exponents` along almost every sample sequence, for every limit V₀ of the potentials along a subsequence. -/
theorem exponents_seq [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)] {ρ : ℕ} (hρ : 0 < ρ)
    {E : Set ℝ} (hEc : IsClosed E) (hE0 : mX E = 0) {e : ℕ → ℕ → ℂ → ℂ} {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    {Vr : ∀ L, Ω L → X → ℝ → ℝ} {κr : ∀ L, Ω L → ℝ}
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ L, e L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg ((ρ * L : ℕ) : ℝ) (e L l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    (hQ : ∀ L ω, ∀ᵐ p ∂(mX.prod volume), Q L ω (wL p) ≠ 0 ∧
      lg ((ρ * L : ℕ) : ℝ) (Q L ω (wL p)) = Vr L ω (pr p.1) p.2 + κr L ω)
    (hX : ∀ L ω, HolExt (e L) (Q L ω) h.t E (F L ω)) (hR : ∀ D : ℕ, 2 ≤ D → RateP P h.t 0 h.t E e F D)
    (hF : LimitAB h P I pr mX (fun L => ((ρ * L : ℕ) : ℝ)) fun L ω => fused (e L) (Q L ω) h.t) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)), ∀ (χ : ℕ → ℕ) (V₀ : X → ℝ → ℝ), StrictMono χ →
      (∀ x u, V₀ x (-u) = V₀ x u) →
      (∀ᵐ p ∂(mX.prod volume), Tendsto (fun k => Vr (φ (ψ (χ k))) (ω (χ k)) (pr p.1) p.2) atTop (𝓝 (V₀ (pr p.1) p.2))) →
      ∀ᵐ p ∂(mX.prod volume), 0 < p.2 → p.2 < h.t → ∀ n : ℕ, 1 ≤ n →
        Exponents h (fun k => ((ρ * φ (ψ (χ k)) : ℕ) : ℝ)) (fun k => κr (φ (ψ (χ k))) (ω (χ k)))
          (fun k l => e (φ (ψ (χ k))) l (wL (p.1, p.2 - (n+1)*h.t)))
          (fun k => vert (Q (φ (ψ (χ k))) (ω (χ k))) h.t (wL (p.1, p.2 - (n+1)*h.t))) V₀ I n (pr p.1) p.2 := by
  obtain ⟨ψ₁, hψ₁, h1⟩ := rate_seq P hEc hR hφ
  obtain ⟨ψ₂, hψ₂, h2⟩ := axis_limits_product h P hF (hφ.comp hψ₁)
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  filter_upwards [h1 ψ₂ hψ₂, h2] with ω a1 a2 χ V₀ hχ hVe hV
  have hs : StrictMono fun k => φ (ψ₁ (ψ₂ (χ k))) := hφ.comp (hψ₁.comp (hψ₂.comp hχ))
  have hN : Tendsto (fun k => ((ρ * φ (ψ₁ (ψ₂ (χ k))) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_id.const_mul_atTop' hρ).comp hs.tendsto_atTop)
  have b1 := segLim_ae h (V₀ := V₀) (I := I) (κ := fun k => κr (φ (ψ₁ (ψ₂ (χ k)))) (ω (χ k))) hN
    (fun l => (hE l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hs.tendsto_atTop⟩)
    (fun k => hQ (φ (ψ₁ (ψ₂ (χ k)))) (ω (χ k))) hV
    (fun i j hij => a2.mono fun p hp hy =>
      ⟨hχ.tendsto_atTop.eventually (hp i j hij hy).1, (hp i j hij hy).2.comp hχ.tendsto_atTop⟩) hVe
  have b2 := near_ae h (a := fun k => φ (ψ₁ (ψ₂ (χ k)))) hρ hE0 (fun k => hX (φ (ψ₁ (ψ₂ (χ k)))) (ω (χ k)))
    (fun k => (hQ (φ (ψ₁ (ψ₂ (χ k)))) (ω (χ k))).mono fun p hp => hp.1) fun D hD ζ hζ => by
      obtain ⟨C, γ, hγ, h3⟩ := a1 D hD ζ hζ
      exact ⟨C, γ, hγ, hχ.tendsto_atTop.eventually h3⟩
  filter_upwards [b1, ae_shift b2 (-h.t)] with p c1 c2 h0 hy n hn
  obtain ⟨d1, d2, d3, d4⟩ := c1 h0 hy n hn
  refine ⟨fun k => Axis.Heights.last_step (d2 k) (d1 k) (by omega), d3, fun h2n => ?_⟩
  have d5 := d4 h2n
  obtain ⟨-, d6, d7⟩ := h.three_exponents hH hI hK hU hVe h0 hy h2n d5
  obtain ⟨γ, hγ, d8⟩ := c2 (by rw [abs_lt]; constructor <;> linarith) n h2n
  rw [show p.2 + -h.t - n*h.t = p.2 - (n+1)*h.t by ring] at d8
  exact ⟨d5, d6, d7, γ, hγ, d8, h.G_ge_of hH hI hK hU hVe h0 hy h2n d5 d8⟩
end Axis

section Edge
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ) {mX : Measure ℝ} [SFinite mX] {pr : ℝ → X}

/-- The normalized logarithms of the edge factors (eq:edge) tend to log|𝗌(u_l)|, u_l = w/2 + lη, at almost every point. -/
theorem edge_axis (hmX : mX ≪ volume) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0)
    (hc0 : c 0 ≠ 0) (hs1 : ∃ v, s v ≠ 0) (hL : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*η)‖ = h.U (pr w.re) (w.im + 2*l*h.t))
    (e : Lim.Ends) (l : ℕ) : ∀ᵐ p ∂(mX.prod volume), (∀ L, e.h s c η L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg ((e.r * L : ℕ) : ℝ) (e.h s c η L l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))) := by
  have h1 : ∀ᵐ p : ℝ × ℝ, s (wL p/2 + l*η) ≠ 0 := by
    obtain ⟨v, hv⟩ := hs1
    refine entire_ae (F := fun w => s (w/2 + l*η)) (hs.comp (by fun_prop)) ⟨2*(v - l*η), ?_⟩
    rwa [show 2*(v - l*η)/2 + l*η = v by ring]
  have h2 := (edge_ae e.tendsto_rL (e.c₀_ae (η := η) hs hc hs0 hc0 hs1) l).and h1
  have h3 : mX.prod (volume : Measure ℝ) ≪ (volume : Measure (ℝ × ℝ)) := hmX.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [h3.ae_le h2] with p hp
  have h4 := edge_lim e.tendsto_rL hp.2 hp.1.1 hp.1.2
  simp only [← e.h_eq] at h4
  refine ⟨h4.1, ?_⟩
  have h5 := h4.2
  rw [hL (wL p) l] at h5
  simpa [wL] using h5
end Edge

/-! ### Weak limits of the root measures -/

section Weak
open scoped LogQuad

theorem rootM_conj {E : Type*} [MeasurableSpace E] {n : ℕ} (N : ℕ) {r : Fin n → E} {c : E → E} (hc : Measurable c)
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = c (r i)) : (rootM N r).map c = rootM N r := by
  obtain ⟨σ, hσ⟩ := hr
  rw [rootM_map _ _ hc, ← rootM_perm N r σ]
  congr 1
  exact (funext hσ).symm

/-- A weak limit on the sphere of conjugation invariant measures whose masses tend to ν is conjugation invariant and has mass ν,
and along a subsequence the potentials converge almost everywhere (09_segments.tex:2-4, 23-36, Δ = 1). -/
theorem weak_line {M : ℕ → FiniteMeasure (OnePoint ℂ)}
    (hc : ∀ k, (M k : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = M k) {ν : ℝ}
    (hm : Tendsto (fun k => (M k : Measure (OnePoint ℂ)).real univ) atTop (𝓝 ν)) {μ : FiniteMeasure (OnePoint ℂ)}
    (hμ : Tendsto M atTop (𝓝 μ)) :
    (μ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = μ ∧ (μ : Measure (OnePoint ℂ)).real univ = ν ∧
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VL (M (θ k)) p.1 p.2) atTop (𝓝 (VL μ p.1 p.2)) := by
  obtain ⟨θ, m₀, hθ, h1, h2, h3, h4⟩ := comp_line hc hm
  obtain rfl : m₀ = μ := tendsto_nhds_unique h1 (hμ.comp hθ.tendsto_atTop)
  exact ⟨h2, h3, θ, hθ, h4⟩

/-- `weak_line` on the cylinder with its two ends, Δ > 1; the potentials converge at almost every x + iy, 0 < x ≤ 2π. -/
theorem weak_circ {M : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (M k)] (hc : ∀ k, (M k).map conjCyl = M k) {ν : ℝ}
    (hm : Tendsto (fun k => (M k).real univ) atTop (𝓝 ν)) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hμ : Tendsto (fun k => sph (M k)) atTop (𝓝 (sph μ))) :
    μ.map conjCyl = μ ∧ μ.real univ = ν ∧ ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)),
        Tendsto (fun k => VC (M (θ k)) (p.1 : Circ) p.2) atTop (𝓝 (VC μ (p.1 : Circ) p.2)) := by
  obtain ⟨θ, m₀, hm₀, hθ, h1, h2, h3, h4⟩ := comp_circ hc hm
  have h0 : sph m₀ = sph μ := tendsto_nhds_unique h1 (hμ.comp hθ.tendsto_atTop)
  have h5 : m₀.map zeta = μ.map zeta :=
    congrArg (fun x : FiniteMeasure (OnePoint ℂ) => (x : Measure (OnePoint ℂ))) h0
  obtain rfl : m₀ = μ := by
    rw [← Raw.zeta_embedding.comap_map m₀, h5, Raw.zeta_embedding.comap_map]
  refine ⟨h2, h3, θ, hθ, ?_⟩
  have h6 : MeasurePreserving (Prod.map (fun x : ℝ => (x : Circ)) (id : ℝ → ℝ)) ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume)
      ((volume : Measure Circ).prod volume) := by
    have h7 := AddCircle.measurePreserving_mk (2*π) 0
    rw [zero_add] at h7
    exact h7.prod (MeasurePreserving.id _)
  exact h6.quasiMeasurePreserving.ae h4
end Weak

#print axioms edge_axis
#print axioms weak_line
#print axioms weak_circ
#print axioms events_ae
#print axioms rate_seq
#print axioms segLim_ae
#print axioms wrong_ae
#print axioms near_ae
#print axioms exponents_seq
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

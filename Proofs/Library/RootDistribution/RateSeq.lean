import Original56.EdgePt
import Bridge.StepsAxisLim
import Bridge.StepsNorm
import Bridge.StepsChildren

/-!
Proposition 3.2 along almost every sample sequence, on neighbourhoods of the points (x₀,s₀), Δ = cos πα with 0 < α ≤ 1/2
(13b_precision.tex:91-120, the input "Proposition 3.2 gives |p_ij - 1| ≤ Ke^{-γrL}").

`bound_compact`: exponential bounds in probability on compact sets hold along almost every sample sequence with one rate on every
compact set.  `near_plane`: if (i,j) is a strict segment at (x₀,s₀), then p_ij = 1 + O(e^{-γrL}) with one γ > 0 at almost all
points near (x₀,s₀).  `cstar_seq`: at the last row J of a rational angle, |C_*/h_0| ≤ Ce^{-γrL} at almost all points near (x₀,s₀),
|s₀| < πc_J.  `seg_p_at`, `cstar_at`: the numbers p_ij and C_*/h_0 on the vertical line x + i(π+s) + 2πiαℤ in terms of the
functions of Proposition 3.2 on the strips |Im ζ| < πc_r.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original

/-- A statement that holds almost everywhere near every point of a set S holds at almost every point of S. -/
theorem ae_of_near {S : Set (ℝ × ℝ)} {P : ℝ × ℝ → Prop}
    (h : ∀ x ∈ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ p : ℝ × ℝ, dist p x < ε → P p) : ∀ᵐ p : ℝ × ℝ, p ∈ S → P p := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxS : x ∈ S := by by_contra h2; exact hx fun h3 => absurd h3 h2
  obtain ⟨ε, hε, h1⟩ := h x hxS
  refine ⟨_, mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hε)) ?_, ae_iff.1 h1⟩
  rintro p ⟨h2, h3⟩ h4
  exact h2 fun _ => h4 (Metric.mem_ball.1 h3)

section RateSeq
open Lim Seg Plane Ang Inv Har Bridge.Steps

/-- Bounds Ce^{-γL} on compact sets with probability tending to one, for countably many functions G_i on open sets U_i, hold for
all large members of almost every sample sequence, on every compact subset of U_i with one C and one γ > 0. -/
theorem bound_compact {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]
    [∀ L, DiscreteMeasurableSpace (Ω L)] {ι : Type*} [Countable ι] [Nonempty ι] {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {G : ι → ∀ L, Ω L → ℂ → ℂ} (hG : ∀ i, ∀ K : Set ℂ, IsCompact K → K ⊆ U i → ∃ C γ : ℝ, 0 < γ ∧
      Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, ‖G i L ω ζ‖ ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ (ψ' k))),
      ∀ i, ∀ K : Set ℂ, IsCompact K → K ⊆ U i → ∃ C γ : ℝ, 0 < γ ∧
        ∀ᶠ k in atTop, ∀ ζ ∈ K, ‖G i (φ (ψ (ψ' k))) (ω k) ζ‖ ≤ C * Real.exp (-(γ * (φ (ψ (ψ' k)) : ℕ))) := by
  have hc : ∀ i, ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n) ∧ K n ⊆ U i) ∧ ∀ K' : Set ℂ, IsCompact K' → K' ⊆ U i → ∃ n, K' ⊆ K n :=
      fun i => by
    have : LocallyCompactSpace (U i) := (hU i).locallyCompactSpace
    let E := CompactExhaustion.choice (U i)
    refine ⟨fun n => Subtype.val '' E n, fun n => ⟨(E.isCompact n).image continuous_subtype_val, ?_⟩, fun K' h1 h2 => ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      exact y.2
    · have h3 : IsCompact (Subtype.val ⁻¹' K' : Set (U i)) :=
        (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact h2)).2 h1
      obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact h3
      exact ⟨n, fun z hz => ⟨⟨z, h2 hz⟩, hn hz, rfl⟩⟩
  choose K hK hKs using hc
  choose C γ hγ hT using fun i n => hG i (K i n) (hK i n).1 (hK i n).2
  obtain ⟨u, hu⟩ := exists_surjective_nat (ι × ℕ)
  obtain ⟨ψ, hψ, h1⟩ := events_ae P (fun _ _ => MeasurableSet.of_discrete) (fun j => hT (u j).1 (u j).2) hφ
  refine ⟨ψ, hψ, fun ψ' hψ' => (h1 ψ' hψ').mono fun ω hω i K' h2 h3 => ?_⟩
  obtain ⟨n, hn⟩ := hKs i K' h2 h3
  obtain ⟨j, hj⟩ := hu (i, n)
  refine ⟨C i n, γ i n, hγ i n, (hω j).mono fun k hk ζ hζ => ?_⟩
  have h4 := not_not.1 hk
  rw [hj] at h4
  exact h4 ζ (hn hζ)

/-- A closed ball around x₀ + iy₀ in an open set contains x + i(y₀+s-s₀) for all (x,s) near (x₀,s₀). -/
theorem ball_line {U : Set ℂ} (hU : IsOpen U) {x₀ y₀ : ℝ} (h : wL (x₀, y₀) ∈ U) (s₀ : ℝ) : ∃ (K : Set ℂ) (ε : ℝ),
    IsCompact K ∧ K ⊆ U ∧ 0 < ε ∧ ∀ p : ℝ × ℝ, dist p (x₀, s₀) < ε → wL (p.1, y₀ + (p.2 - s₀)) ∈ K := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds h)
  refine ⟨_, ε/2, isCompact_closedBall _ _, h1, by positivity, fun p hp => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (wL (p.1, y₀ + (p.2 - s₀)) - wL (x₀, y₀)).re = p.1 - x₀ := by simp [wL]
  have e2 : (wL (p.1, y₀ + (p.2 - s₀)) - wL (x₀, y₀)).im = p.2 - s₀ := by simp [wL]
  rw [e1, e2]
  linarith [hp.1, hp.2]
end RateSeq

/-! ### The vertical line and the strips of the rows -/
section Shift
open Lim Seg Plane Ang Inv Har
variable {t : ℝ} {e k : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}

/-- p_ij on the line w + 2iηℤ is p_{0,j-i} at w + 2iη; the factors of the edges cancel. -/
theorem relP_tr (he : EdgeP t e k) (i D : ℕ) {w : ℂ} (hk : k i w ≠ 0) : relP e (fused e Q t) i (i+D) w =
    relP e (fused e Q t) 0 D (w + (2 * i * t : ℝ) * Complex.I) := by
  have h1 := fused_tr (Q := Q) he i 0 D w
  have h2 := fused_tr (Q := Q) he i 1 (D+1) w
  have h3 := he.tr i 0 w
  have h4 := he.tr i D w
  rw [Nat.zero_add, Nat.add_comm D i] at h1
  rw [Nat.add_comm 1 i, show D + 1 + i = i + D + 1 by omega] at h2
  rw [Nat.zero_add] at h3
  rw [Nat.add_comm D i] at h4
  unfold relP
  rw [h1, h2, h3, h4, mul_mul_mul_comm, mul_mul_mul_comm (k i w) (e 0 _), mul_div_mul_left _ _ (mul_ne_zero hk hk)]

/-- F_ij(w+2πi) = ςF_ij(w) with the sign ς of the edge factors. -/
theorem fused_two_pi {ς : ℂ} (h2 : ∀ l w, e l (w + (2 * π : ℝ) * Complex.I) = ς * e l w)
    (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (i j : ℕ) (w : ℂ) :
    fused e Q t i j (w + (2 * π : ℝ) * Complex.I) = ς * fused e Q t i j w := by
  obtain ⟨ς', h3, h4⟩ := hQ
  unfold fused
  have e1 : (fun l : ℕ => Q (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => ς' * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l; rw [← h4]; congr 1; ring
  rw [e1, Fu_sign _ _ h3]
  simp only [h2]
  rw [Fu_mul]

/-- p_ij has the period 2πi. -/
theorem relP_per (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (i j : ℕ) (w : ℂ)
    (n : ℤ) : relP e (fused e Q t) i j (w + n * ((2 * π : ℝ) * Complex.I)) = relP e (fused e Q t) i j w := by
  obtain ⟨ς, h1, h2⟩ := he.per
  have h0 : ς ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  refine (Function.Periodic.int_mul (f := relP e (fused e Q t) i j) (c := ((2 * π : ℝ) : ℂ) * Complex.I) (fun w => ?_) n) w
  unfold relP
  rw [fused_two_pi h2 hQ, fused_two_pi h2 hQ, h2, h2, mul_mul_mul_comm, mul_mul_mul_comm ς (e i w),
    mul_div_mul_left _ _ (mul_ne_zero h0 h0)]

/-- C_*/h_0 has the period 2πi. -/
theorem cstar_per (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (i j : ℕ) (w : ℂ)
    (n : ℤ) : fused e Q t i j (w + n * ((2 * π : ℝ) * Complex.I)) / e 0 (w + n * ((2 * π : ℝ) * Complex.I)) =
      fused e Q t i j w / e 0 w := by
  obtain ⟨ς, h1, h2⟩ := he.per
  have h0 : ς ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  refine (Function.Periodic.int_mul (f := fun w => fused e Q t i j w / e 0 w) (c := ((2 * π : ℝ) : ℂ) * Complex.I)
    (fun w => ?_) n) w
  change fused e Q t i j _ / e 0 _ = _
  rw [fused_two_pi h2 hQ, h2, mul_div_mul_left _ _ h0]

variable {α : ℝ} {F : ℕ → ℕ → ℂ → ℂ} {x y s : ℝ} {r i : ℕ} {n : ℤ}

/-- The point w = x + iy + iφ_D - Dη of the row r. -/
theorem wP_shiftD (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : wP α r p = shiftD (π*α) (Ang.phD α r) (dimR α r) (wL p) := by
  unfold wP shiftD wL dimR
  push_cast
  ring

theorem wP_re (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : (wP α r p).re = p.1 := by simp [wP_shiftD, shiftD, wL]

/-- The holomorphic extension F_ij at the points of the row r where no Q_l vanishes. -/
theorem ext_wP (hX : HolExt e Q (π*α) {0} F) (hx : x ≠ 0) (hq : ∀ u : ℝ, Q (wL (x, u)) ≠ 0) {a b : ℕ} (hab : a < b) :
    F a b (wP α r (x, y)) = fused e Q (π*α) a b (wP α r (x, y)) := by
  refine hX.eq a b hab _ (by rw [wP_re]; exact hx) fun l => ?_
  have e1 : wP α r (x, y) = wL (x, Ang.phD α r - dimR α r * (π*α) + y) := by
    rw [wP_shiftD]; unfold shiftD wL; push_cast; ring
  rw [e1, wL_add]
  exact hq _

/-- **p_ij on the vertical line x + i(π+s) + 2πiαℤ** for the segment (i,i+D_r) with s + 2iπα = y + σ_rπd_r + 2πn is the
function p_{D_r} of Proposition 3.2 at x + iy. -/
theorem seg_p_at (he : EdgeP (π*α) e k) (hX : HolExt e Q (π*α) {0} F)
    (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w)
    (hs : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) (hx : x ≠ 0) (hk : k i (wL (x, π + s)) ≠ 0)
    (hq : ∀ u : ℝ, Q (wL (x, u)) ≠ 0) (hD : 0 < dimR α r) :
    Seg.p (fun l => e l (wL (x, π + s))) (fun l => Q (wL (x, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) i
        (i + dimR α r) =
      Inv.quot (fun w => e 0 w * e (dimR α r) w) (F 0 (dimR α r)) (F 1 (dimR α r + 1))
        (shiftD (π*α) (Ang.phD α r) (dimR α r) (wL (x, y))) := by
  obtain ⟨m, hm⟩ := wP_eq (x := x) α r i n hs
  change relP e (fused e Q (π*α)) i (i + dimR α r) (wL (x, π + s)) = _
  rw [relP_tr he i _ hk, hm, relP_per he hQ, ← wP_shiftD]
  unfold relP Inv.quot
  rw [ext_wP hX hx hq hD, ext_wP hX hx hq (by omega)]

/-- **C_*/h_0 on the vertical line** for |s| < πc_J at the last row J. -/
theorem cstar_at (he : EdgeP (π*α) e k) (hX : HolExt e Q (π*α) {0} F)
    (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (hd : (row α r).d = 0) (hx : x ≠ 0)
    (hq : ∀ u : ℝ, Q (wL (x, u)) ≠ 0) (hD : 1 < dimR α r) :
    Fu (fun l => e l (wL (x, π + s))) (fun l => Q (wL (x, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) 1 (dimR α r) /
        e 0 (wL (x, π + s)) =
      F 1 (dimR α r) (shiftD (π*α) (Ang.phD α r) (dimR α r) (wL (x, s))) /
        e 0 (shiftD (π*α) (Ang.phD α r) (dimR α r) (wL (x, s))) := by
  obtain ⟨m, hm⟩ := wP_eq (x := x) (y := s) (s := s) α r 0 0 (by rw [hd]; push_cast; ring)
  have hm' : wL (x, π + s) = wP α r (x, s) + m * ((2 * π : ℝ) * Complex.I) := by
    rw [← hm]; push_cast; ring
  change fused e Q (π*α) 1 (dimR α r) (wL (x, π + s)) / _ = _
  rw [hm', cstar_per he hQ, ← wP_shiftD, ext_wP hX hx hq hD]
end Shift

/-! ### The chains, Δ < 1 -/
section Chain
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hm hν hν' hn hz

set_option quotPrecheck false in
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)
set_option quotPrecheck false in
/-- The numbers Q_l at w = x + i(π+s). -/
local notation "𝐐[" L "," i "," x "," s "]" =>
  fun l : ℕ => Qplane (r L i) (wL (x, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)

omit hF hr h0 h1 hm hν hν' hn hz in
/-- Off the abscissas of the roots no Q_l vanishes, at almost every point for all lengths of a sequence. -/
theorem roots_off {n : ℕ → ℕ} (ρ : ∀ k, Fin (n k) → ℂ ⊕ Bool) :
    ∀ᵐ p : ℝ × ℝ, ∀ (k : ℕ) (u : ℝ), Qplane (ρ k) (wL (p.1, u)) ≠ 0 :=
  ae_all_iff.2 fun k => (ae_not_rootP (ρ k)).mono fun p hp u => (Qplane_lg_wL (n k) (ρ k) hp).1

omit hF hr h0 h1 hm hν hν' hn hz in
/-- The rate γ in L is the rate γ/r in rL. -/
theorem rate_num (γ : ℝ) (L : ℕ) : γ / ((ends per a g).r : ℝ) * 𝐍[L] = γ * L := by
  have h5 : ((ends per a g).r : ℝ) ≠ 0 := by exact_mod_cast (ends per a g).r_pos.ne'
  push_cast
  field_simp

/-- One rate for p_ij of a strict segment at almost all points near a given one. -/
theorem near_plane {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' →
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ (ψ' k))),
      ∀ (x₀ s₀ : ℝ) (i j : ℕ), x₀ ≠ 0 → i + 1 < j → StrictSeg (hT α x₀ s₀) i j → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
        ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → NearOne (fun k => 𝐍[φ (ψ (ψ' k))]) γ fun k =>
          Seg.p (fun l : ℕ => 𝐡[φ (ψ (ψ' k))] l (wL (p.1, π + p.2))) (𝐐[φ (ψ (ψ' k)), ω k, p.1, p.2]) i j := by
  have hi := Gibbs.Bond.interior_of_limit hν hν' hn
  have hL := isLen_len h0 h1
  have hρ : (0:ℝ) < (ends per a g).r := by exact_mod_cast (ends per a g).r_pos
  let ι := {r : ℕ // 1 ≤ r ∧ (r:ℕ∞) ≤ len α}
  have : Nonempty ι := ⟨⟨1, le_rfl, by exact_mod_cast hL.one_le⟩⟩
  let G : ι → ∀ L, Sector L (m L) → ℂ → ℂ := fun j L i ζ =>
    Inv.quot (fun w => 𝐡[L] 0 w * 𝐡[L] (dimR α j.1) w)
      (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 0 (dimR α j.1))
      (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 1 (dimR α j.1 + 1))
      (shiftD (π*α) (Ang.phD α j.1) (dimR α j.1) ζ) - 1
  obtain ⟨ψ, hψ, h2⟩ := bound_compact (gibbs per (π*α) a g V b) (U := fun j : ι => offLines (π * (row α j.1).c) {0})
    (fun j => offLines_open _ isClosed_singleton) (G := G)
    (fun j => rate_plane hF h0 h1 hm hi j.2.1 j.2.2) hφ
  refine ⟨ψ, hψ, fun ψ' hψ' => (h2 ψ' hψ').mono fun ω hω x₀ s₀ i j hx₀ hij hs => ?_⟩
  obtain ⟨ℓ, r1, r2, rfl, y₀, hy₀, n, hn'⟩ := (strict_hT hL hx₀ s₀ hij).1 hs
  obtain ⟨K, ε, hK, hKU, hε, h3⟩ := ball_line (offLines_open (π * (row α ℓ).c) (E := {0}) isClosed_singleton)
    (x₀ := x₀) (y₀ := y₀) ⟨by simpa [wL] using hy₀, by simpa [wL] using hx₀⟩ s₀
  obtain ⟨C, γ, hγ, h4⟩ := hω ⟨ℓ, r1, r2⟩ K hK hKU
  refine ⟨ε, γ / (ends per a g).r, hε, by positivity, ?_⟩
  obtain ⟨M, hM, -⟩ := row_conditions h0 h1 r1 r2
  filter_upwards [roots_off fun k => r (φ (ψ (ψ' k))) (ω k),
    ae_sh π (Edge.fac_ae (ends per a g) ((π*α : ℝ) * Complex.I) i)] with p a1 a2 hp
  have hx : p.1 ≠ 0 := by simpa [wL] using (hKU (h3 p hp)).2
  rw [add_comm p.2 π] at a2
  refine ⟨C, h4.mono fun k hk => ?_⟩
  rw [rate_num]
  refine le_trans (le_of_eq ?_) (hk _ (h3 p hp))
  congr 2
  exact seg_p_at (r := ℓ) (n := n) (y := y₀ + (p.2 - s₀)) (Edge.edgeP (ends per a g) (π*α) (φ (ψ (ψ' k))))
    (hol_plane hF hr _ (ω k)) (Qplane_per _) (by linear_combination hn') hx a2 (a1 k) (by omega)

/-- The bound of C_*/h_0 (Prop. 3.2) at the closest edge, |s| < πc_J, S = D_J edges, on a neighbourhood of a given point. -/
theorem cstar_seq {J : ℕ} (hJ : Complete α J) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ (ψ' k))),
      ∀ x₀ s₀ : ℝ, x₀ ≠ 0 → |s₀| < π * (row α J).c → ∃ ε γ C : ℝ, 0 < ε ∧ 0 < γ ∧
        ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ᶠ k in atTop,
          ‖Fu (fun l : ℕ => 𝐡[φ (ψ (ψ' k))] l (wL (p.1, π + p.2))) (𝐐[φ (ψ (ψ' k)), ω k, p.1, p.2]) 1
              ((row α J).u + (row α J).v) / 𝐡[φ (ψ (ψ' k))] 0 (wL (p.1, π + p.2))‖ ≤
            C * Real.exp (-(γ * 𝐍[φ (ψ (ψ' k))])) := by
  have hi := Gibbs.Bond.interior_of_limit hν hν' hn
  have hρ : (0:ℝ) < (ends per a g).r := by exact_mod_cast (ends per a g).r_pos
  let G : Unit → ∀ L, Sector L (m L) → ℂ → ℂ := fun _ L i ζ =>
    fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 1 (dimR α J) (shiftD (π*α) (Ang.phD α J) (dimR α J) ζ) /
      𝐡[L] 0 (shiftD (π*α) (Ang.phD α J) (dimR α J) ζ)
  obtain ⟨ψ, hψ, h2⟩ := bound_compact (gibbs per (π*α) a g V b) (U := fun _ : Unit => offLines (π * (row α J).c) {0})
    (fun _ => offLines_open _ isClosed_singleton) (G := G)
    (fun _ K hK hKU => (cstar_plane hF h0 h1 hm hi hJ hK hKU).2) hφ
  refine ⟨ψ, hψ, fun ψ' hψ' => (h2 ψ' hψ').mono fun ω hω x₀ s₀ hx₀ hs => ?_⟩
  obtain ⟨K, ε, hK, hKU, hε, h3⟩ := ball_line (offLines_open (π * (row α J).c) (E := {0}) isClosed_singleton)
    (x₀ := x₀) (y₀ := s₀) ⟨by simpa [wL] using hs, by simpa [wL] using hx₀⟩ s₀
  obtain ⟨C, γ, hγ, h4⟩ := hω () K hK hKU
  refine ⟨ε, γ / (ends per a g).r, C, hε, by positivity, ?_⟩
  obtain ⟨M, hM, -⟩ := row_conditions h0 h1 (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le
  filter_upwards [roots_off fun k => r (φ (ψ (ψ' k))) (ω k)] with p a1 hp
  have h5 := h3 p hp
  rw [add_sub_cancel] at h5
  have hx : p.1 ≠ 0 := by simpa [wL] using (hKU h5).2
  refine h4.mono fun k hk => ?_
  rw [rate_num]
  refine le_trans (le_of_eq ?_) (hk _ h5)
  congr 1
  exact cstar_at (Edge.edgeP (ends per a g) (π*α) (φ (ψ (ψ' k)))) (hol_plane hF hr _ (ω k)) (Qplane_per _) hJ.d_last hx (a1 k)
    (by omega)
end Chain

#print axioms bound_compact
#print axioms near_plane
#print axioms cstar_seq
#print axioms seg_p_at
#print axioms cstar_at

end XXZ.AnnalsGibbs.TBA.Original

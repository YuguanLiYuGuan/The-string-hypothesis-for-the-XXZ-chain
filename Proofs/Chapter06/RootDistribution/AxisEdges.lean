import Original56.AxisDiff

/-!
Δ ≥ 1: the first insertion on the left at the limits of the finite chains (13b_precision.tex:104-110, 10_axisroots.tex:9-19).

`edge_rise`: 𝓛_{mt+z} - 𝓛_{mt-z} = G_{m+1}(x,z) at one point from E_n = 0.  `edges_point`: with u_l = y + (2l-n-1)t the edge n of
the segment (0,n+1) dominates the edges 1 ≤ l < n, and 𝓛_n - 𝓛_1 = G_n(x,y).  `lim_C`: [C_{0,n+1}] → V_1 + V_{n+1} + 𝓛_n.
`edges_isotropic` (Δ = 1), `edges_easyAxis` (Δ > 1): for the chains of density 0 < ν ≤ 1/2 with the Gibbs law, along almost every
sequence of samples and for every weak limit of the root measures, this limit, [a_L] → 𝓛_1 - 𝓛_n for the insertion of the edge n
and this order hold at almost every x + iy with 0 < y < t.  The bound G_n > 0 comes from `gap_isotropic` and `gap_easyAxis`.
The comparison with the two ends of a segment (l. 113-119) is `offtie_isotropic`, `offtie_easyAxis`, for the chains
`Chain.offtie_chain_isotropic`, `Chain.offtie_chain_easyAxis`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC Chars Heights)
open Seg (Lm Fu)

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ} {x : X}

/-- 𝓛_{mt+z} - 𝓛_{mt-z} = G_{m+1}(x,z), m ≥ 1, if E_n(x,z) = 0 for all n ≥ 1. -/
theorem edge_rise (hV : ∀ u, V x (-u) = V x u) (h1 : ∀ u, I 1 x u = 0) {z : ℝ} (hE : ∀ n : ℕ, 1 ≤ n → h.E V I n x z = 0)
    {m : ℕ} (hm : 1 ≤ m) : h.edgeL V x (m * h.t + z) - h.edgeL V x (m * h.t - z) = h.G I (m+1) x z := by
  have h2 : ∀ n : ℕ, V x (n * h.t + z) - V x (n * h.t - z) = I (n+1) x z := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h1, Nat.cast_zero, zero_mul, zero_add, zero_sub, hV, sub_self]
    · have h3 := hE n hn
      unfold Heights.E at h3
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have a1 := h2 k
  have a2 := h2 (k+2)
  unfold Heights.edgeL Heights.G
  rw [show ((k+1:ℕ):ℝ) * h.t + z - h.t = k * h.t + z by push_cast; ring,
    show ((k+1:ℕ):ℝ) * h.t - z - h.t = k * h.t - z by push_cast; ring,
    show ((k+1:ℕ):ℝ) * h.t + z + h.t = ((k+2:ℕ):ℝ) * h.t + z by push_cast; ring,
    show ((k+1:ℕ):ℝ) * h.t - z + h.t = ((k+2:ℕ):ℝ) * h.t - z by push_cast; ring,
    show ((k+1+1:ℕ):ℝ) - 1 = ((k+1:ℕ):ℝ) by push_cast; ring, show k + 1 + 1 - 1 = k + 1 from rfl]
  show _ = _ - I (k+2+1) x z - I (k+1) x z
  linarith

/-- The edges u_l = y + (2l-n-1)t of the segment (0,n+1) at one point: 𝓛_n - 𝓛_1 = G_n(x,y), and 𝓛_l < 𝓛_n for 1 ≤ l < n. -/
theorem edges_point (hU : ∀ x u, h.U x (-u) = h.U x u) (hV : ∀ u, V x (-u) = V x u) (h1 : ∀ u, I 1 x u = 0)
    (hG : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < h.t → 0 < h.G I n x y) {y : ℝ} (y0 : 0 < y) (y1 : y < h.t)
    (hE : ∀ n : ℕ, 1 ≤ n → h.E V I n x y = 0) (hE' : ∀ n : ℕ, 1 ≤ n → h.E V I n x (h.t - y) = 0) {n : ℕ} (hn : 2 ≤ n) :
    h.G I n x y = h.edgeL V x (y + (2*(n:ℝ) - (n+1)) * h.t) - h.edgeL V x (y + (2*((1:ℕ):ℝ) - (n+1)) * h.t) ∧
      ∀ l : ℕ, 1 ≤ l → l < n →
        h.edgeL V x (y + (2*(l:ℝ) - (n+1)) * h.t) < h.edgeL V x (y + (2*(n:ℝ) - (n+1)) * h.t) := by
  have ht := h.t_pos
  have ev : ∀ u, h.edgeL V x (-u) = h.edgeL V x u := fun u => by
    unfold Heights.edgeL
    rw [hU, show -u - h.t = -(u + h.t) by ring, show -u + h.t = -(u - h.t) by ring, hV, hV]
    ring
  have int0 : ∀ {k : ℤ} {s : ℝ}, s = k * h.t → -h.t < s → s < h.t → s = 0 := fun {k s} e a1 a2 => by
    have b1 : (-1:ℝ) < k := by by_contra b; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 b)) ht.le]
    have b2 : (k:ℝ) < 1 := by by_contra b; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 b)) ht.le]
    have b3 : -1 < k := by exact_mod_cast b1
    have b4 : k < 1 := by exact_mod_cast b2
    rw [e, show k = 0 by omega, Int.cast_zero, zero_mul]
  constructor
  · have h2 := edge_rise (h := h) hV h1 hE (m := n-1) (by omega)
    rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
    rw [← h2, show y + (2*((1:ℕ):ℝ) - (n+1)) * h.t = -(((n:ℝ) - 1) * h.t - y) by push_cast; ring, ev,
      show y + (2*(n:ℝ) - (n+1)) * h.t = ((n:ℝ) - 1) * h.t + y by ring]
  · intro l hl hln
    have c1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have c2 : (l:ℝ) + 1 ≤ n := by exact_mod_cast hln
    set β : ℝ := y + (2*(n:ℝ) - (n+1)) * h.t with hβ
    have d1 := mul_nonneg (sub_nonneg.2 c1) ht.le
    have d2 := mul_nonneg (sub_nonneg.2 c2) ht.le
    have b0 : 0 < β := by nlinarith
    refine height_order ht ev (β := β) (fun k e => ?_) (fun m hm z z0 z1 hz => ?_)
      ⟨(l:ℤ) - n, Or.inl (by rw [hβ]; push_cast; ring)⟩
      (.refl _ _) ?_
    · have := int0 (k := k - (n - 1)) (s := y) (by push_cast; rw [hβ] at e; linarith) (by linarith) y1
      linarith
    · have h2 : z = y ∨ z = h.t - y := by
        obtain ⟨k, e | e⟩ := hz
        · left
          have := int0 (k := 2 * k + n - 1 - m) (s := z - y) (by push_cast; rw [hβ] at e; linarith) (by linarith) (by linarith)
          linarith
        · right
          have := int0 (k := 2 * k - n + 1 - m - 1) (s := z + y - h.t) (by push_cast; rw [hβ] at e; linarith) (by linarith)
            (by linarith)
          linarith
      have h3 := hG (m+1) (by omega) z z0 z1
      rcases h2 with rfl | rfl
      · linarith [edge_rise (h := h) hV h1 hE hm]
      · linarith [edge_rise (h := h) hV h1 hE' hm]
    · rw [abs_of_pos b0, abs_lt, hβ]
      constructor <;> nlinarith
/-- **[C_ij] → V_{i+1} + V_j + 𝓛_k** (13b_precision.tex:104-107) for the segment (0,n+1) and k = n, so C_{0,n+1} = F_{1,n+1}: from
p_{0n} → 1, the limit of [F_{0n}] and E_{n-1}(t-y) = 0.  The vertex l has the height y + (2l-n-2)t, the edge n the height
y + (n-1)t. -/
theorem lim_C {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} {y : ℝ} {n : ℕ} (hn : 2 ≤ n) (hV : ∀ u, V x (-u) = V x u)
    (hI : I n x (-(h.t - y)) = -I n x (h.t - y)) (h1 : Bridge.Steps.Exponents h N κ e q V I n x y)
    (hE : h.E V I (n-1) x (h.t - y) = 0) :
    Lm N (fun k => Fu (e k) (q k) 1 (n+1)) (V x (y + (2*((1:ℕ):ℝ) - (n+2)) * h.t) + V x (y + (2*((n+1:ℕ):ℝ) - (n+2)) * h.t) +
      h.edgeL V x (y + (2*(n:ℝ) - (n+1)) * h.t)) := by
  obtain ⟨⟨hN, he, hq, hU, hQ, hF⟩, -, -, γ, hγ, hp, -⟩ := h1.2.2 hn
  have p0 : Lm N (fun k => Seg.p (e k) (q k) 0 n) 0 := by
    have h2 := hp.one hN hγ
    have h3 : Tendsto (fun k => Seg.p (e k) (q k) 0 n - 1) atTop (𝓝 0) := by simpa using h2.sub_const 1
    exact (Seg.lm_one_add hN h3).congr (.of_forall fun k => by ring)
  have f0 : Lm N (fun k => Fu (e k) (q k) 0 n) _ := hF 0 n (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have l0 : Lm N (fun k => e k 0) _ := ⟨.of_forall fun k => he k 0, hU 0 (by omega)⟩
  have ln : Lm N (fun k => e k n) _ := ⟨.of_forall fun k => he k n, hU n (by omega)⟩
  have h4 := ((p0.mul (l0.mul ln)).div f0).congr (v := fun k => Fu (e k) (q k) 1 (n+1)) (f0.1.mono fun k h5 => by
    have a0 := he k 0
    have an := he k n
    unfold Seg.p
    rw [zero_add]
    field_simp)
  convert h4 using 1
  unfold Heights.E at hE
  unfold Heights.edgeL
  rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show ((n:ℝ) - 1) * h.t + (h.t - y) = n * h.t - y by ring,
    show ((n:ℝ) - 1) * h.t - (h.t - y) = ((n:ℝ) - 2) * h.t + y by ring] at hE
  rw [show y + (2*((1:ℕ):ℝ) - (n+2)) * h.t = -(n * h.t - y) by push_cast; ring, hV,
    show y + (2*(n:ℝ) - (n+1)) * h.t - h.t = ((n:ℝ) - 2) * h.t + y by ring,
    show y + (2*(n:ℝ) - (n+1)) * h.t + h.t = y + (2*((n+1:ℕ):ℝ) - (n+2)) * h.t by push_cast; ring,
    show y + (((0:ℕ):ℝ) + n - (n+1)) * h.t = -(h.t - y) by push_cast; ring, Nat.sub_zero, hI]
  linarith
end General

section Chains
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
  [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **The first insertion on the left** (13b_precision.tex:104-110) for the finite chains, Δ = 1, along a further subsequence, at
almost every x + iy, 0 < y < 1: [C_{0,n+1}] → V_1 + V_{n+1} + 𝓛_n, [a_L] → 𝓛_1 - 𝓛_n = -G_n(y), and the edge n dominates the other
interior edges 1 ≤ l < n of the segment (0,n+1). -/
theorem edges_isotropic (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ∀ n : ℕ, 2 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*1)
          let 𝓛 := fun l : ℕ => Axis.edgeLine (VL μ) p.1 (p.2 + (2*(l:ℝ) - (n+1)))
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => Fu (fun l => (ends per a g).h id (fun _ => 1) Complex.I (L k) l w)
              (vert (Qline (r (L k) (ω (χ (θ k))))) 1 w) 1 (n+1))
            (VL μ p.1 (p.2 + (2*((1:ℕ):ℝ) - (n+2)) * 1) + VL μ p.1 (p.2 + (2*((n+1:ℕ):ℝ) - (n+2)) * 1) + 𝓛 n) ∧
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => aL (fun l => (ends per a g).h id (fun _ => 1) Complex.I (L k) l w)
            (vert (Qline (r (L k) (ω (χ (θ k))))) 1 w) 0 n (n+1)) (𝓛 1 - 𝓛 n) ∧
          lineHeights.G I n p.1 p.2 = 𝓛 n - 𝓛 1 ∧ ∀ l : ℕ, 1 ≤ l → l < n → 𝓛 l < 𝓛 n := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < 1 → 0 < lineHeights.G I n x y := fun x n hn y y0 y1 =>
    gap_isotropic (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_line hl hT hI
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  have h4 := line_zero_pos c1 (c2.trans_le hν') hH hp (fun K hK => lemma_4_2_isotropic (hl z b) (hT z b) hK) hM hG
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h3, ae_turn (μ := volume) 1 h3, h4, ae_turn (μ := volume) 1 h4] with p a1 a2 a3 a4 y0 y1 n hn
  have b1 := propagates_exp (fun n hn => hG p.1 n hn _ y0 y1) (a1 y0 y1)
  have b2 := propagates_exp (fun n hn => hG p.1 n hn _ (by linarith) (by linarith))
    (a2 (show 0 < 1 - p.2 by linarith) (show 1 - p.2 < 1 by linarith))
  have b3 := a4 (show 0 < 1 - p.2 by linarith) (show 1 - p.2 < 1 by linarith) b2
    (show lineHeights.Propagates (VL μ) I p.1 (1 - (1 - p.2)) by rw [sub_sub_cancel]; exact b1)
  obtain ⟨g1, g2⟩ := edges_point (h := lineHeights) (V := VL μ) (I := I) Axis.ULine_even (fun u => VL_even c1 p.1 u)
    (fun u => hM.one p.1 u) (hG p.1) y0 y1 (a3 y0 y1 b1 b2) b3 hn
  have g3 := ((a1 y0 y1 n (by omega)).2.2 hn).2.1
  have g4 := lim_C (h := lineHeights) hn (fun u => VL_even c1 p.1 u) (Axis.Heights.Momentum.odd lineHeights hH hM
    (fun y x => KiL_odd 1 y x) (by omega) p.1 (show |1 - p.2| < 1 by rw [abs_lt]; constructor <;> linarith))
    (a1 y0 y1 n (by omega)) (b3 (n-1) (by omega))
  simp only [show lineHeights.t = 1 from rfl, mul_one] at g1 g2
  rw [show lineHeights.t = 1 from rfl, show p.2 + (2*(n:ℝ) - (n+1)) * 1 = p.2 + (2*(n:ℝ) - (n+1)) by ring] at g4
  refine ⟨g4, ?_, g1, g2⟩
  rw [g1, neg_sub] at g3
  exact g3
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
  [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **The first insertion on the left** (13b_precision.tex:104-110) for the finite chains, Δ > 1, 0 < y < t = arcosh Δ: the limits
of [C_{0,n+1}] and [a_L] and the order of the interior edges, as in `edges_isotropic`. -/
theorem edges_easyAxis (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)),
          0 < p.2 → p.2 < Real.arcosh Δ → ∀ n : ℕ, 2 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*Real.arcosh Δ)
          let 𝓛 := fun l : ℕ => Axis.edgeCirc (Real.arcosh Δ) (VC μ) p.1 (p.2 + (2*(l:ℝ) - (n+1)) * Real.arcosh Δ)
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => Fu (fun l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (L k) l w)
              (vert (Qcirc (r (L k) (ω (χ (θ k))))) (Real.arcosh Δ) w) 1 (n+1))
            (VC μ p.1 (p.2 + (2*((1:ℕ):ℝ) - (n+2)) * Real.arcosh Δ) +
              VC μ p.1 (p.2 + (2*((n+1:ℕ):ℝ) - (n+2)) * Real.arcosh Δ) + 𝓛 n) ∧
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => aL (fun l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (L k) l w)
              (vert (Qcirc (r (L k) (ω (χ (θ k))))) (Real.arcosh Δ) w) 0 n (n+1)) (𝓛 1 - 𝓛 n) ∧
          (circHeights Δ hΔ).G I n (p.1 : Circ) p.2 = 𝓛 n - 𝓛 1 ∧ ∀ l : ℕ, 1 ≤ l → l < n → 𝓛 l < 𝓛 n := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y :=
    fun x n hn y y0 y1 => gap_easyAxis hΔ (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_circle hΔ hl hT hI
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  refine ⟨θ, hθ, ?_⟩
  have h4 := circ_zero_period hΔ (c2.trans_le hν') hH hp (lemma_4_2_easyAxis hΔ (hl z b) (hT z b)) hM hG
  filter_upwards [h3, ae_turn (Real.arcosh Δ) h3, h4, ae_turn (Real.arcosh Δ) h4] with p a1 a2 a3 a4 y0 y1 n hn
  have z0 : 0 < Real.arcosh Δ - p.2 := by linarith
  have z1 : Real.arcosh Δ - p.2 < Real.arcosh Δ := by linarith
  have b1 := propagates_exp (fun n hn => hG p.1 n hn _ y0 y1) (a1 y0 y1)
  have b2 := propagates_exp (fun n hn => hG p.1 n hn _ z0 z1) (a2 z0 z1)
  have b3 := a4 z0 z1 b2 (by rw [sub_sub_cancel]; exact b1)
  obtain ⟨g1, g2⟩ := edges_point (h := circHeights Δ hΔ) (V := VC μ) (I := I) Axis.UCirc_even (fun u => VC_even c1 p.1 u)
    (fun u => hM.one (p.1 : Circ) u) (hG p.1) y0 y1 (a3 y0 y1 b1 b2) b3 hn
  have g3 := ((a1 y0 y1 n (by omega)).2.2 hn).2.1
  have g4 := lim_C (h := circHeights Δ hΔ) hn (fun u => VC_even c1 p.1 u) (Axis.Heights.Momentum.odd (circHeights Δ hΔ) hH hM
    (fun y x => KiC_odd (Real.arcosh Δ) y x) (by omega) (p.1 : Circ)
    (show |Real.arcosh Δ - p.2| < Real.arcosh Δ by rw [abs_lt]; constructor <;> linarith))
    (a1 y0 y1 n (by omega)) (b3 (n-1) (by omega))
  refine ⟨g4, ?_, g1, g2⟩
  rw [g1, neg_sub] at g3
  exact g3
end EasyAxis
end Chains

#print axioms edge_rise
#print axioms edges_point
#print axioms lim_C
#print axioms edges_isotropic
#print axioms edges_easyAxis

end XXZ.AnnalsGibbs.TBA.Original

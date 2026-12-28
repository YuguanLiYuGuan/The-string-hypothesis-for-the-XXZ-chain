import Original56.AxisEdges

/-!
Δ ≥ 1: the first insertion on the right at the limits of the finite chains (13b_precision.tex:104-110).

For -t < y < 0 the edge 1 of the segment (0,n+1), u_l = y + (2l-n-1)t, dominates the edges 1 < l ≤ n, and the next insertion on
the right is the edge n.  With s = y + t:

* `lim_aR`: [a_R] → -G_n(-y) at one point, from p_{0,n+1} → 1 for the whole segment and p_{0,n-1} → 1 at w + 2it for its child
  (1,n) (`h_shift`: the edge factors at w + 2it are those at w with the index raised by one, up to a common factor).
* `first_step`: a_R = p_{1,n+1} - 1, the difference of p_right from 1 (l. 110).
* `lim_C_right`: [C_{0,n+1}] → V_1 + V_{n+1} + 𝓛_1, from the limit of F_{1,n+1} and E_{n-1}(s) = 0.
* `edges_right`: 𝓛_1 - 𝓛_n = G_n(-y) and 𝓛_l < 𝓛_1 for 1 < l ≤ n, the reflection of `edges_point`.
* `edges_right_isotropic` (Δ = 1), `edges_right_easyAxis` (Δ > 1): these statements for the chains of density 0 < ν ≤ 1/2 with
  the Gibbs law, along almost every sequence of samples, for every weak limit of the root measures and almost every x + iy,
  -t < y < 0.

The children (0,n) of a segment with 0 < y < t have the offset y - t, so the recursion of l. 110 needs both cases.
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
  {N κ κ' : ℕ → ℝ} {e q e' q' : ℕ → ℕ → ℂ} {s : ℝ} {n : ℕ}

/-- [p] = 0 for p = 1 + O(e^{-γN}). -/
theorem near_lm {p : ℕ → ℂ} {γ : ℝ} (hN : Tendsto N atTop atTop) (hγ : 0 < γ) (hp : Seg.NearOne N γ p) : Lm N p 0 := by
  have h3 : Tendsto (fun k => p k - 1) atTop (𝓝 0) := by simpa using (hp.one hN hγ).sub_const 1
  exact (Seg.lm_one_add hN h3).congr (.of_forall fun k => by ring)

/-- [B_{0D}] - [h_D] = [h_0] - [A_{0D}] = -I_D(s-t) for the segment (0,D), D ≥ 2, at the offset s - t. -/
theorem lim_B {D : ℕ} (hD : 2 ≤ D) (h1 : Bridge.Steps.Exponents h N κ e q V I D x s) :
    Lm N (fun k => Fu (e k) (q k) 1 (D+1) / e k D) (-I D x (s - h.t)) := by
  obtain ⟨⟨hN, he, hq, hU, -, hF⟩, -, -, γ, hγ, hp, -⟩ := h1.2.2 hD
  have f0 : Lm N (fun k => Fu (e k) (q k) 0 D) _ := hF 0 D (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have l0 : Lm N (fun k => e k 0) _ := ⟨.of_forall fun k => he k 0, hU 0 (by omega)⟩
  have h4 := (((near_lm hN hγ hp).mul l0).div f0).congr (v := fun k => Fu (e k) (q k) 1 (D+1) / e k D) (f0.1.mono fun k h5 => by
    have a0 := he k 0
    have aD := he k D
    unfold Seg.p
    rw [zero_add]
    field_simp)
  convert h4 using 1
  rw [show s + (((0:ℕ):ℝ) + D - (D+1)) * h.t = s - h.t by push_cast; ring, Nat.sub_zero]
  ring

/-- **[a_R] → -G_n(t-s)** (13b_precision.tex:108-110, l. 26 of 10_axisroots.tex on the right) for the segment (0,n+1) at the
offset s - t and k = 1.  The numbers e, q belong to w, and e', q' to w + 2it. -/
theorem lim_aR (hn : 2 ≤ n) (hone : ∀ u, I 1 x u = 0) (hU : ∀ x u, h.U x (-u) = h.U x u)
    (hodd : ∀ j : ℕ, 1 ≤ j → I j x (s - h.t) = -I j x (h.t - s))
    (hs : ∀ k, ∃ c : ℂ, ∀ l, e k (l+1) = c * e' k l ∧ q k (l+1) = q' k l)
    (h1 : Bridge.Steps.Exponents h N κ e q V I (n+1) x s) (h2 : 3 ≤ n → Bridge.Steps.Exponents h N κ' e' q' V I (n-1) x s) :
    Lm N (fun k => Seg.aR (e k) (q k) 0 1 (n+1)) (-h.G I n x (h.t - s)) := by
  obtain ⟨hN, he, hq, hU1, -, -⟩ := (h1.2.2 (by omega)).1
  have b1 := lim_B (by omega) h1
  have b2 : Lm N (fun k => Fu (e k) (q k) 2 (n+1) / e k 1)
      (h.U x (s + ((n:ℝ) - 2) * h.t) - h.U x (s - n * h.t) - I (n-1) x (s - h.t)) := by
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 2 := by omega
      have l1 : Lm N (fun k => e k 1) _ := ⟨.of_forall fun k => he k 1, hU1 1 (by omega)⟩
      have l2 : Lm N (fun k => e k 2) _ := ⟨.of_forall fun k => he k 2, hU1 2 (by omega)⟩
      have h4 := (l2.div l1).congr (v := fun k => Fu (e k) (q k) 2 (2+1) / e k 1)
        (.of_forall fun k => by rw [Seg.Fu_succ (hq k)])
      convert h4 using 1
      rw [show 2 - 1 = 1 from rfl, hone, sub_zero]
      congr 2 <;> push_cast <;> ring
    · have h4 := h2 h3
      obtain ⟨-, he', -, hU2, -, -⟩ := (h4.2.2 (by omega)).1
      have b3 := lim_B (by omega) h4
      have l0 : Lm N (fun k => e' k 0) _ := ⟨.of_forall fun k => he' k 0, hU2 0 (by omega)⟩
      have ln : Lm N (fun k => e' k (n-1)) _ := ⟨.of_forall fun k => he' k (n-1), hU2 (n-1) (by omega)⟩
      have h5 := ((b3.mul ln).div l0).congr (v := fun k => Fu (e k) (q k) 2 (n+1) / e k 1) (.of_forall fun k => by
        obtain ⟨c, hc⟩ := hs k
        have a0 := he' k 0
        have an := he' k (n-1)
        have a1 := he k 1
        have c1 := (hc 0).1
        rw [zero_add] at c1
        have c0 : c ≠ 0 := fun h6 => a1 (by rw [c1, h6, zero_mul])
        have a2 : Fu (e k) (q k) 2 (n+1) = c * Fu (e' k) (q' k) 1 (n-1+1) := by
          rw [show n - 1 + 1 = n by omega, ← Ang.Fu_mul, show (2:ℕ) = 1 + 1 from rfl, Ang.Fu_shift]
          congr 1
          · exact funext fun l => (hc l).1
          · exact funext fun l => (hc l).2
        rw [a2, c1]
        field_simp)
      convert h5 using 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        show s + (2*((n:ℝ) - 1) - ((n:ℝ) - 1 + 1)) * h.t = s + ((n:ℝ) - 2) * h.t by ring,
        show s + (2*((0:ℕ):ℝ) - ((n:ℝ) - 1 + 1)) * h.t = s - n * h.t by push_cast; ring]
      ring
  have h3 := (b2.mul b1).congr (v := fun k => Seg.aR (e k) (q k) 0 1 (n+1)) (.of_forall fun k => by
    have a1 := he k 1
    have an := he k (n+1)
    unfold Seg.aR
    rw [show (0:ℕ) + 1 = 1 from rfl, Seg.Fu_succ (hq k) 1, div_mul_div_comm])
  convert h3 using 1
  unfold Heights.G
  rw [hodd (n-1) (by omega), hodd (n+1) (by omega), show s - n * h.t = -(((n:ℝ) - 1) * h.t + (h.t - s)) by ring, hU,
    show s + ((n:ℝ) - 2) * h.t = ((n:ℝ) - 1) * h.t - (h.t - s) by ring]
  ring

/-- **[C_ij] → V_{i+1} + V_j + 𝓛_k** (13b_precision.tex:104-107) for the segment (0,n+1) at the offset y = s - t and k = 1. -/
theorem lim_C_right (hn : 2 ≤ n) (hV : ∀ u, V x (-u) = V x u) (h1 : Bridge.Steps.Exponents h N κ e q V I (n+1) x s)
    (hE : h.E V I (n-1) x s = 0) :
    Lm N (fun k => Fu (e k) (q k) 1 (n+1)) (V x (s - h.t + (2*((1:ℕ):ℝ) - (n+2)) * h.t) +
      V x (s - h.t + (2*((n+1:ℕ):ℝ) - (n+2)) * h.t) + h.edgeL V x (s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t)) := by
  obtain ⟨-, -, -, -, -, hF⟩ := (h1.2.2 (by omega)).1
  have h4 : Lm N (fun k => Fu (e k) (q k) 1 (n+1)) _ := hF 1 (n+1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  convert h4 using 1
  unfold Heights.E at hE
  unfold Heights.edgeL
  rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hE
  rw [show n + 1 - 1 = n by omega, show s + (((1:ℕ):ℝ) + ((n+1:ℕ):ℝ) - (((n+1:ℕ):ℝ) + 1)) * h.t = s by push_cast; ring,
    show s + (2*((1:ℕ):ℝ) - (((n+1:ℕ):ℝ) + 1)) * h.t = s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t by push_cast; ring,
    show s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t - h.t = s - h.t + (2*((1:ℕ):ℝ) - (n+2)) * h.t by push_cast; ring,
    show s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t + h.t = -(((n:ℝ) - 1) * h.t - s) by push_cast; ring, hV,
    show s - h.t + (2*((n+1:ℕ):ℝ) - (n+2)) * h.t = ((n:ℝ) - 1) * h.t + s by push_cast; ring]
  linarith

/-- The edges u_l = y + (2l-n-1)t of the segment (0,n+1) at one point, y = s - t < 0: 𝓛_1 - 𝓛_n = G_n(-y), and 𝓛_l < 𝓛_1 for
1 < l ≤ n. -/
theorem edges_right (hU : ∀ x u, h.U x (-u) = h.U x u) (hV : ∀ u, V x (-u) = V x u) (h1 : ∀ u, I 1 x u = 0)
    (hG : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < h.t → 0 < h.G I n x y) (s0 : 0 < s) (s1 : s < h.t)
    (hE : ∀ n : ℕ, 1 ≤ n → h.E V I n x s = 0) (hE' : ∀ n : ℕ, 1 ≤ n → h.E V I n x (h.t - s) = 0) (hn : 2 ≤ n) :
    h.G I n x (h.t - s) = h.edgeL V x (s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t) - h.edgeL V x (s - h.t + (2*(n:ℝ) - (n+1)) * h.t) ∧
      ∀ l : ℕ, 1 < l → l ≤ n →
        h.edgeL V x (s - h.t + (2*(l:ℝ) - (n+1)) * h.t) < h.edgeL V x (s - h.t + (2*((1:ℕ):ℝ) - (n+1)) * h.t) := by
  have ev : ∀ l : ℕ, l ≤ n + 1 → h.edgeL V x (h.t - s + (2*((n+1-l:ℕ):ℝ) - (n+1)) * h.t) =
      h.edgeL V x (s - h.t + (2*(l:ℝ) - (n+1)) * h.t) := fun l hl => by
    rw [Nat.cast_sub hl]
    unfold Heights.edgeL
    rw [show h.t - s + (2*(((n+1:ℕ):ℝ) - l) - (n+1)) * h.t = -(s - h.t + (2*(l:ℝ) - (n+1)) * h.t) by push_cast; ring, hU,
      show -(s - h.t + (2*(l:ℝ) - (n+1)) * h.t) - h.t = -(s - h.t + (2*(l:ℝ) - (n+1)) * h.t + h.t) by ring,
      show -(s - h.t + (2*(l:ℝ) - (n+1)) * h.t) + h.t = -(s - h.t + (2*(l:ℝ) - (n+1)) * h.t - h.t) by ring, hV, hV]
    ring
  obtain ⟨g1, g2⟩ := edges_point (h := h) (V := V) (I := I) hU hV h1 hG (y := h.t - s) (by linarith) (by linarith) hE'
    (by rw [sub_sub_cancel]; exact hE) hn
  have e1 := ev 1 (by omega)
  have en := ev n (by omega)
  rw [show n + 1 - 1 = n by omega] at e1
  rw [show n + 1 - n = 1 by omega] at en
  rw [e1] at g1 g2
  rw [en] at g1
  refine ⟨g1, fun l hl hln => ?_⟩
  have h5 := g2 (n+1-l) (by omega) (by omega)
  rwa [ev l (by omega)] at h5
end General

/-- a_R = p_right - 1 and ξ = 0 if the strongest interior edge is the first one (13b_precision.tex:110, on the right). -/
theorem first_step {e q : ℕ → ℂ} (hq : ∀ l, q l ≠ 0) (he : ∀ l, e l ≠ 0) {i j : ℕ} (hij : i + 1 < j) :
    Seg.xi e q i (i+1) j = 0 ∧ Seg.aR e q i (i+1) j = Seg.p e q (i+1) j - 1 := by
  constructor
  · unfold Seg.xi; rw [Seg.Fu_self, zero_mul, zero_div]
  · rw [← (Axis.Heights.last_step hq he hij).2]
    unfold Seg.aR Seg.aL
    rw [Seg.Fu_succ hq, Seg.Fu_succ hq, mul_comm (e j)]

section Chains
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

/-- The edge factors and the values of Q at w + 2it are those at w with the index raised by one, the former up to one factor. -/
theorem shift_vals (e : Lim.Ends) (s c : ℂ → ℂ) (t : ℝ) (L : ℕ) (Q : ℂ → ℂ) (w : ℂ) : ∃ C : ℂ, ∀ l : ℕ,
    e.h s c (t * Complex.I) L (l+1) w = C * e.h s c (t * Complex.I) L l (w + (2*t : ℝ) * Complex.I) ∧
      vert Q t w (l+1) = vert Q t (w + (2*t : ℝ) * Complex.I) l := by
  have h1 := fun l => Har.h_shift e s c t L 1 l w
  rw [show 2 * ((1:ℕ):ℝ) * t = 2 * t by push_cast; ring] at h1
  refine ⟨_, fun l => ⟨h1 l, ?_⟩⟩
  unfold vert
  congr 1
  push_cast; ring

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

/-- **The first insertion on the right** (13b_precision.tex:104-110) for the finite chains, Δ = 1, along a further subsequence, at
almost every x + iy, -1 < y < 0: [C_{0,n+1}] → V_1 + V_{n+1} + 𝓛_1, [a_R] → 𝓛_n - 𝓛_1 = -G_n(-y), and the edge 1 dominates the
other interior edges 1 < l ≤ n of the segment (0,n+1). -/
theorem edges_right_isotropic (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ p : ℝ × ℝ, -1 < p.2 → p.2 < 0 → ∀ n : ℕ, 2 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*1)
          let 𝓛 := fun l : ℕ => Axis.edgeLine (VL μ) p.1 (p.2 + (2*(l:ℝ) - (n+1)) * 1)
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => Fu (fun l => (ends per a g).h id (fun _ => 1) Complex.I (L k) l w)
              (vert (Qline (r (L k) (ω (χ (θ k))))) 1 w) 1 (n+1))
            (VL μ p.1 (p.2 + (2*((1:ℕ):ℝ) - (n+2)) * 1) + VL μ p.1 (p.2 + (2*((n+1:ℕ):ℝ) - (n+2)) * 1) + 𝓛 1) ∧
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => aR (fun l => (ends per a g).h id (fun _ => 1) Complex.I (L k) l w)
              (vert (Qline (r (L k) (ω (χ (θ k))))) 1 w) 0 1 (n+1)) (𝓛 n - 𝓛 1) ∧
          lineHeights.G I n p.1 (-p.2) = 𝓛 1 - 𝓛 n ∧ ∀ l : ℕ, 1 < l → l ≤ n → 𝓛 l < 𝓛 1 := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < 1 → 0 < lineHeights.G I n x y := fun x n hn y y0 y1 =>
    gap_isotropic (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_line hl hT hI
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  have h4 := line_zero_pos c1 (c2.trans_le hν') hH hp (fun K hK => lemma_4_2_isotropic (hl z b) (hT z b) hK) hM hG
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [Lim.ae_shift (mX := volume) h3 1, Lim.ae_shift (mX := volume) (ae_turn (μ := volume) 1 h3) 1,
    Lim.ae_shift (mX := volume) h4 1, Lim.ae_shift (mX := volume) (ae_turn (μ := volume) 1 h4) 1] with p a1 a2 a3 a4 y0 y1 n hn
  have s0 : 0 < p.2 + 1 := by linarith
  have s1 : p.2 + 1 < 1 := by linarith
  have z0 : 0 < 1 - (p.2 + 1) := by linarith
  have z1 : 1 - (p.2 + 1) < 1 := by linarith
  have b1 := propagates_exp (fun n hn => hG p.1 n hn _ s0 s1) (a1 s0 s1)
  have b2 := propagates_exp (fun n hn => hG p.1 n hn _ z0 z1) (a2 z0 z1)
  have b3 := a4 z0 z1 b2 (show lineHeights.Propagates (VL μ) I p.1 (1 - (1 - (p.2 + 1))) by rw [sub_sub_cancel]; exact b1)
  have b4 := a3 s0 s1 b1 b2
  have E1 : Exponents lineHeights (fun k => (((ends per a g).r * φ (ψ (χ (θ k))) : ℕ) : ℝ)) κ
      (fun k l => (ends per a g).h id (fun _ => 1) Complex.I (φ (ψ (χ (θ k)))) l (wL (p.1, p.2 - ((n:ℝ)+1)*1)))
      (fun k => vert (Qline (r (φ (ψ (χ (θ k)))) (ω (χ (θ k))))) 1 (wL (p.1, p.2 - ((n:ℝ)+1)*1))) (VL μ) I (n+1) p.1
      (p.2 + 1) := by
    rw [show p.2 - ((n:ℝ)+1)*1 = p.2 + 1 - (((n+1:ℕ):ℝ)+1)*1 by push_cast; ring]
    exact a1 s0 s1 (n+1) (by omega)
  have E2 : 3 ≤ n → Exponents lineHeights (fun k => (((ends per a g).r * φ (ψ (χ (θ k))) : ℕ) : ℝ)) κ
      (fun k l => (ends per a g).h id (fun _ => 1) Complex.I (φ (ψ (χ (θ k)))) l
        (wL (p.1, p.2 - ((n:ℝ)+1)*1) + (2*1 : ℝ) * Complex.I))
      (fun k => vert (Qline (r (φ (ψ (χ (θ k)))) (ω (χ (θ k))))) 1 (wL (p.1, p.2 - ((n:ℝ)+1)*1) + (2*1 : ℝ) * Complex.I))
      (VL μ) I (n-1) p.1 (p.2 + 1) := fun h5 => by
    rw [wL_add, show p.2 - ((n:ℝ)+1)*1 + 2*1 = p.2 + 1 - (((n-1:ℕ):ℝ)+1)*1 by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]
    exact a1 s0 s1 (n-1) (by omega)
  have hodd : ∀ j : ℕ, 1 ≤ j → I j p.1 (p.2 + 1 - lineHeights.t) = -I j p.1 (lineHeights.t - (p.2 + 1)) := fun j hj => by
    rw [← neg_sub lineHeights.t (p.2 + 1)]
    exact Axis.Heights.Momentum.odd lineHeights hH hM (fun y x => KiL_odd 1 y x) hj p.1
      (show |1 - (p.2 + 1)| < 1 by rw [abs_lt]; constructor <;> linarith)
  have k1 := lim_C_right (h := lineHeights) hn (fun u => VL_even c1 p.1 u) E1 (b4 (n-1) (by omega))
  have k2 := lim_aR (h := lineHeights) hn (fun u => hM.one p.1 u) Axis.ULine_even hodd (fun k => by
    have h6 := shift_vals (ends per a g) id (fun _ => 1) 1 (φ (ψ (χ (θ k)))) (Qline (r (φ (ψ (χ (θ k)))) (ω (χ (θ k)))))
      (wL (p.1, p.2 - ((n:ℝ)+1)*1))
    rwa [Complex.ofReal_one, one_mul] at h6) E1 E2
  obtain ⟨g1, g2⟩ := edges_right (h := lineHeights) (V := VL μ) (I := I) Axis.ULine_even (fun u => VL_even c1 p.1 u)
    (fun u => hM.one p.1 u) (hG p.1) s0 s1 b4 b3 hn
  rw [g1, neg_sub] at k2
  simp only [show lineHeights.t = 1 from rfl, add_sub_cancel_right] at k1 k2 g1 g2
  rw [show 1 - (p.2 + 1) = -p.2 by ring] at g1
  exact ⟨k1, k2, g1, g2⟩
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

/-- **The first insertion on the right** (13b_precision.tex:104-110) for the finite chains, Δ > 1, -t < y < 0, t = arcosh Δ: the
limits of [C_{0,n+1}] and [a_R] and the order of the interior edges, as in `edges_right_isotropic`. -/
theorem edges_right_easyAxis (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)),
          -Real.arcosh Δ < p.2 → p.2 < 0 → ∀ n : ℕ, 2 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*Real.arcosh Δ)
          let 𝓛 := fun l : ℕ => Axis.edgeCirc (Real.arcosh Δ) (VC μ) p.1 (p.2 + (2*(l:ℝ) - (n+1)) * Real.arcosh Δ)
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => Fu (fun l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (L k) l w)
              (vert (Qcirc (r (L k) (ω (χ (θ k))))) (Real.arcosh Δ) w) 1 (n+1))
            (VC μ p.1 (p.2 + (2*((1:ℕ):ℝ) - (n+2)) * Real.arcosh Δ) +
              VC μ p.1 (p.2 + (2*((n+1:ℕ):ℝ) - (n+2)) * Real.arcosh Δ) + 𝓛 1) ∧
          Lm (fun k => (((ends per a g).r * L k : ℕ) : ℝ))
            (fun k => aR (fun l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (L k) l w)
              (vert (Qcirc (r (L k) (ω (χ (θ k))))) (Real.arcosh Δ) w) 0 1 (n+1)) (𝓛 n - 𝓛 1) ∧
          (circHeights Δ hΔ).G I n (p.1 : Circ) (-p.2) = 𝓛 1 - 𝓛 n ∧ ∀ l : ℕ, 1 < l → l ≤ n → 𝓛 l < 𝓛 1 := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y :=
    fun x n hn y y0 y1 => gap_easyAxis hΔ (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_circle hΔ hl hT hI
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  refine ⟨θ, hθ, ?_⟩
  have h4 := circ_zero_period hΔ (c2.trans_le hν') hH hp (lemma_4_2_easyAxis hΔ (hl z b) (hT z b)) hM hG
  filter_upwards [Lim.ae_shift h3 (Real.arcosh Δ), Lim.ae_shift (ae_turn (Real.arcosh Δ) h3) (Real.arcosh Δ),
    Lim.ae_shift h4 (Real.arcosh Δ), Lim.ae_shift (ae_turn (Real.arcosh Δ) h4) (Real.arcosh Δ)] with p a1 a2 a3 a4 y0 y1 n hn
  have s0 : 0 < p.2 + Real.arcosh Δ := by linarith
  have s1 : p.2 + Real.arcosh Δ < Real.arcosh Δ := by linarith
  have z0 : 0 < Real.arcosh Δ - (p.2 + Real.arcosh Δ) := by linarith
  have z1 : Real.arcosh Δ - (p.2 + Real.arcosh Δ) < Real.arcosh Δ := by linarith
  have b1 := propagates_exp (fun n hn => hG p.1 n hn _ s0 s1) (a1 s0 s1)
  have b2 := propagates_exp (fun n hn => hG p.1 n hn _ z0 z1) (a2 z0 z1)
  have b3 := a4 z0 z1 b2 (by rw [sub_sub_cancel]; exact b1)
  have b4 := a3 s0 s1 b1 b2
  have E1 : Exponents (circHeights Δ hΔ) (fun k => (((ends per a g).r * φ (ψ (χ (θ k))) : ℕ) : ℝ)) κ
      (fun k l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (φ (ψ (χ (θ k)))) l
        (wL (p.1, p.2 - ((n:ℝ)+1)*Real.arcosh Δ)))
      (fun k => vert (Qcirc (r (φ (ψ (χ (θ k)))) (ω (χ (θ k))))) (Real.arcosh Δ) (wL (p.1, p.2 - ((n:ℝ)+1)*Real.arcosh Δ)))
      (VC μ) I (n+1) (p.1 : Circ) (p.2 + Real.arcosh Δ) := by
    rw [show p.2 - ((n:ℝ)+1)*Real.arcosh Δ = p.2 + Real.arcosh Δ - (((n+1:ℕ):ℝ)+1)*Real.arcosh Δ by push_cast; ring]
    exact a1 s0 s1 (n+1) (by omega)
  have E2 : 3 ≤ n → Exponents (circHeights Δ hΔ) (fun k => (((ends per a g).r * φ (ψ (χ (θ k))) : ℕ) : ℝ)) κ
      (fun k l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (φ (ψ (χ (θ k)))) l
        (wL (p.1, p.2 - ((n:ℝ)+1)*Real.arcosh Δ) + (2*Real.arcosh Δ : ℝ) * Complex.I))
      (fun k => vert (Qcirc (r (φ (ψ (χ (θ k)))) (ω (χ (θ k))))) (Real.arcosh Δ)
        (wL (p.1, p.2 - ((n:ℝ)+1)*Real.arcosh Δ) + (2*Real.arcosh Δ : ℝ) * Complex.I))
      (VC μ) I (n-1) (p.1 : Circ) (p.2 + Real.arcosh Δ) := fun h5 => by
    rw [wL_add, show p.2 - ((n:ℝ)+1)*Real.arcosh Δ + 2*Real.arcosh Δ =
      p.2 + Real.arcosh Δ - (((n-1:ℕ):ℝ)+1)*Real.arcosh Δ by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]
    exact a1 s0 s1 (n-1) (by omega)
  have hodd : ∀ j : ℕ, 1 ≤ j → I j (p.1 : Circ) (p.2 + Real.arcosh Δ - (circHeights Δ hΔ).t) =
      -I j (p.1 : Circ) ((circHeights Δ hΔ).t - (p.2 + Real.arcosh Δ)) := fun j hj => by
    rw [← neg_sub (circHeights Δ hΔ).t (p.2 + Real.arcosh Δ)]
    exact Axis.Heights.Momentum.odd (circHeights Δ hΔ) hH hM (fun y x => KiC_odd (Real.arcosh Δ) y x) hj (p.1 : Circ)
      (show |Real.arcosh Δ - (p.2 + Real.arcosh Δ)| < Real.arcosh Δ by rw [abs_lt]; constructor <;> linarith)
  have k1 := lim_C_right (h := circHeights Δ hΔ) hn (fun u => VC_even c1 p.1 u) E1 (b4 (n-1) (by omega))
  have k2 := lim_aR (h := circHeights Δ hΔ) hn (fun u => hM.one (p.1 : Circ) u) Axis.UCirc_even hodd (fun k =>
    shift_vals (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) (φ (ψ (χ (θ k))))
      (Qcirc (r (φ (ψ (χ (θ k)))) (ω (χ (θ k))))) (wL (p.1, p.2 - ((n:ℝ)+1)*Real.arcosh Δ))) E1 E2
  obtain ⟨g1, g2⟩ := edges_right (h := circHeights Δ hΔ) (V := VC μ) (I := I) Axis.UCirc_even (fun u => VC_even c1 p.1 u)
    (fun u => hM.one (p.1 : Circ) u) (hG p.1) s0 s1 b4 b3 hn
  rw [g1, neg_sub] at k2
  simp only [show (circHeights Δ hΔ).t = Real.arcosh Δ from rfl, add_sub_cancel_right] at k1 k2 g1 g2
  rw [show Real.arcosh Δ - (p.2 + Real.arcosh Δ) = -p.2 by ring] at g1
  exact ⟨k1, k2, g1, g2⟩
end EasyAxis
end Chains

#print axioms lim_B
#print axioms lim_aR
#print axioms first_step
#print axioms lim_C_right
#print axioms edges_right
#print axioms edges_right_isotropic
#print axioms edges_right_easyAxis

end XXZ.AnnalsGibbs.TBA.Original

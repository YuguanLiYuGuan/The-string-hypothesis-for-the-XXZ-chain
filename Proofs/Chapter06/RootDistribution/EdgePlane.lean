import Original56.DiffPath

/-!
The insertion of the strongest interior edge on the finite chains, Δ = cos πα with 0 < α ≤ 1/2, 0 < ν ≤ 1/2
(13b_precision.tex:104-113).

The signs of [a_L] and [a_R] (`Ang.Pos`) come from Lemma 5.1 along the path from b = z = 0 (`pos_path`).
`point_plane`: along almost every sample sequence and for every weak limit μ of the root measures, the data `PointData` (the
limits (3.15), (5.3), Lemma 5.1, Proposition 3.2) hold at almost every point x + i(π+s), with one rate for p_ij near every point
at which (i,j) is strict.
`insertion_plane`: the exponents of C_ij, a_L, a_R in terms of 𝓛_l = H_l - V_l - V_{l+1}, and 𝓛_l < 𝓛_k for the interior edges
l ≠ k.
`margin_plane`: the bound 𝓛_l ≤ 𝓛_k - γ with one γ > 0 near every point at which k is the only strongest interior edge.
`point_plane` and `margin_plane` also give the symmetry of μ and (5.3) in all rows (`Ang.DRow`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original

/-! ### Statements at almost every point -/
section Aux
open Lim Seg Plane Ang Inv Har
open Axis (Cyl VC)

/-- (5.3) in all rows, read off at the vertices of the segment (i,i+D_r): I_{D_r} = V_{i+D_r} - V_{i+1}. -/
theorem vertex_diff {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {μ : Measure Cyl} (hL : IsLen α Λ)
    (hD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → DRow α H μ j) :
    ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < π * (row α r).c →
      p.2 + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) →
      JD α H r p.1 y = VP μ (p.2 + (2 * ((i + ((row α r).u + (row α r).v) : ℕ):ℝ) - 1) * (π*α)) p.1 -
        VP μ (p.2 + (2 * ((i+1 : ℕ):ℝ) - 1) * (π*α)) p.1 := by
  have h1 : ∀ r : ℕ, ∀ᵐ p : ℝ × ℝ, 1 ≤ r → (r:ℕ∞) ≤ Λ → |p.2| < π * (row α r).c →
      ((VP μ (p.2 - (row α r).σ * π * (row α r).d - π*α) p.1 - VP μ (p.2 + (row α r).σ * π * (row α r).d + π*α) p.1 : ℝ) : ℂ) =
        Smooth.mulS (XDh α H r) p.2 p.1 := fun r => by
    by_cases hr : 1 ≤ r ∧ (r:ℕ∞) ≤ Λ
    · exact (hD r hr.1 hr.2).eD.mono fun p hp _ _ => hp
    · exact ae_of_all _ fun p a b => absurd ⟨a, b⟩ hr
  have h2 := ae_all_iff.2 fun r : ℕ => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun n : ℤ =>
    ae_sh (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) (h1 r)
  filter_upwards [h2] with p hp r hr hr' i n y hy hs
  obtain rfl : p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y := by linear_combination hs
  have e := hp r i n hr hr' hy
  have hd : (row α r).d = (row α r).A - (row α r).c := rfl
  obtain ⟨⟨n₁, e1⟩, n₂, e2⟩ := Tie.steps_uv ((hL.adm hr hr').inv r le_rfl)
  unfold JD Jf
  rw [← e, Complex.ofReal_re]
  congr 1
  · refine (VP_per μ (n + n₁ + n₂) ?_ p.1).symm
    push_cast
    linear_combination 2 * π * e1 + 2 * π * e2 + 2 * (row α r).σ * π * hd
  · refine (VP_per μ n ?_ p.1).symm
    push_cast
    ring

/-- 13b_precision.tex:104-113 at a point with the data `PointData`: the exponents of C_ij, a_L, a_R at the strongest interior
edge k, and 𝓛_l < 𝓛_k for the other interior edges. -/
theorem insertion_point {α x s : ℝ} {μ : Measure Cyl} {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} (hP : PointData α μ x s N h Q) {i j : ℕ}
    (hij : i + 1 < j) (hs : StrictSeg (hT α x s) i j) : ∃ k, MaxAt (hT α x s) i k j ∧
      Lm N (fun n => Fu (h n) (Q n) (i+1) j) (vtx α μ x s (i+1) + vtx α μ x s j + edg α μ x s k) ∧
      (∀ e, MaxAt (hT α x s) i e k → Lm N (fun n => aL (h n) (Q n) i k j) (edg α μ x s e - edg α μ x s k)) ∧
      (∀ e, MaxAt (hT α x s) k e j → Lm N (fun n => aR (h n) (Q n) i k j) (edg α μ x s e - edg α μ x s k)) ∧
      ∀ l, i < l → l < j → l ≠ k → edg α μ x s l < edg α μ x s k := by
  obtain ⟨k, hk⟩ := hP.top i j hij hs
  have hS := hP.seq j
  have h0 : ∀ᶠ L in atTop, 0 ≤ N L := hS.hN.eventually_ge_atTop 0
  have nb : ∀ a b, StrictSeg (hT α x s) a b → ∃ γ : ℝ, 0 < γ ∧ (a + 1 < b → NearOne N γ fun n => Seg.p (h n) (Q n) a b) :=
      fun a b hab => by
    by_cases h1 : a + 1 < b
    · obtain ⟨γ, h2, h3⟩ := hP.near a b h1 hab
      exact ⟨γ, h2, fun _ => h3⟩
    · exact ⟨1, one_pos, fun h2 => absurd h2 h1⟩
  obtain ⟨g0, p0, q0⟩ := nb i j hs
  obtain ⟨g1, p1, q1⟩ := nb i k (hs.left hk)
  obtain ⟨g2, p2, q2⟩ := nb k j (hs.right hk)
  have hγ : 0 < min g0 (min g1 g2) := lt_min p0 (lt_min p1 p2)
  have hx : ∀ i' k' j', i ≤ i' → j' ≤ j → StrictSeg (hT α x s) i' j' → MaxAt (hT α x s) i' k' j' →
      Tendsto (fun L => Seg.xi (h L) (Q L) i' k' j') atTop (𝓝 0) := fun i' k' j' _ _ a b => hP.xi i' k' j' a b
  have l1 := insertion_limits (V := vtx α μ x s) hS (Nat.zero_le i) le_rfl hs hk hx
  have l2 := insertion_at (V := vtx α μ x s) hS (Nat.zero_le i) le_rfl hs hk hx (fun i' j' _ _ a b => hP.top i' j' b a) hγ
    (NearOne.mono (q0 hij) (min_le_left _ _) h0)
    (fun e => NearOne.mono (q1 e) ((min_le_right _ _).trans (min_le_left _ _)) h0)
    (fun e => NearOne.mono (q2 e) ((min_le_right _ _).trans (min_le_right _ _)) h0)
  simp only [← edg_eq] at l1 l2
  exact ⟨k, hk, l1.1, l1.2.1, l1.2.2, fun l a b c => lt_of_le_of_lt (l2 l a b c) (by linarith)⟩
end Aux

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
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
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

/-- **The data of the insertion on the finite chains** (13b_precision.tex:91-110), 0 < α ≤ 1/2, every weak limit μ of the root
measures: μ is symmetric, (5.3) holds in all rows, `PointData` holds at almost every x + i(π+s), and near every point at which
(i,j) is strict p_ij = 1 + O(e^{-γrL}) with one γ > 0. -/
theorem point_plane {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        (μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) ∧
        let N := fun k => 𝐍[φ (ψ (χ k))]
        let h := fun (p : ℝ × ℝ) (k l : ℕ) => 𝐡[φ (ψ (χ k))] l (wL (p.1, π + p.2))
        let Q := fun (p : ℝ × ℝ) (k : ℕ) => 𝐐[φ (ψ (χ k)), ω (χ k), p.1, p.2]
        (∀ᵐ p : ℝ × ℝ, PointData α μ p.1 p.2 N (h p) (Q p)) ∧
        ∀ (x₀ s₀ : ℝ) (i j : ℕ), x₀ ≠ 0 → i + 1 < j → StrictSeg (hT α x₀ s₀) i j → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
          ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → NearOne N γ fun k => Seg.p (h p k) (Q p k) i j := by
  have hL := isLen_len h0 h1
  obtain ⟨ψ₁, hψ₁, n1⟩ := near_plane hF hr h0 h1 hm hν (by linarith) hn hz hφ
  have hφ₁ : StrictMono fun k => φ (ψ₁ k) := hφ.comp hψ₁
  obtain ⟨ψ₂, hψ₂, h2⟩ := lim_seq hF hr h0 h1 hm hν hν' hn hz hφ₁
  refine ⟨fun k => ψ₁ (ψ₂ k), hψ₁.comp hψ₂, ?_⟩
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a2 : ∀ᵐ p : ℝ × ℝ, Gen α p.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_gen α)
  have a4 := pos_path h0 h1 hν hν' hz
  filter_upwards [n1 ψ₂ hψ₂, h2] with ω w1 w2 χ μ _ hχ hμ
  have hφ₂ : StrictMono fun k => φ (ψ₁ (ψ₂ (χ k))) := (hφ₁.comp hψ₂).comp hχ
  have hφ' := hφ₂.tendsto_atTop
  have hN : Tendsto (fun k => 𝐍[φ (ψ₁ (ψ₂ (χ k)))]) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ'
  have w3 := w2.sub hχ
  obtain ⟨d1, -, d3⟩ := diff_path hF hr h0 h1 hm hν hν' hn hz hφ₂ (fun k => ω (χ k)) w3 hμ
  have hD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j :=
    fun j h2 h3 => dRow hL (eq_reg hL b z) (eq_prim_J hL b z) d3 h2 h3
  have a3 := ptF_seq hφ' w3
  have near : ∀ (x₀ s₀ : ℝ) (i j : ℕ), x₀ ≠ 0 → i + 1 < j → StrictSeg (hT α x₀ s₀) i j → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
      ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → NearOne (fun k => 𝐍[φ (ψ₁ (ψ₂ (χ k)))]) γ fun k =>
        Seg.p (fun l : ℕ => 𝐡[φ (ψ₁ (ψ₂ (χ k)))] l (wL (p.1, π + p.2))) (𝐐[φ (ψ₁ (ψ₂ (χ k))), ω (χ k), p.1, p.2]) i j :=
      fun x₀ s₀ i j hx hij hs => by
    obtain ⟨ε, γ, e1, e2, e3⟩ := w1 x₀ s₀ i j hx hij hs
    refine ⟨ε, γ, e1, e2, e3.mono fun p hp hd => ?_⟩
    obtain ⟨K, hK⟩ := hp hd
    exact ⟨K, hχ.tendsto_atTop.eventually hK⟩
  have a5 := ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun j : ℕ =>
    ae_of_near (S := {p : ℝ × ℝ | p.1 ≠ 0 ∧ i + 1 < j ∧ StrictSeg (hT α p.1 p.2) i j})
      (P := fun p => ∃ γ : ℝ, 0 < γ ∧ NearOne (fun k => 𝐍[φ (ψ₁ (ψ₂ (χ k)))]) γ fun k =>
        Seg.p (fun l : ℕ => 𝐡[φ (ψ₁ (ψ₂ (χ k)))] l (wL (p.1, π + p.2))) (𝐐[φ (ψ₁ (ψ₂ (χ k))), ω (χ k), p.1, p.2]) i j)
      fun x hx => by
        obtain ⟨ε, γ, e1, e2, e3⟩ := near x.1 x.2 i j hx.1 hx.2.1 hx.2.2
        exact ⟨ε, e1, e3.mono fun p hp hd => ⟨γ, e2, hp hd⟩⟩
  refine ⟨⟨d1, hD⟩, ?_, near⟩
  filter_upwards [a1, a2, a3, a4, a5, vertex_diff hL hD] with p b1 b2 b3 b4 b5 b6
  refine ⟨fun j₀ => seqAB_ptF (W := fun s => VP μ s p.1) hL b1 b3 b6 j₀, fun i j hij hs => ?_,
    fun i j hij hs => b5 i j ⟨b1, hij, hs⟩, fun i k j hs hk => ?_⟩
  · obtain ⟨c, h5, -⟩ := children_at hL b3 b4 b1 b2 hij hs
    exact ⟨c, h5⟩
  · obtain ⟨c, h5, g₁, g₂, A, B, -, -, h6, -⟩ :=
      children_at hL b3 b4 b1 b2 (by have := hk.1; have := hk.2.1; omega) hs
    obtain rfl := hk.uniq h5
    exact h6.zero hN

/-- **13b_precision.tex:104-113 for the finite chains**, 0 < α ≤ 1/2, every weak limit μ, almost every x + i(π+s), every strict
segment (i,j) of length at least two. -/
theorem insertion_plane {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p : ℝ × ℝ, ∀ i j : ℕ, i + 1 < j → StrictSeg (hT α p.1 p.2) i j →
          let N := fun k => 𝐍[φ (ψ (χ k))]
          let h := fun k l : ℕ => 𝐡[φ (ψ (χ k))] l (wL (p.1, π + p.2))
          let Q := fun k : ℕ => 𝐐[φ (ψ (χ k)), ω (χ k), p.1, p.2]
          let 𝓛 := edg α μ p.1 p.2
          ∃ k, MaxAt (hT α p.1 p.2) i k j ∧
            Lm N (fun n => Fu (h n) (Q n) (i+1) j) (vtx α μ p.1 p.2 (i+1) + vtx α μ p.1 p.2 j + 𝓛 k) ∧
            (∀ e, MaxAt (hT α p.1 p.2) i e k → Lm N (fun n => aL (h n) (Q n) i k j) (𝓛 e - 𝓛 k)) ∧
            (∀ e, MaxAt (hT α p.1 p.2) k e j → Lm N (fun n => aR (h n) (Q n) i k j) (𝓛 e - 𝓛 k)) ∧
            ∀ l, i < l → l < j → l ≠ k → 𝓛 l < 𝓛 k := by
  obtain ⟨ψ, hψ, h2⟩ := point_plane hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  obtain ⟨-, c2, -⟩ := hω χ μ hχ hμ
  exact c2.mono fun p hp i j hij hs => insertion_point hp hij hs

/-- **Local uniform strict margins** (13b_precision.tex:113): near every point at which k is the only strongest interior edge of
the strict segment (i,j). -/
theorem margin_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    (μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) ∧
    ∀ (x₀ s₀ : ℝ) (i k j : ℕ), x₀ ≠ 0 → StrictSeg (hT α x₀ s₀) i j → MaxAt (hT α x₀ s₀) i k j → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
      ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, i < l → l < j → l ≠ k →
        edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 k - γ := fun φ hφ => by
  obtain ⟨ψ, hψ, h2⟩ := point_plane hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hω χ μ hχ hμ
  refine ⟨c1, fun x₀ s₀ i k j hx hs hk => ?_⟩
  have hn0 : ∀ᶠ n : ℕ in atTop, 0 ≤ 𝐍[φ (ψ (χ n))] := Eventually.of_forall fun _ => Nat.cast_nonneg _
  have nb : ∀ a' b', StrictSeg (hT α x₀ s₀) a' b' → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε →
      a' + 1 < b' → NearOne (fun n => 𝐍[φ (ψ (χ n))]) γ fun n =>
        Seg.p (fun l : ℕ => 𝐡[φ (ψ (χ n))] l (wL (p.1, π + p.2))) (𝐐[φ (ψ (χ n)), ω (χ n), p.1, p.2]) a' b' :=
      fun a' b' hab => by
    by_cases h1 : a' + 1 < b'
    · obtain ⟨ε, γ, e1, e2, e3⟩ := c3 x₀ s₀ a' b' hx h1 hab
      exact ⟨ε, γ, e1, e2, e3.mono fun p hp hd _ => hp hd⟩
    · exact ⟨1, 1, one_pos, one_pos, ae_of_all _ fun p _ h2 => absurd h2 h1⟩
  obtain ⟨ε₀, g0, r0, p0, q0⟩ := nb i j hs
  obtain ⟨ε₁, g1, r1, p1, q1⟩ := nb i k (hs.left hk)
  obtain ⟨ε₂, g2, r2, p2, q2⟩ := nb k j (hs.right hk)
  obtain ⟨ε₃, r3, q3⟩ := Metric.eventually_nhds_iff.1 (maxAt_open hx hs hk)
  refine ⟨min (min ε₀ ε₁) (min ε₂ ε₃), min g0 (min g1 g2), lt_min (lt_min r0 r1) (lt_min r2 r3), lt_min p0 (lt_min p1 p2), ?_⟩
  filter_upwards [c2, q0, q1, q2] with p hP s0 s1 s2 hd l l1 l2 l3
  obtain ⟨⟨d0, d1⟩, d2, d3⟩ := (lt_min_iff.1 hd).imp lt_min_iff.1 lt_min_iff.1
  obtain ⟨hs', hk'⟩ := q3 d3
  rw [edg_eq, edg_eq]
  exact insertion_at (V := vtx α μ p.1 p.2) (hP.seq j) (Nat.zero_le i) le_rfl hs' hk'
    (fun i' k' j' _ _ a b => hP.xi i' k' j' a b) (fun i' j' _ _ a b => hP.top i' j' b a) (lt_min p0 (lt_min p1 p2))
    (NearOne.mono (s0 d0 (by omega)) (min_le_left _ _) hn0)
    (fun e => NearOne.mono (s1 d1 e) ((min_le_right _ _).trans (min_le_left _ _)) hn0)
    (fun e => NearOne.mono (s2 d2 e) ((min_le_right _ _).trans (min_le_right _ _)) hn0) l l1 l2 l3
end Chain

#print axioms point_plane
#print axioms insertion_plane
#print axioms margin_plane

end XXZ.AnnalsGibbs.TBA.Original

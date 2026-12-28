import Original56.PathPair
import Original56.PathCont

/-!
The limits of the path argument are the functions I_D(b(τ),z(τ)) of (3.15); all fields of `Seg.PathAB` hold for samples of the
chains; C_ij at b = z = 0 (09_segments.tex:121-140).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


section Move
variable {per : Bool} {α a g : ℝ} {L N : ℕ} {τ : ℂ → ℂ} {c : Fin (N+1) → ℂ}

/-- The functions F_ij of the recursion are the sums (2.8) with the Baxter polynomial. -/
theorem holExt_poly {t : ℝ} (h : Bax.Solves (ends per a g) Complex.sinh Complex.cosh (t * Complex.I) L τ c) :
    HolExt ((ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
      (Bax.poly Complex.sinh Complex.cosh c (ends per a g)) t {0} (fusedT (ends per a g) Complex.sinh Complex.cosh t L τ) := by
  have hη : (Complex.sinh (t * Complex.I)).re = 0 := by rw [Complex.sinh_mul_I]; simp [← Complex.ofReal_sin]
  exact holExt_of_TQ (E := {0}) (t := t) (ends per a g) Complex.differentiable_sinh Complex.differentiable_cosh hη
    (fun _ hw => Har.reg_plane hw) (fun v hv h0 => hv (by
      have h1 : Complex.sin (v * Complex.I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
      have h2 := congrArg Complex.im hk
      rw [Complex.mul_I_im, show ((k:ℂ) * π).im = 0 by simp] at h2
      exact h2)) L h.hol h.TQ

/-- The sums of the segment (u+i, v+i) at w = x + i(π+s) are those of (u,v) at w = ζ + iφ_D - Dη, up to the end factor k_i. -/
theorem fused_move (h : Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L τ c) {p : ℝ × ℝ}
    (hx : p.1 ≠ 0) (hq : ∀ l, qA per α a g c p l ≠ 0) {i r : ℕ} {y : ℝ} {n : ℤ}
    (hs : p.2 + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) {u v : ℕ} (huv : u < v) :
    ‖Fu (eA per α a g L p) (qA per α a g c p) (u+i) (v+i)‖ =
      ‖Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g) i (wL (p.1, π + p.2)) *
        fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L τ u v (Ang.wP α r (p.1, y))‖ := by
  obtain ⟨m, hm⟩ := Ang.wP_eq α r i n (x := p.1) hs
  obtain ⟨ε, hε, h2⟩ := poly_sign (ends per a g) c
  obtain ⟨ς, -, h3⟩ := zshift (f := fun _ : Unit => Bax.poly Complex.sinh Complex.cosh c (ends per a g)) hε (fun _ w => h2 w) m
  have hre : (Ang.wP α r (p.1, y)).re = p.1 := by rw [← Inv.shiftD_wP, shiftD_re, wL_re]
  have hQ : ∀ l : ℕ, Bax.poly Complex.sinh Complex.cosh c (ends per a g)
      (Ang.wP α r (p.1, y) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 := fun l h0 => by
    have h4 : Bax.poly Complex.sinh Complex.cosh c (ends per a g)
        (Ang.wP α r (p.1, y) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I + m * (2 * (π * Complex.I))) =
        ς * Bax.poly Complex.sinh Complex.cosh c (ends per a g)
          (Ang.wP α r (p.1, y) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) := h3 () _
    have h5 : wL (p.1, π + p.2) + ((2*((l+i : ℕ):ℝ) - 1) * (π*α) : ℝ) * Complex.I =
        Ang.wP α r (p.1, y) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I + m * (2 * (π * Complex.I)) := by
      push_cast at hm ⊢
      linear_combination hm
    refine hq (l+i) ?_
    change Bax.poly Complex.sinh Complex.cosh c (ends per a g)
      (wL (p.1, π + p.2) + ((2*((l+i : ℕ):ℝ) - 1) * (π*α) : ℝ) * Complex.I) = 0
    rw [h5, h4, h0, mul_zero]
  have hF := (holExt_poly h).eq u v huv (Ang.wP α r (p.1, y)) (by rw [hre]; exact hx) hQ
  have he := Ang.Edge.edgeP (ends per a g) (π*α) L
  have hQp : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh c (ends per a g) (w + (2 * π : ℝ) * Complex.I) =
      ς * Bax.poly Complex.sinh Complex.cosh c (ends per a g) w := ⟨ε, hε, fun w => by
    rw [← h2, show w + (2 * π : ℝ) * Complex.I = w + 2 * (π * Complex.I) by push_cast; ring]⟩
  have c1 := Ang.fused_tr (Q := Bax.poly Complex.sinh Complex.cosh c (ends per a g)) he i u v (wL (p.1, π + p.2))
  rw [hm] at c1
  change ‖Lim.fused ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (Bax.poly Complex.sinh Complex.cosh c (ends per a g)) (π*α) (u+i) (v+i) (wL (p.1, π + p.2))‖ = _
  rw [c1, norm_mul, norm_mul, Ang.fused_zper he hQp, hF]

theorem fac_ne {i : ℕ} {p : ℝ × ℝ} (h : eA per α a g L p i ≠ 0) :
    Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g) i (wL (p.1, π + p.2)) ≠ 0 := fun h0 => by
  have h1 := (Ang.Edge.edgeP (ends per a g) (π*α) L).tr i 0 (wL (p.1, π + p.2))
  rw [h0, zero_mul, Nat.zero_add] at h1
  exact h h1

/-- The heights of the two ends of a strict segment in the variable ζ = x + iy. -/
theorem hT_ends (α : ℝ) {r i : ℕ} {n : ℤ} {x y s : ℝ}
    (h : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) :
    hT α x s i = Real.log ‖Complex.sinh (Ang.wP α r (x, y) / 2)‖ ∧
    hT α x s (i + dimR α r) = Real.log ‖Complex.sinh (Ang.wP α r (x, y) / 2 + dimR α r * ((π*α : ℝ) * Complex.I))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α r
  have h1 : ((row α r).u + (row α r).v) * (π * α) = π * (1 - (row α r).σ * (row α r).d) - m * π := by
    rw [← hm]; unfold Ang.phD; ring
  have e0 : Ang.edgeH α 0 (Ang.wP α r (x, y)) = Real.log ‖Complex.sinh (Ang.wP α r (x, y) / 2)‖ := by
    unfold Ang.edgeH; rw [Nat.cast_zero, zero_mul, add_zero]
  have eD : Ang.edgeH α (dimR α r) (Ang.wP α r (x, y)) = Ang.Th x (y - (row α r).σ * π * (row α r).d) := Ang.edgeH_D α r x y
  constructor
  · change Ang.Th x (s + 2 * i * (π*α)) = _
    rw [h, Ang.Th_per, ← e0, Ang.edgeH_zero]
  · have h2 : s + 2 * ((i + dimR α r : ℕ) : ℝ) * (π*α) =
        (y - (row α r).σ * π * (row α r).d) + ((n + 1 - m : ℤ) : ℝ) * (2*π) := by
      unfold dimR; push_cast; linear_combination h + 2 * h1
    change Ang.Th x (s + 2 * ((i + dimR α r : ℕ) : ℝ) * (π*α)) = Ang.edgeH α (dimR α r) (Ang.wP α r (x, y))
    rw [h2, Ang.Th_per, eD]

theorem lg_move {N : ℝ} {U k F : ℂ} {A ε : ℝ} (h : ‖U‖ = ‖k * F‖) (hk : k ≠ 0) (hF : F ≠ 0) (h1 : |lg N k| < ε/2)
    (h2 : |lg N F - A| < ε/2) : U ≠ 0 ∧ |lg N U - A| < ε := by
  have h3 : U ≠ 0 := by rw [← norm_ne_zero_iff, h, norm_ne_zero_iff]; exact mul_ne_zero hk hF
  refine ⟨h3, ?_⟩
  rw [Ang.lg_norm h, Seg.lg_mul hk hF]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Move

section Path
variable {per : Bool} {α a g : ℝ} (G : General.Frames per (π*α) a g) (h0 : 0 < α) (h1 : α ≤ 1/2) {T : Type} [TopologicalSpace T]
  [PreconnectedSpace T] {d : Schedule T} {r₀ : T} {zf νf : T → ℝ} (ht : General.Thermal d r₀ (π*α) zf νf)
include h0 h1 ht

/-- The limits of `pairs_path` are the functions I_D(b(τ),z(τ)) of (3.15). -/
theorem pair_value : ∀ᵐ p : ℝ × ℝ, ∀ i r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ len α → ∀ y : ℝ, |y| < π * (row α r).c → ∀ n : ℤ,
    p.2 + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) → ∀ τ, ∀ ε : ℝ, 0 < ε →
    Likely (pathLaw G d τ) fun L ω =>
      let I := JD α (hE (len α) α (d.coupling τ) (zf τ)) r p.1 y
      PairAt (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i (i + dimR α r)
        (hT α p.1 p.2 i + I) (hT α p.1 p.2 (i + dimR α r) - I) ε := by
  have a3 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  filter_upwards [regular_path G h0 h1 ht, a3] with p hreg hx i r hr hr2 y hy n hs τ ε hε
  have hI := (Ang.second_identity_easyPlane h0 h1 (d.coupling τ) (zf τ) hr hr2).1
  have hKU : ({(p.1 : ℂ) + y * Complex.I} : Set ℂ) ⊆ offLines (π * (row α r).c) {0} :=
    singleton_subset_iff.2 ⟨by simpa using hy, by simpa using hx⟩
  have h2 : Likely (pathLaw G d τ) _ := Steps.pot_plane (m := fun L => (d.m τ L : ℕ)) (V := fun L => G.V L (d.m τ L))
    (f := fun L => G.F L (d.m τ L)) (q := fun L => G.Q L (d.m τ L)) (fun L => G.fixed L (d.m τ L)) h0 h1
    (fun L => Nat.le_of_lt_succ (d.m τ L).isLt) (ht.pos τ) (ht.lt τ) (ht.freq τ) (ht.slope τ) hr hr2 hI isCompact_singleton
    hKU (half_pos hε)
  have h3 : Tendsto (fun L => lg (nA per a g L) (Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g) i
      (wL (p.1, π + p.2)))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (nA_tendsto per a g)
  obtain ⟨e1, e2⟩ := hT_ends α (x := p.1) hs
  refine h2.mono ((Metric.tendsto_nhds.1 h3 (ε/2) (half_pos hε)).mono fun L hL ω h => ?_)
  rw [Real.dist_eq, sub_zero] at hL
  have e : shiftD (π*α) (Ang.phD α r) (dimR α r) ((p.1:ℂ) + y * Complex.I) = Ang.wP α r (p.1, y) :=
    Inv.shiftD_wP α r (p.1, y)
  have r1 : ((p.1:ℂ) + y * Complex.I).re = p.1 := by simp
  have r2 : ((p.1:ℂ) + y * Complex.I).im = y := by simp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h _ (mem_singleton _)
  rw [e] at b1 b3
  rw [e, r1, r2] at b2 b4
  have hS := fixed_solves (G.fixed L (d.m τ L)) ω
  have hq := hreg.2 ⟨L, d.m τ L, ω⟩
  have hD : 0 < dimR α r := Nat.add_pos_left (u_pos α r hr) _
  have k0 := fac_ne (hreg.1 L i)
  have k1 := fused_move (u := 0) (v := dimR α r) hS hx hq hs hD
  have k2 := fused_move (u := 1) (v := dimR α r + 1) hS hx hq hs (by omega)
  rw [show 0 + i = i by omega, show dimR α r + i = i + dimR α r by omega] at k1
  rw [show 1 + i = i + 1 by omega, show dimR α r + 1 + i = i + dimR α r + 1 by omega] at k2
  have f1 := lg_move k1 k0 b1 hL b2
  have f2 := lg_move k2 k0 b3 hL b4
  rw [← e1] at f1
  rw [← e2] at f2
  exact ⟨f1, f2⟩

/-- **All fields of `Seg.PathAB` for the actual chains.**  B is any family of events whose probability does not tend to zero. -/
theorem pathAB_path : ∀ᵐ p : ℝ × ℝ, ∀ i₀ j₀ : ℕ, ∃ (γ : ℝ) (I : T → ℕ → ℕ → ℝ),
    ∀ B : ∀ (τ : T) (L : ℕ), Set (XXZ.Sector L (d.m τ L)), (∀ τ, ¬ Likely (pathLaw G d τ) fun L ω => ω ∉ B τ L) →
      ∃ (l : T → ℕ → ℕ) (ω : ∀ (τ : T) (n : ℕ), XXZ.Sector (l τ n) (d.m τ (l τ n))), (∀ τ n, ω τ n ∈ B τ (l τ n)) ∧
        PathAB univ (hT α p.1 p.2) I (fun τ n => nA per a g (l τ n)) (fun τ n => eA per α a g (l τ n) p)
          (fun τ n => qA per α a g (G.Q (l τ n) (d.m τ (l τ n)) (ω τ n)) p) i₀ j₀ γ r₀ := by
  classical
  filter_upwards [pairs_path G h0 h1 ht, regular_path G h0 h1 ht] with p hp hreg i₀ j₀
  obtain ⟨γ, hγ, hE, hM, hP⟩ := hp j₀
  have hP' : ∀ u : ℕ × ℕ, ∃ I : T → ℝ, u.2 ≤ j₀ → StrictSeg (hT α p.1 p.2) u.1 u.2 → Continuous I ∧
      I r₀ = Seg.cD (u.2-u.1) * (hT α p.1 p.2 u.2 - hT α p.1 p.2 u.1) ∧ ∀ τ,
      (∀ ε : ℝ, 0 < ε → Likely (pathLaw G d τ) fun L ω =>
        PairAt (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) u.1 u.2
          (hT α p.1 p.2 u.1 + I τ) (hT α p.1 p.2 u.2 - I τ) ε) ∧
      Likely (pathLaw G d τ) fun L ω =>
        ‖Seg.p (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) u.1 u.2 - 1‖ ≤ Real.exp (-(γ * nA per a g L)) := by
    intro u
    by_cases hu : u.2 ≤ j₀ ∧ StrictSeg (hT α p.1 p.2) u.1 u.2
    · obtain ⟨I, hI⟩ := hP u.1 u.2 hu.1 hu.2
      exact ⟨I, fun _ _ => hI⟩
    · exact ⟨fun _ => 0, fun h2 h3 => absurd ⟨h2, h3⟩ hu⟩
  choose I hI using hP'
  refine ⟨γ, fun τ i j => I (i, j) τ, fun B hB => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ), ∀ i j, i ≤ j₀ → j ≤ j₀ → (i, j) ∈ S :=
    ⟨Finset.range (j₀+1) ×ˢ Finset.range (j₀+1), fun i j h2 h3 =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h2), Finset.mem_range.2 (Nat.lt_succ_of_le h3)⟩⟩
  have hA : ∀ (τ : T) (n : ℕ), Likely (pathLaw G d τ) fun L ω => n ≤ L ∧
      (∀ u ∈ S, u.2 ≤ j₀ → StrictSeg (hT α p.1 p.2) u.1 u.2 →
        PairAt (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) u.1 u.2
          (hT α p.1 p.2 u.1 + I u τ) (hT α p.1 p.2 u.2 - I u τ) (1/((n:ℝ)+1)) ∧
        ‖Seg.p (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) u.1 u.2 - 1‖ ≤ Real.exp (-(γ * nA per a g L))) ∧
      ∀ i ∈ Finset.range (j₀+1), |lg (nA per a g L) (eA per α a g L p i) - hT α p.1 p.2 i| < 1/((n:ℝ)+1) := by
    intro τ n
    have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    refine (Likely.of_eventually ((eventually_ge_atTop n).mono fun L hL _ => hL)).and
      ((Likely.finset S fun u _ => ?_).and (Likely.finset _ fun i _ => hE τ i _ hn))
    by_cases hu : u.2 ≤ j₀ ∧ StrictSeg (hT α p.1 p.2) u.1 u.2
    · obtain ⟨-, -, h3⟩ := hI u hu.1 hu.2
      exact (((h3 τ).1 _ hn).and (h3 τ).2).mono (Eventually.of_forall fun L ω hω _ _ => hω)
    · exact Likely.of_eventually (Eventually.of_forall fun L ω h2 h3 => absurd ⟨h2, h3⟩ hu)
  choose l ω hω hl using fun (τ : T) (n : ℕ) => (hA τ n).exists_mem (hB τ)
  have hN : ∀ τ, Tendsto (fun n => nA per a g (l τ n)) atTop atTop := fun τ =>
    (nA_tendsto per a g).comp (tendsto_atTop_mono (fun n => (hl τ n).1) tendsto_id)
  have hK := fun (τ : T) (n : ℕ) (i j : ℕ) (hj : j ≤ j₀) (hs : StrictSeg (hT α p.1 p.2) i j) =>
    (hl τ n).2.1 (i, j) (hS i j (hs.1.le.trans hj) hj) hj hs
  refine ⟨l, ω, hω, dense_univ, fun τ _ => ⟨hN τ, fun n i => hreg.1 _ i,
    fun n i => hreg.2 ⟨l τ n, d.m τ (l τ n), ω τ n⟩ i,
    fun i _ hi => tendsto_of_near fun n => (hl τ n).2.2 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)),
    fun i j _ hj hs => ⟨Eventually.of_forall fun n => (hK τ n i j hj hs).1.1.1,
      tendsto_of_near fun n => (hK τ n i j hj hs).1.1.2⟩,
    fun i j _ hj hs => ⟨Eventually.of_forall fun n => (hK τ n i j hj hs).1.2.1,
      tendsto_of_near fun n => (hK τ n i j hj hs).1.2.2⟩⟩,
    fun i j _ hj hs hij => hM i j hj hs hij, fun i j _ hj hs => (hI (i, j) hj hs).1, hγ, fun τ _ i j _ hj hs => ⟨1, ?_⟩,
    fun i j _ hj hs => (hI (i, j) hj hs).2.1⟩
  refine Eventually.of_forall fun n => ?_
  rw [one_mul]
  exact (hK τ n i j hj hs).2

/-- Lemma 5.1 at every parameter by `Seg.PathAB.xi_small`: the conditional path lemma, applied to samples in the bad events. -/
theorem small_of_pathAB : ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
    ∃ γ : ℝ, 0 < γ ∧ ∀ τ, Likely (pathLaw G d τ) fun L ω =>
      ‖Seg.xi (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ +
        ‖Seg.aL (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ +
        ‖Seg.aR (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ ≤ Real.exp (-(γ * nA per a g L)) := by
  classical
  filter_upwards [pathAB_path G h0 h1 ht] with p hp i k j hs hk
  obtain ⟨γ, I, h⟩ := hp i j
  have hU : ∀ τ, ¬ Likely (pathLaw G d τ) fun L ω => ω ∉ (univ : Set (XXZ.Sector L (d.m τ L))) := fun τ h2 => by
    have h4 : ∀ L, (univ : Set (XXZ.Sector L (d.m τ L))) ⊆ {ω | ¬ ω ∉ (univ : Set (XXZ.Sector L (d.m τ L)))} := fun L ω _ =>
      show ¬ ω ∉ (univ : Set (XXZ.Sector L (d.m τ L))) from fun hω => hω (mem_univ ω)
    have h5 : ∀ L, (1 : ℝ≥0∞) ≤ pathLaw G d τ L {ω | ¬ ω ∉ (univ : Set (XXZ.Sector L (d.m τ L)))} := fun L => by
      have h6 : pathLaw G d τ L univ = 1 := by unfold pathLaw; exact measure_univ
      exact h6.ge.trans (measure_mono (h4 L))
    have h7 : Tendsto (fun L => pathLaw G d τ L {ω | ¬ ω ∉ (univ : Set (XXZ.Sector L (d.m τ L)))}) atTop (𝓝 0) := h2
    exact absurd (ge_of_tendsto' h7 h5) (by simp)
  have hγ : 0 < γ := by
    obtain ⟨_, _, _, h2⟩ := h (fun _ _ => univ) hU
    exact h2.pos
  obtain ⟨S, hS⟩ : ∃ S : ∀ (τ : T) (L : ℕ), XXZ.Sector L (d.m τ L) → Prop, ∀ τ L ω, S τ L ω ↔
      ‖Seg.xi (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ +
        ‖Seg.aL (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ +
        ‖Seg.aR (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j‖ ≤ Real.exp (-(γ/2 * nA per a g L)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hL : ∀ τ₀, Likely (pathLaw G d τ₀) (S τ₀) := fun τ₀ => by
    by_contra hc
    have hB : ∀ τ, ¬ Likely (pathLaw G d τ) fun L ω => ω ∉ {ω : XXZ.Sector L (d.m τ L) | τ = τ₀ → ¬ S τ L ω} := fun τ h3 => by
      by_cases h4 : τ = τ₀
      · subst h4
        exact hc (h3.mono (Eventually.of_forall fun L ω h5 =>
          Classical.byContradiction fun h6 => h5 (show τ = τ → ¬ S τ L ω from fun _ => h6)))
      · exact hU τ (h3.mono (Eventually.of_forall fun L ω h5 =>
          (h5 (show τ = τ₀ → ¬ S τ L ω from fun h6 => absurd h6 h4)).elim))
    obtain ⟨l, ω, hω, h2⟩ := h (fun τ L => {ω | τ = τ₀ → ¬ S τ L ω}) hB
    obtain ⟨n, hn⟩ := (h2.xi_small le_rfl le_rfl hs hk (mem_univ τ₀) (half_pos hγ) (half_lt_self hγ)).exists
    have h5 : τ₀ = τ₀ → ¬ S τ₀ (l τ₀ n) (ω τ₀ n) := hω τ₀ n
    exact h5 rfl ((hS τ₀ _ _).2 hn)
  exact ⟨γ/2, half_pos hγ, fun τ => (hL τ).mono (Eventually.of_forall fun L ω h2 => (hS τ L ω).1 h2)⟩

end Path

/-- The family with the single member b = z = 0, m_L/L → 1/2, for the statements at the origin. -/
theorem thermal_origin {α : ℝ} {m : ℕ → ℕ} (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (1/2))) :
    General.Thermal (Rows.single (secF m hm) hi 0) () (π*α) (fun _ => 0) (fun _ => 1/2) where
  c := continuous_const
  field := continuous_const
  init := rfl
  begin_field := rfl
  pos _ := by norm_num
  lt _ := by norm_num
  freq _ := hn
  slope _ := slope_zero 0 _
  bulk _ := clusters 0 0 _

section Given
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b ν : ℝ} [∀ L, Nonempty (XXZ.Sector L (m L))]
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L)

include hF h0 h1 hm in
/-- 09_segments.tex:121-129: at b = z = 0 the factor C_ij is exponentially smaller than A_ij and B_ij. -/
theorem start_C (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (1/2))) : ∀ᵐ p : ℝ × ℝ, ∀ i k j,
    StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
    0 < gapA (hT α p.1 p.2) i k j ∧ 0 < gapB (hT α p.1 p.2) i k j ∧ ∀ ε : ℝ, 0 < ε →
      Likely (gibbs per (π*α) a g V 0) fun L ω =>
        let h := eA per α a g L p; let Q := qA per α a g (q L ω) p; let N := nA per a g L
        Fu h Q (i+1) j ≠ 0 ∧ |lg N (Fu h Q i j / Fu h Q (i+1) j) - gapA (hT α p.1 p.2) i k j| < ε ∧
          |lg N (Fu h Q (i+1) (j+1) / Fu h Q (i+1) j) - gapB (hT α p.1 p.2) i k j| < ε := by
  obtain ⟨G, hG⟩ := frames_of hm hF
  have hi : Gibbs.Bond.Interior m := Gibbs.Bond.interior_of_limit (by norm_num) (by norm_num) hn
  have ht := thermal_origin (α := α) hm hi hn
  filter_upwards [pairs_path G h0 h1 ht, C_path G h0 h1 ht] with p p1 p2 i k j hs hk
  obtain ⟨_, _, _, _, h3⟩ := p1 j
  obtain ⟨I, -, hI, h4⟩ := h3 i j le_rfl hs
  obtain ⟨c, -, hc, h5⟩ := p2 i k j hs hk
  refine ⟨(gap_pos hs hk).1, (gap_pos hs hk).2, fun ε hε => ?_⟩
  have e1 : hT α p.1 p.2 i + I () - c () = gapA (hT α p.1 p.2) i k j := by rw [hI, hc]; exact (gap_eq _ i k j).1
  have e2 : hT α p.1 p.2 j - I () - c () = gapB (hT α p.1 p.2) i k j := by rw [hI, hc]; exact (gap_eq _ i k j).2
  refine (likely_end hm G (fun L => (hG L).1) (fun L => (hG L).2.2) (d := Rows.single (secF m hm) hi 0) (τ := ()) rfl
    (P := fun L n c' => Fu (eA per α a g L p) (qA per α a g c' p) (i+1) j ≠ 0 ∧
      |lg (nA per a g L) (Fu (eA per α a g L p) (qA per α a g c' p) i j / Fu (eA per α a g L p) (qA per α a g c' p) (i+1) j) -
        gapA (hT α p.1 p.2) i k j| < ε ∧
      |lg (nA per a g L) (Fu (eA per α a g L p) (qA per α a g c' p) (i+1) (j+1) /
        Fu (eA per α a g L p) (qA per α a g c' p) (i+1) j) - gapB (hT α p.1 p.2) i k j| < ε)).1 ?_
  refine (((h4 ()).1 _ (half_pos hε)).and (h5 () _ (half_pos hε))).mono (Eventually.of_forall fun L ω hω => ?_)
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, c1, c2, -⟩ := hω
  refine ⟨c1, ?_, ?_⟩
  · rw [← e1]; exact ratio_abs a1 c1 a2 c2
  · rw [← e2]; exact ratio_abs a3 c1 a4 c2

end Given

end XXZ.AnnalsGibbs.TBA.Original.Sel
end

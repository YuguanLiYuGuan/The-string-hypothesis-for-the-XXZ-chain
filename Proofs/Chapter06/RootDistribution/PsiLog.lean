import Original56.RowsPlane
import Original56.DiffPath
import Bridge.StepsPhase

/-!
The exponent of Ψ_U is a difference of two edge potentials (13b_precision.tex:136-142), Δ = cos πα, 0 < α ≤ 1/2.

* `psiO_at`, `psiT_at`: at one point, along a sequence of samples with (3.15), Ψ_U ≠ 0 for large L and [Ψ_U]_L tends to the
  exponent `psO`, resp. `psT`: the two end weights, I_u + I_{D+v} - I_v(x,y-σπd) - I_v(x,y+σπd) for an ordinary row and I_u - I_v
  for the terminal pair.
* `ptF_plane`: along almost every sequence of samples of the finite chains the limits (3.15) hold at almost every point, and every
  weak limit μ of the root measures is symmetric and has the rows (5.3) (`diff_path`); 0 < ν ≤ 1/2.
* `logpsi_ordinary`, `logpsi_terminal`: Ψ_U ≠ 0 for large L and (rL)⁻¹ log|Ψ_U| → 𝓛_{-t'+y}(x) - 𝓛_{t'+y}(x) (the predicate `Lm`)
  for almost every (x,y) near the tie, with
  𝓛_b(x) = log|sinh((x+ib)/2)| - V(x+i(b-a)) - V(x+i(b+a)) for the potential V of μ and ±t' the heights of the two end edges of U.
* `lm_psiV`, `logpsi_terminal_second`: the second string of the last pair, Ψ_V = 1/(mΨ_U), with the two end edges exchanged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original

/-! ### The second string of the last pair -/
section Second
open Lim Seg Plane Ang Har

/-- Ψ_V = 1/(mΨ_U) for the second string of the last pair (13b_precision.tex:37-41).  |m(w)| does not depend on L, so the exponent
of Ψ_V is minus that of Ψ_U. -/
theorem lm_psiV (e : Lim.Ends) {α : ℝ} {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {ς : ℕ → ℂ}
    (hς : ∀ k, ‖ς k‖ = 1) (L : ℕ → ℕ) {F : ℕ → ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {w : ℂ} (hw : w.re ≠ 0) {c : ℝ}
    (h : Lm N (fun k => PsiT (ς k) (F k) u v w) c) :
    Lm N (fun k => PsiV (ς k) (mult e ((π*α : ℝ) * Complex.I) (L k) p s) (F k) u v w) (-c) := by
  have unit : ∀ {f : ℕ → ℂ} {c₀ : ℝ}, 0 < c₀ → (∀ k, ‖f k‖ = c₀) → Lm N f 0 := fun {f c₀} h0 hf =>
    ⟨.of_forall fun k => norm_pos_iff.1 (by rw [hf]; exact h0), by
      simp only [lg, hf]; exact tendsto_const_nhds.div_atTop hN⟩
  have hm0 : ∀ k, mult e ((π*α : ℝ) * Complex.I) (L k) p s w ≠ 0 := fun k =>
    (mult_good e hp (L k) (U := {w}) (by rintro _ rfl; exact hw)).2 w rfl
  have hm : ∀ k, ‖mult e ((π*α : ℝ) * Complex.I) (L k) p s w‖ = ‖mult e ((π*α : ℝ) * Complex.I) (L 0) p s w‖ := fun k => by
    unfold mult
    rw [norm_mul, norm_mul, Bridge.Steps.omega_norm, Bridge.Steps.omega_norm]
  have h2 := (unit one_pos (f := fun k => ς k * ς k) fun k => by rw [norm_mul, hς, one_mul]).div
    ((unit (norm_pos_iff.2 (hm0 0)) hm).mul h)
  rw [zero_add, zero_sub] at h2
  refine h2.congr (.of_forall fun k => ?_)
  have a1 : ς k ≠ 0 := norm_pos_iff.1 (by rw [hς]; exact one_pos)
  have a2 := hm0 k
  unfold PsiV PsiT
  by_cases b1 : F k 0 u w = 0
  · simp [b1]
  by_cases b2 : F k u (u+v) w = 0
  · simp [b2]
  field_simp
end Second

/-! ### One point -/
section Point
open Lim Seg Plane Ang Har Ang.Tie
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {H : ℕ → ℝ → ℝ} {x s : ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}

/-- (3.15) along a subsequence. -/
theorem ptF_sub (h : PtF α H Λ x s N e q) {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop) :
    PtF α H Λ x s (fun k => N (χ k)) (fun k => e (χ k)) (fun k => q (χ k)) where
  hN := h.hN.comp hχ
  he k l := h.he _ l
  hq k l := h.hq _ l
  le l := (h.le l).comp hχ
  lF r h1 h2 i n y hy hs :=
    have a := h.lF r h1 h2 i n y hy hs
    ⟨⟨hχ.eventually a.1.1, a.1.2.comp hχ⟩, hχ.eventually a.2.1, a.2.2.comp hχ⟩

/-- The edge l along the sequence. -/
theorem edge_lm (h : PtF α H Λ x s N e q) (l : ℕ) {c : ℝ} {n : ℤ} (hs : s + 2 * l * (π*α) = c + n * (2*π)) :
    Lm N (fun k => e k l) (Th x c) :=
  ⟨Eventually.of_forall fun k => h.he k l, Ptw.edge h hs⟩

/-- **The exponent of Ψ_U, ordinary row**, at the height y above the tie. -/
theorem psiO_at (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) {y : ℝ}
    (hy : |y| < π * (row α (r+1)).c) (hs : s = y - hgtO α r - π) :
    Lm N (fun k => Fu (e k) (q k) (row α r).v ((row α r).u + (row α r).v) *
        Fu (e k) (q k) 0 ((row α r).u + 2 * (row α r).v) *
        Fu (e k) (q k) ((row α r).u + (row α r).v + 1) ((row α r).u + 2 * (row α r).v + 1) /
      (e k ((row α r).u + (row α r).v) * e k ((row α r).u + 2 * (row α r).v) * Fu (e k) (q k) 0 (row α r).v))
      (psO α H r x y) := by
  have hr := (lt_of_succ h2).le
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h h1 hr
  have tD := Ptw.ty_D h (show 1 ≤ r+1 by omega) h2
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α r
  obtain ⟨n1, n2⟩ := next_D α h1
  have hdd : (row α r).d = (row α r).A - (row α r).c := rfl
  have hyc : |y| < π * (row α r).c := hy.trans_le (mul_le_mul_of_nonneg_left (next_c_le hL r).1 Real.pi_pos.le)
  obtain ⟨b1, b2⟩ := shift_lt hL h1 hr hyc
  have es : hgtO α r = π * (1 - (row α r).σ * (row α r).A) + 2 * (row α r).v * (π*α) := rfl
  rw [es] at hs
  have a1 := (tU.ab (row α r).v (-1) y hyc (by rw [hs]; push_cast; ring)).1
  rw [add_comm (row α r).v] at a1
  have a2 := (tD.ab 0 (-(1 + k)) y hy (by rw [hs, n2, hdd]; push_cast; linear_combination (-(2 * π)) * hk)).1
  rw [n1, n2, zero_add] at a2
  have a3 := (tV.ab ((row α r).u + (row α r).v) (m - 1) _ b1 (by rw [hs, hdd]; push_cast; linear_combination (2 * π) * hm)).2
  rw [show (row α r).u + (row α r).v + (row α r).v + 1 = (row α r).u + 2 * (row α r).v + 1 by omega] at a3
  have a4 := (tV.ab 0 (-(1 + k)) _ b2 (by rw [hs, hdd]; push_cast; linear_combination (-(2 * π)) * hk)).1
  rw [zero_add] at a4
  have e1 := edge_lm h ((row α r).u + (row α r).v) (c := y - (row α r).σ * π * (row α r).A) (n := m - 1)
    (by rw [hs]; push_cast; linear_combination (2 * π) * hm)
  have e2 := edge_lm h ((row α r).u + 2 * (row α r).v) (c := y - (row α r).σ * π * (row α r).d + (row α r).σ * π * (row α r).c)
    (n := m - 1 + k) (by rw [hs, hdd]; push_cast; linear_combination (2 * π) * hm + (2 * π) * hk)
  refine (congrArg (Lm N _) ?_).mp (((a1.mul a2).mul a3).div ((e1.mul e2).mul a4))
  unfold psO
  rw [show y + ((row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c) =
      y + (row α r).σ * π * (row α r).d + -((row α r).σ * π * (row α r).c) by ring,
    show y - (row α r).σ * π * (row α r).d - -((row α r).σ * π * (row α r).c) =
      y - (row α r).σ * π * (row α r).d + (row α r).σ * π * (row α r).c by ring,
    show y + π * ((row α r).σ * (row α r).A) = y + (row α r).σ * π * (row α r).A by ring,
    show y - π * ((row α r).σ * (row α r).A) = y - (row α r).σ * π * (row α r).A by ring]
  ring

/-- **The exponent of Ψ_U, terminal pair**, Ψ_U = ω F_{0u}/F_{u,u+v}, |ω| = 1, at the height y above the tie. -/
theorem psiT_at (hJ : Complete α J) (h : PtF α H (J:ℕ∞) x s N e q) {ς : ℕ → ℂ} (hς : ∀ k, ‖ς k‖ = 1) {y : ℝ}
    (hy : |y| < π * (row α J).c) (hs : s = y - hgtT α J - π) :
    Lm N (fun k => ς k * Fu (e k) (q k) 0 (row α J).u / Fu (e k) (q k) (row α J).u ((row α J).u + (row α J).v))
      (psT α H J x y) := by
  have hL := hJ.isLen
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h hJ.one_le le_rfl
  obtain ⟨⟨m, hm⟩, -⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := by rw [(row_data hL hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  have es : hgtT α J = π * (1 - (row α J).σ * (row α J).A) := rfl
  rw [es] at hs
  have a1 := (tU.ab 0 (-1) y hy (by rw [hs]; push_cast; ring)).1
  rw [zero_add] at a1
  have a2 := (tV.ab (row α J).u (m - 1) y (by rwa [hA]) (by
    rw [hs, hA]; rw [hA] at hm; push_cast; linear_combination (2 * π) * hm)).1
  have a0 : Lm N ς 0 := ⟨Eventually.of_forall fun k h0 => by have := hς k; rw [h0, norm_zero] at this; exact zero_ne_one this,
    tendsto_const_nhds.congr fun k => by unfold lg; rw [hς k, Real.log_one, zero_div]⟩
  refine (congrArg (Lm N _) ?_).mp ((a0.mul a1).div a2)
  unfold psT
  rw [hA, show y + π * ((row α J).σ * (row α J).c) = y + (row α J).σ * π * (row α J).c by ring,
    show y - π * ((row α J).σ * (row α J).c) = y + -((row α J).σ * π * (row α J).c) by ring]
  ring
end Point

/-! ### The chains -/
section Chain
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv
open Ang.Tie (LP)
open Har (PsiO PsiT hgtO hgtT)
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

/-- (3.15) at almost every point along almost every sequence of samples; the weak limits μ of the root measures are symmetric and
have the rows (5.3). -/
theorem ptF_plane {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      (∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ PtF α (Ang.hE (len α) α b z) (len α) p.1 p.2 (fun k => 𝐍[φ (ψ k)])
        (fun k l => 𝐡[φ (ψ k)] l (wL (p.1, π + p.2))) (fun k => 𝐐[φ (ψ k), ω k, p.1, p.2])) ∧
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j := by
  have hL := isLen_len h0 h1
  obtain ⟨ψ, hψ, h2⟩ := lim_seq hF hr h0 h1 hm hν hν' hn hz hφ
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  refine ⟨ψ, hψ, h2.mono fun ω w2 => ⟨a1.and (ptF_seq (hφ.comp hψ).tendsto_atTop w2), fun χ μ _ hχ hμ => ?_⟩⟩
  obtain ⟨d1, -, d3⟩ := diff_path hF hr h0 h1 hm hν hν' hn hz (φ := fun k => φ (ψ (χ k))) ((hφ.comp hψ).comp hχ)
    (fun k => ω (χ k)) (w2.sub hχ) hμ
  exact ⟨d1, fun j h2 h3 => dRow hL (eq_reg hL b z) (eq_prim_J hL b z) d3 h2 h3⟩

/-- **(rL)⁻¹ log|Ψ_U| → 𝓛_{-t'+y} - 𝓛_{t'+y}** (13b_precision.tex:136-141) for every row j with a successor, Ψ_U of (2.8) at
w = x + i(y - g'), g' = t' + 2v_ja: along almost every sequence of samples, for every weak limit μ of the root measures and
for almost every (x,y), |y| < πc_{j+1}.  Here -t' = πσA + π and t' = -πσA + π modulo 2π. -/
theorem logpsi_ordinary {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, 1 ≤ j → ((j+1:ℕ):ℕ∞) ≤ len α → |p.2| < π * (row α (j+1)).c →
          Lm (fun k => 𝐍[φ (ψ (χ k))]) (fun k => PsiO 𝐡[φ (ψ (χ k))]
              (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (φ (ψ (χ k))) (f (φ (ψ (χ k))) (ω (χ k))))
              (row α j).u (row α j).v ((p.1 : ℂ) + (p.2 - hgtO α j : ℝ) * Complex.I))
            (LP α μ (π * ((row α j).σ * (row α j).A) + p.2) p.1 - LP α μ (-(π * ((row α j).σ * (row α j).A)) + p.2) p.1) := by
  have hL := isLen_len h0 h1
  obtain ⟨ψ, hψ, h2⟩ := ptF_plane hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  have hD := (hω.2 χ μ hχ hμ).2
  have hP := hω.1.mono fun p hp => And.intro hp.1 (ptF_sub hp.2 hχ.tendsto_atTop)
  refine ae_all_iff.2 fun j => ?_
  by_cases hj : 1 ≤ j ∧ ((j+1:ℕ):ℕ∞) ≤ len α
  · rw [Measure.volume_eq_prod] at hP ⊢
    have hP' := Lim.ae_shift hP (-hgtO α j - π)
    have hO := psO_ae hL hD hj.1 hj.2
    rw [Measure.volume_eq_prod] at hO
    filter_upwards [hP', hO] with p k1 k2 _ _ hy
    obtain ⟨hx, k3⟩ := k1
    have k4 := psiO_at hL k3 hj.1 hj.2 hy (by ring)
    rw [k2 hy]
    refine k4.congr (Eventually.of_forall fun k => ?_)
    have ew : (p.1 : ℂ) + (p.2 - hgtO α j : ℝ) * Complex.I = wL (p.1, π + (p.2 + (-hgtO α j - π))) := by
      unfold wL; push_cast; ring
    have key := fun (i i' : ℕ) (hi : i < i') => (hol_plane hF hr (φ (ψ (χ k))) (ω (χ k))).eq i i' hi
      (wL (p.1, π + (p.2 + (-hgtO α j - π)))) (by rw [wL_re]; exact hx) fun l => k3.hq k l
    have hv := v_pos α j
    have hu := u_pos α j hj.1
    unfold PsiO
    rw [ew, key _ _ (show (row α j).v < (row α j).u + (row α j).v by omega),
      key _ _ (show 0 < (row α j).u + 2 * (row α j).v by omega),
      key _ _ (show (row α j).u + (row α j).v + 1 < (row α j).u + 2 * (row α j).v + 1 by omega),
      key _ _ (show 0 < (row α j).v from hv)]
    rfl
  · exact ae_of_all _ fun p a b => absurd ⟨a, b⟩ hj

/-- **The same for the terminal pair** at a rational angle, Ψ_U = ω F_{0u}/F_{u,u+v}, ω = ±1, at w = x + i(y - t'). -/
theorem logpsi_terminal {J : ℕ} (hJ : Complete α J) (p₀ : ℤ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
          Lm (fun k => 𝐍[φ (ψ (χ k))]) (fun k => PsiT (((-1 : ℂ)^((ends per a g).r * m (φ (ψ (χ k)))))^p₀)
              (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (φ (ψ (χ k))) (f (φ (ψ (χ k))) (ω (χ k))))
              (row α J).u (row α J).v ((p.1 : ℂ) + (p.2 - hgtT α J : ℝ) * Complex.I))
            (LP α μ (π * ((row α J).σ * (row α J).A) + p.2) p.1 - LP α μ (-(π * ((row α J).σ * (row α J).A)) + p.2) p.1) := by
  have hE := hJ.isLen.eq_len
  obtain ⟨ψ, hψ, h2⟩ := ptF_plane hF hr h0 h1 hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  have hD := (hω.2 χ μ hχ hμ).2
  have hP := hω.1.mono fun p hp => And.intro hp.1 (ptF_sub hp.2 hχ.tendsto_atTop)
  rw [← hE] at hD hP
  rw [Measure.volume_eq_prod] at hP ⊢
  have hP' := Lim.ae_shift hP (-hgtT α J - π)
  have hO := psT_ae hJ hD
  rw [Measure.volume_eq_prod] at hO
  filter_upwards [hP', hO] with p k1 k2 hy
  obtain ⟨hx, k3⟩ := k1
  have k4 := psiT_at hJ k3 (ς := fun k => ((-1 : ℂ)^((ends per a g).r * m (φ (ψ (χ k)))))^p₀) (fun k => omega_norm _ _) hy
    (by ring)
  rw [k2 hy]
  refine k4.congr (Eventually.of_forall fun k => ?_)
  have ew : (p.1 : ℂ) + (p.2 - hgtT α J : ℝ) * Complex.I = wL (p.1, π + (p.2 + (-hgtT α J - π))) := by
    unfold wL; push_cast; ring
  have key := fun (i i' : ℕ) (hi : i < i') => (hol_plane hF hr (φ (ψ (χ k))) (ω (χ k))).eq i i' hi
    (wL (p.1, π + (p.2 + (-hgtT α J - π)))) (by rw [wL_re]; exact hx) fun l => k3.hq k l
  have hv := v_pos α J
  have hu := u_pos α J hJ.one_le
  unfold PsiT
  rw [ew, key _ _ (show 0 < (row α J).u from hu), key _ _ (show (row α J).u < (row α J).u + (row α J).v by omega)]
  rfl

/-- **The second string of the last pair**: the sides of its end edges are exchanged, and Ψ_V = 1/(mΨ_U) has the exponent
𝓛_{t'+y} - 𝓛_{-t'+y}, t' the end edge of the first string U. -/
theorem logpsi_terminal_second {J : ℕ} (hJ : Complete α J) {p₀ : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
          Lm (fun k => 𝐍[φ (ψ (χ k))]) (fun k => Har.PsiV (((-1 : ℂ)^((ends per a g).r * m (φ (ψ (χ k)))))^p₀)
              (Har.mult (ends per a g) ((π*α : ℝ) * Complex.I) (φ (ψ (χ k))) p₀ ((row α J).u + (row α J).v))
              (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (φ (ψ (χ k))) (f (φ (ψ (χ k))) (ω (χ k))))
              (row α J).u (row α J).v ((p.1 : ℂ) + (p.2 - hgtT α J : ℝ) * Complex.I))
            (LP α μ (-(π * ((row α J).σ * (row α J).A)) + p.2) p.1 - LP α μ (π * ((row α J).σ * (row α J).A) + p.2) p.1) := by
  obtain ⟨ψ, hψ, h2⟩ := logpsi_terminal hF hr h0 h1 hm hν hν' hn hz hJ p₀ hφ
  refine ⟨ψ, hψ, h2.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  have hx : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  have hN : Tendsto (fun k => 𝐍[φ (ψ (χ k))]) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (Lim.Ends.r_pos _))
      (hφ.comp (hψ.comp hχ)).tendsto_atTop)
  filter_upwards [hω χ μ hχ hμ, hx] with p k1 k2 hy
  have hw : ((p.1 : ℂ) + (p.2 - hgtT α J : ℝ) * Complex.I).re ≠ 0 := by simpa using k2
  have k3 := lm_psiV (ends per a g) hp hN (ς := fun k => ((-1 : ℂ)^((ends per a g).r * m (φ (ψ (χ k)))))^p₀)
    (fun k => omega_norm _ _) (fun k => φ (ψ (χ k))) hw (k1 hy)
  rwa [neg_sub] at k3
end Chain

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.psiO_at
#print axioms XXZ.AnnalsGibbs.TBA.Original.psiT_at
#print axioms XXZ.AnnalsGibbs.TBA.Original.logpsi_ordinary
#print axioms XXZ.AnnalsGibbs.TBA.Original.logpsi_terminal
#print axioms XXZ.AnnalsGibbs.TBA.Original.logpsi_terminal_second

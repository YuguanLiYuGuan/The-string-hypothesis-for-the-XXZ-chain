import Original56.EdgeOrd
import AnnalsGibbs.ClaudeTBAGapD
import AnnalsGibbs.ClaudeTBATieP

/-!
The insertion of the strongest edge at one point (13b_precision.tex:91-111), Δ = cos πα < 1.

`edgeE`: the exponent H_l - V_l - V_{l+1} of the edge l.  `xi_rate`: |ξ| ≤ Ke^{-2γN} from Proposition 3.2 and ξ → 0.
`insertion_limits`: the exponents of C_ij, a_L and a_R are V_{i+1} + V_j + 𝓛_k and 𝓛_e - 𝓛_k, e the maximum of a child.
`insertion_at`: 𝓛_l ≤ 𝓛_k - γ for all interior edges l ≠ k of a strict segment.  `period_at`: 𝓛_k ≤ 𝓛_0 - γ from the bound of
C_*/h_0.  `edg`, `vtx`: the exponents on the vertical line x + i(π+s) + 2πiαℤ.  `PointData`: the data at a point (x,s) that these
statements use.  `NearOne.mono`: a smaller rate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original

/-! ### EdgePt -/
section Point
open Lim Seg Plane Ang
open Axis (Cyl)

/-- H_l - V_l - V_{l+1}, V_l = V(w+(2l-1)η), the exponent 𝓛 of the edge l (13b_precision.tex:91-94). -/
def edgeE (H V : ℕ → ℝ) (l : ℕ) : ℝ := H l - V l - V (l+1)

/-- 13b_precision.tex:95-98. -/
theorem edgeE_adj (H V : ℕ → ℝ) (l : ℕ) :
    edgeE H V l - edgeE H V (l+1) = H l - H (l+1) - (V l - V (l+1)) - (V (l+1) - V (l+1+1)) := by unfold edgeE; ring

/-- p = 1 + O(e^{-γN}) gives p = 1 + O(e^{-γ'N}) for γ' ≤ γ. -/
theorem NearOne.mono {N : ℕ → ℝ} {γ γ' : ℝ} {p : ℕ → ℂ} (h : NearOne N γ p) (hγ : γ' ≤ γ) (hN : ∀ᶠ L in atTop, 0 ≤ N L) :
    NearOne N γ' p := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K|, (hK.and hN).mono fun L hL => hL.1.trans ?_⟩
  exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hγ hL.2))) (Real.exp_pos _).le
    (abs_nonneg K)

/-- An exponent [a] of a sequence with |a| ≤ K e^{-γN} is at most -γ. -/
theorem le_of_exp_const {N : ℕ → ℝ} {a : ℕ → ℂ} {y γ K : ℝ} (hN : Tendsto N atTop atTop) (ha : Lm N a y)
    (h : ∀ᶠ L in atTop, ‖a L‖ ≤ K * Real.exp (-(γ * N L))) : y ≤ -γ := by
  by_contra hc
  rw [not_le] at hc
  have h1 := exp_small hN (show 0 < (γ + y)/2 by linarith) K
  obtain ⟨L, ⟨h2, h3⟩, h4⟩ := ((h.and (ha.ge_exp hN (show (y - γ)/2 < y by linarith))).and
    (h1.eventually_lt_const one_pos)).exists
  have h4' : K * Real.exp (-((γ + y)/2 * N L)) < 1 := h4
  have h5 : Real.exp ((y - γ)/2 * N L) ≤ K * Real.exp (-(γ * N L)) := h3.trans h2
  have h6 : K * Real.exp (-(γ * N L)) = K * Real.exp (-((γ + y)/2 * N L)) * Real.exp ((y - γ)/2 * N L) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h6] at h5
  have h8 := mul_lt_mul_of_pos_right h4' (Real.exp_pos ((y - γ)/2 * N L))
  linarith

/-- On the branch ξ → 0 the quadratic of 09_segments.tex:102-106 gives |ξ| ≤ K e^{-2γN}. -/
theorem xi_rate {N : ℕ → ℝ} {γ : ℝ} {ξ p₀ p₁ p₂ : ℕ → ℂ} (hN : Tendsto N atTop atTop) (hγ : 0 < γ) (h0 : NearOne N γ p₀)
    (h1 : NearOne N γ p₁) (h2 : NearOne N γ p₂) (hx : Tendsto ξ atTop (𝓝 0))
    (q : ∀ᶠ L in atTop, (p₁ L * (1 - ξ L) - 1) * (p₂ L * (1 - ξ L) - 1) = p₀ L * ξ L) :
    ∃ K : ℝ, ∀ᶠ L in atTop, ‖ξ L‖ ≤ K * Real.exp (-(2 * γ * N L)) := by
  obtain ⟨K₀, h0⟩ := h0
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |K₀| + |K₁| + |K₂| := ⟨_, rfl⟩
  have k0 := abs_nonneg K₀
  have k1 := abs_nonneg K₁
  have k2 := abs_nonneg K₂
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hs : ∀ᶠ L in atTop, A * Real.exp (-(γ * N L)) < 1/2 := (exp_small hN hγ A).eventually_lt_const (by norm_num)
  have hn : ∀ᶠ L in atTop, ‖ξ L‖ < 1/16 := by
    have h := hx.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const (by norm_num)
  refine ⟨22 * A^2, ?_⟩
  filter_upwards [h0, h1, h2, hs, hn, q] with L a0 a1 a2 hs hn q
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(γ * N L)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have e2 : Real.exp (-(2 * γ * N L)) = E ^ 2 := by rw [hE, sq, ← Real.exp_add]; congr 1; ring
  rw [e2]
  rw [← hE] at a0 a1 a2 hs
  have b0 : ‖p₀ L - 1‖ ≤ A * E := a0.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₀]) hE0.le)
  have b1 : ‖p₁ L - 1‖ ≤ A * E := a1.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₁]) hE0.le)
  have b2 : ‖p₂ L - 1‖ ≤ A * E := a2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₂]) hE0.le)
  have hx0 := norm_nonneg (ξ L)
  have hAE : 0 ≤ A * E := mul_nonneg hA0 hE0.le
  have c : ∀ p : ℂ, ‖p - 1‖ ≤ A * E → ‖p * (1 - ξ L) - 1‖ ≤ 2 * (A * E) + ‖ξ L‖ := fun p hp => by
    have e : p * (1 - ξ L) - 1 = (p - 1) * (1 - ξ L) - ξ L := by ring
    have n1 : ‖1 - ξ L‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have n2 : ‖(p - 1) * (1 - ξ L)‖ ≤ A * E * 2 := by rw [norm_mul]; exact mul_le_mul hp n1 (norm_nonneg _) hAE
    rw [e]
    linarith [norm_sub_le ((p - 1) * (1 - ξ L)) (ξ L)]
  have n0 : 1/2 ≤ ‖p₀ L‖ := by
    have h := norm_sub_norm_le (1:ℂ) (p₀ L)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have h3 : ‖p₀ L‖ * ‖ξ L‖ ≤ (2 * (A * E) + ‖ξ L‖) * (2 * (A * E) + ‖ξ L‖) := by
    rw [← norm_mul, ← q, norm_mul]
    exact mul_le_mul (c _ b1) (c _ b2) (norm_nonneg _) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right n0 hx0
  have h5 := mul_nonneg hx0 (sub_nonneg.2 hn.le)
  nlinarith [sq_nonneg (2 * (A * E) - ‖ξ L‖), sq_nonneg (A * E)]

/-- [C_ij] = V_{i+1} + V_j + 𝓛_k (13b_precision.tex:105-110), I_ij = V_j - V_{i+1}. -/
theorem C_lim {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {H V : ℕ → ℝ} {i₀ j₀ i k j : ℕ}
    (hS : SeqAB N H (fun i j => V j - V (i+1)) h Q i₀ j₀) (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j) (hk : MaxAt H i k j)
    (hx : Tendsto (fun L => Seg.xi (h L) (Q L) i k j) atTop (𝓝 0)) :
    Lm N (fun L => Fu (h L) (Q L) (i+1) j) (V (i+1) + V j + edgeE H V k) := by
  have c := (hS.tri hi hj hs hk).lim_C_of_xi hx
  have e : V (i+1) + V j + edgeE H V k = H k - (V k - V (i+1)) + (V j - V (k+1)) := by unfold edgeE; ring
  rw [e]; exact c

section Seq
variable {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {H V : ℕ → ℝ} {i₀ j₀ i k j : ℕ}
  (hS : SeqAB N H (fun i j => V j - V (i+1)) h Q i₀ j₀) (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j) (hk : MaxAt H i k j)
  (hxi : ∀ i' k' j', i ≤ i' → j' ≤ j → StrictSeg H i' j' → MaxAt H i' k' j' →
    Tendsto (fun L => Seg.xi (h L) (Q L) i' k' j') atTop (𝓝 0))
include hS hi hj hs hk hxi

/-- 13b_precision.tex:105-111: [C_ij] = V_{i+1} + V_j + 𝓛_k, [a_L] = 𝓛_e - 𝓛_k, [a_R] = 𝓛_e - 𝓛_k. -/
theorem insertion_limits : Lm N (fun L => Fu (h L) (Q L) (i+1) j) (V (i+1) + V j + edgeE H V k) ∧
    (∀ e, MaxAt H i e k → Lm N (fun L => aL (h L) (Q L) i k j) (edgeE H V e - edgeE H V k)) ∧
    ∀ e, MaxAt H k e j → Lm N (fun L => aR (h L) (Q L) i k j) (edgeE H V e - edgeE H V k) := by
  have t := hS.tri hi hj hs hk
  refine ⟨C_lim hS hi hj hs hk (hxi i k j le_rfl le_rfl hs hk), fun e he => ?_, fun e he => ?_⟩
  · have c := t.lim_aL (C_lim hS hi (hk.2.1.le.trans hj) (hs.left hk) he (hxi i e k le_rfl hk.2.1.le (hs.left hk) he))
    have e1 : edgeE H V e - edgeE H V k = V (i+1) + V k + edgeE H V e + (V j - V (i+1)) - H k - (V j - V (k+1)) := by
      unfold edgeE; ring
    rw [e1]; exact c
  · have c := t.lim_aR (C_lim hS (hi.trans hk.1.le) hj (hs.right hk) he (hxi k e j hk.1.le le_rfl (hs.right hk) he))
    have e1 : edgeE H V e - edgeE H V k = V (k+1) + V j + edgeE H V e - (V j - V (i+1)) - H k + (V k - V (i+1)) := by
      unfold edgeE; ring
    rw [e1]; exact c

/-- 13b_precision.tex:104-113 at one point: the edge k inserted first exceeds all others by the rate γ of Proposition 3.2. -/
theorem insertion_at (top : ∀ i' j', i ≤ i' → j' ≤ j → StrictSeg H i' j' → i' + 1 < j' → ∃ k', MaxAt H i' k' j') {γ : ℝ}
    (hγ : 0 < γ) (q₀ : NearOne N γ fun L => Seg.p (h L) (Q L) i j) (q₁ : i + 1 < k → NearOne N γ fun L => Seg.p (h L) (Q L) i k)
    (q₂ : k + 1 < j → NearOne N γ fun L => Seg.p (h L) (Q L) k j) :
    ∀ l, i < l → l < j → l ≠ k → edgeE H V l ≤ edgeE H V k - γ := by
  have t := hS.tri hi hj hs hk
  have lim := insertion_limits hS hi hj hs hk hxi
  have cr : ∀ a b, i ≤ a → b ≤ j → StrictSeg H a b → ∃ G : ℝ, (∀ᶠ L in atTop, Fu (h L) (Q L) (a+1) b = 0) ∨
      Lm N (fun L => Fu (h L) (Q L) (a+1) b) G := fun a b ha hb hab => by
    rcases (show a + 1 ≤ b from hab.1).eq_or_lt with e1 | e1
    · refine ⟨0, Or.inl (Eventually.of_forall fun L => ?_)⟩
      rw [← e1, Fu_self]
    · obtain ⟨u, hu⟩ := top a b ha hb hab e1
      exact ⟨_, Or.inr (C_lim hS (hi.trans ha) (hb.trans hj) hab hu (hxi a u b ha hb hab hu))⟩
  have hh : ∀ a c b e, i ≤ a → b ≤ j → StrictSeg H a b → MaxAt H a c b → (MaxAt H a e c ∨ MaxAt H c e b) →
      edgeE H V e ≤ edgeE H V c := fun a c b e ha hb hab hc he => by
    have t' := hS.tri (hi.trans ha) (hb.trans hj) hab hc
    have l1 := hab.left hc
    have l2 := hab.right hc
    have g1 : c ≤ j := hc.2.1.le.trans hb
    have g2 : i ≤ c := ha.trans hc.1.le
    have e0 : edgeE H V c = H c - V c - V (c+1) := rfl
    rcases he with he | he
    · obtain ⟨G, hG⟩ := cr c b g2 hb l2
      have c1 : V (a+1) + V c + edgeE H V e + (V b - V (a+1)) - H c - (V b - V (c+1)) ≤ 0 :=
        t'.left_nonpos (C_lim hS (hi.trans ha) (g1.trans hj) l1 he (hxi a e c ha g1 l1 he)) hG
      linarith
    · obtain ⟨G, hG⟩ := cr a c ha g1 l1
      have c1 : V (c+1) + V b + edgeE H V e - (V b - V (a+1)) - H c + (V c - V (a+1)) ≤ 0 :=
        t'.right_nonpos hG (C_lim hS (hi.trans g2) (hb.trans hj) l2 he (hxi c e b g2 hb l2 he))
      linarith
  have xb : ∃ K : ℝ, ∀ᶠ L in atTop, ‖Seg.xi (h L) (Q L) i k j‖ ≤ K * Real.exp (-(γ * N L)) := by
    rcases (show i + 1 ≤ k from hk.1).eq_or_lt with e1 | e1
    · refine ⟨0, Eventually.of_forall fun L => ?_⟩
      have z : Seg.xi (h L) (Q L) i k j = 0 := by unfold Seg.xi; rw [← e1, Fu_self, zero_mul, zero_div]
      simp [z]
    rcases (show k + 1 ≤ j from hk.2.1).eq_or_lt with e2 | e2
    · refine ⟨0, Eventually.of_forall fun L => ?_⟩
      have z : Seg.xi (h L) (Q L) i k j = 0 := by unfold Seg.xi; rw [← e2, Fu_self, mul_zero, zero_div]
      simp [z]
    obtain ⟨K, hK⟩ := xi_rate hS.hN hγ q₀ (q₁ e1) (q₂ e2) (hxi i k j le_rfl le_rfl hs hk) (t.ids.mono fun L g => by
      beta_reduce; rw [← g.2.2.1, ← g.2.2.2.1, ← g.2.1]; ring)
    refine ⟨|K|, ?_⟩
    filter_upwards [hK, hS.hN.eventually_ge_atTop 0] with L h1 h2
    refine h1.trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg K))
    nlinarith [mul_nonneg hγ.le h2]
  have ab : ∀ (p' : ℕ → ℂ) (a : ℕ → ℂ), NearOne N γ p' →
      (∀ᶠ L in atTop, 1 + a L = p' L * (1 - Seg.xi (h L) (Q L) i k j)) →
      ∃ K : ℝ, ∀ᶠ L in atTop, ‖a L‖ ≤ K * Real.exp (-(γ * N L)) := by
    rintro p' a ⟨K₁, h1⟩ h2
    obtain ⟨K₂, h3⟩ := xb
    have h4 : ∀ᶠ L in atTop, ‖Seg.xi (h L) (Q L) i k j‖ < 1 := by
      have h' := (hxi i k j le_rfl le_rfl hs hk).norm
      rw [norm_zero] at h'
      exact h'.eventually_lt_const zero_lt_one
    refine ⟨2 * |K₁| + K₂, ?_⟩
    filter_upwards [h1, h2, h3, h4] with L c1 c2 c3 c4
    have e1 : a L = (p' L - 1) * (1 - Seg.xi (h L) (Q L) i k j) - Seg.xi (h L) (Q L) i k j := by linear_combination c2
    have n1 : ‖1 - Seg.xi (h L) (Q L) i k j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have hE := Real.exp_pos (-(γ * N L))
    have n2 : ‖p' L - 1‖ ≤ |K₁| * Real.exp (-(γ * N L)) := c1.trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) hE.le)
    have n3 : ‖(p' L - 1) * (1 - Seg.xi (h L) (Q L) i k j)‖ ≤ |K₁| * Real.exp (-(γ * N L)) * 2 := by
      rw [norm_mul]; exact mul_le_mul n2 n1 (norm_nonneg _) (by positivity)
    have n4 := norm_sub_le ((p' L - 1) * (1 - Seg.xi (h L) (Q L) i k j)) (Seg.xi (h L) (Q L) i k j)
    have e3 : (2 * |K₁| + K₂) * Real.exp (-(γ * N L)) = |K₁| * Real.exp (-(γ * N L)) * 2 + K₂ * Real.exp (-(γ * N L)) := by ring
    rw [e1, e3]; linarith
  refine insertion_margin (E := edgeE H V) (γ := γ) top hs hh hk fun e he => ?_
  rcases he with he | he
  · have e1 : i + 1 < k := by have := he.1; have := he.2.1; omega
    obtain ⟨K, hK⟩ := ab _ (fun L => aL (h L) (Q L) i k j) (q₁ e1) (t.ids.mono fun L g => g.2.2.1)
    have := le_of_exp_const hS.hN (lim.2.1 e he) hK
    linarith
  · have e1 : k + 1 < j := by have := he.1; have := he.2.1; omega
    obtain ⟨K, hK⟩ := ab _ (fun L => aR (h L) (Q L) i k j) (q₂ e1) (t.ids.mono fun L g => g.2.2.2.1)
    have := le_of_exp_const hS.hN (lim.2.2 e he) hK
    linarith
end Seq

/-- 13b_precision.tex:117-119 at one point: a period of S edges that starts at the closest edge 0. -/
theorem period_at {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {H V : ℕ → ℝ} {S k : ℕ} {γ K : ℝ} (hN : Tendsto N atTop atTop)
    (hh : ∀ L, h L 0 ≠ 0) (h0 : Tendsto (fun L => lg (N L) (h L 0)) atTop (𝓝 (H 0)))
    (hC : Lm N (fun L => Fu (h L) (Q L) 1 S) (V 1 + V S + edgeE H V k)) (hV : V S = V 0)
    (hb : ∀ᶠ L in atTop, ‖Fu (h L) (Q L) 1 S / h L 0‖ ≤ K * Real.exp (-(γ * N L))) :
    edgeE H V k ≤ edgeE H V 0 - γ := by
  have h1 : Lm N (fun L => h L 0) (H 0) := ⟨Eventually.of_forall hh, h0⟩
  have h2 := le_of_exp_const hN (hC.div h1) hb
  rw [hV] at h2
  have e0 : edgeE H V 0 = H 0 - V 0 - V 1 := rfl
  linarith

/-- V_l and 𝓛_l on the vertical line x + i(π+s) + 2iaℤ, a = πα. -/
def vtx (α : ℝ) (μ : Measure Cyl) (x s : ℝ) (l : ℕ) : ℝ := VP μ (s + (2*(l:ℝ) - 1) * (π*α)) x
def edg (α : ℝ) (μ : Measure Cyl) (x s : ℝ) (l : ℕ) : ℝ := Tie.LP α μ (s + 2*(l:ℝ)*(π*α)) x

theorem edg_eq (α : ℝ) (μ : Measure Cyl) (x s : ℝ) (l : ℕ) : edg α μ x s l = edgeE (hT α x s) (vtx α μ x s) l := by
  have e1 : s + 2*(l:ℝ)*(π*α) - π*α = s + (2*(l:ℝ) - 1) * (π*α) := by ring
  have e2 : s + 2*(l:ℝ)*(π*α) + π*α = s + (2*((l+1 : ℕ):ℝ) - 1) * (π*α) := by push_cast; ring
  unfold edg edgeE hT vtx Tie.LP
  rw [e1, e2]

/-- (3.15) and (5.3) at one point give the data `SeqAB` on every interval of edges. -/
theorem seqAB_ptF {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} {x s : ℝ} {W : ℝ → ℝ} (hL : IsLen α Λ)
    (hx : x ≠ 0) (h : PtF α H Λ x s N e q)
    (hW : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < π * (row α r).c →
      s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) →
      JD α H r x y = W (s + (2 * ((i + ((row α r).u + (row α r).v) : ℕ):ℝ) - 1) * (π*α)) -
        W (s + (2 * ((i+1 : ℕ):ℝ) - 1) * (π*α))) (j₀ : ℕ) :
    SeqAB N (hT α x s) (fun i j => W (s + (2*(j:ℝ) - 1) * (π*α)) - W (s + (2*((i+1 : ℕ):ℝ) - 1) * (π*α))) e q 0 j₀ := by
  refine ⟨h.hN, h.he, h.hq, fun l _ _ => h.le l, fun i j _ _ hs => ?_, fun i j _ _ hs => ?_⟩
  · rcases (show i + 1 ≤ j from hs.1).eq_or_lt with e1 | e1
    · subst e1
      have k1 : Lm N (fun L => e L i) (hT α x s i) := ⟨Eventually.of_forall fun L => h.he L i, h.le i⟩
      have k2 := k1.congr (v := fun L => Fu (e L) (q L) i (i+1)) (Eventually.of_forall fun L => (Fu_succ (h.hq L) i).symm)
      beta_reduce
      rw [sub_self, add_zero]
      exact k2
    · obtain ⟨r, h1, h2, rfl, y, hy, n, hn⟩ := (strict_hT hL hx s e1).1 hs
      have k1 := (h.lF r h1 h2 i n y hy hn).1
      rw [hW r h1 h2 i n y hy hn, ← Th_per x _ n, ← hn] at k1
      exact k1
  · rcases (show i + 1 ≤ j from hs.1).eq_or_lt with e1 | e1
    · subst e1
      have k1 : Lm N (fun L => e L (i+1)) (hT α x s (i+1)) := ⟨Eventually.of_forall fun L => h.he L (i+1), h.le (i+1)⟩
      have k2 := k1.congr (v := fun L => Fu (e L) (q L) (i+1) (i+1+1))
        (Eventually.of_forall fun L => (Fu_succ (h.hq L) (i+1)).symm)
      beta_reduce
      rw [sub_self, sub_zero]
      exact k2
    · obtain ⟨r, h1, h2, rfl, y, hy, n, hn⟩ := (strict_hT hL hx s e1).1 hs
      obtain ⟨n', hn'⟩ := (mid_iff α r (s + 2 * i * (π*α)) y).1 ⟨n, hn⟩
      have hd : Ang.phD α r = π * (1 - (row α r).σ * (row α r).d) - ((row α r).u + (row α r).v) * (π * α) := rfl
      have e2 : y - (row α r).σ * π * (row α r).d + n' * (2*π) = s + 2 * ((i + ((row α r).u + (row α r).v) : ℕ):ℝ) * (π*α) := by
        push_cast at hn' ⊢; linear_combination -hn' - hd
      have k1 := (h.lF r h1 h2 i n y hy hn).2
      rw [hW r h1 h2 i n y hy hn, ← Th_per x _ n', e2] at k1
      exact k1
/-- What the insertion argument uses at one point x + i(π+s) along one sequence of samples with the weak limit μ. -/
structure PointData (α : ℝ) (μ : Measure Cyl) (x s : ℝ) (N : ℕ → ℝ) (h Q : ℕ → ℕ → ℂ) : Prop where
  /-- (3.15) and (5.3) on every interval of edges. -/
  seq : ∀ j₀, SeqAB N (hT α x s) (fun i j => vtx α μ x s j - vtx α μ x s (i+1)) h Q 0 j₀
  /-- There are no ties of the strongest interior edges. -/
  top : ∀ i j, i + 1 < j → StrictSeg (hT α x s) i j → ∃ k, MaxAt (hT α x s) i k j
  /-- Proposition 3.2. -/
  near : ∀ i j, i + 1 < j → StrictSeg (hT α x s) i j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (h n) (Q n) i j
  /-- The branch selected in Lemma 5.1. -/
  xi : ∀ i k j, StrictSeg (hT α x s) i j → MaxAt (hT α x s) i k j →
    Tendsto (fun n => Seg.xi (h n) (Q n) i k j) atTop (𝓝 0)
end Point

#print axioms NearOne.mono
#print axioms xi_rate
#print axioms C_lim
#print axioms insertion_limits
#print axioms insertion_at
#print axioms period_at
#print axioms edg_eq
#print axioms seqAB_ptF

end XXZ.AnnalsGibbs.TBA.Original

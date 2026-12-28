import AnnalsGibbs.ClaudeTBASegm
import AnnalsGibbs.ClaudeTBAOrdE

/-!
The segments of Section 5.2 (10_axisroots.tex:5-19).

For 0 < y < t the segment of length n+1 with the n+2 edges at the heights y + (2l-n-1)t, 0 ≤ l ≤ n+1, has its interior maximum
at l = n, one step from the right end (`interior_max` for the absolute values of the heights, `interior_max_U` for 𝓗).  Therefore
ξ = 0 and a_L = p_ik - 1 (`last_step`).  Along given samples with the limits (3.15) and (5.2) (`SegLim`) the normalized logarithm
of Z_ij tends to E_n(y) for n ≥ 1, that of a_L to -G_n(y) and that of Z_ik to -E_{n-1}(t-y) for n ≥ 2 (`three_exponents`).  If
moreover p_ik = 1 + O(e^{-γN}), γ > 0, along these samples, as in Proposition 3.2 for the left child, whose offset is y - t, then
G_n(y) ≥ γ > 0, which is the argument of the paper for G_n > 0 (`G_ge_of`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis.Heights
open Seg

/-! ### The interior maximum -/

/-- 10_axisroots.tex:9-10, for the absolute values of the heights: for 0 < y < t the heights u_l = y + (2l-n-1)t satisfy
|u_l| < u_n = (n-1)t + y for 1 ≤ l < n, and both ends 0 and n+1 are farther from zero than u_n. -/
theorem interior_max {t y : ℝ} (h0 : 0 < y) (hy : y < t) {n : ℕ} (hn : 1 ≤ n) :
    y + (2*(n:ℝ) - (n+1)) * t = (n-1) * t + y ∧ (∀ l : ℕ, 1 ≤ l → l < n → |y + (2*(l:ℝ) - (n+1)) * t| < (n-1) * t + y) ∧
      (n-1) * t + y < |y + (2*((0:ℕ):ℝ) - (n+1)) * t| ∧ (n-1) * t + y < |y + (2*((n+1 : ℕ):ℝ) - (n+1)) * t| := by
  have ht : 0 < t := h0.trans hy
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by ring, fun l h1 h2 => ?_, ?_, ?_⟩
  · have a1 : (1:ℝ) ≤ l := by exact_mod_cast h1
    have a2 : (l:ℝ) + 1 ≤ n := by exact_mod_cast h2
    rw [abs_lt]; constructor <;> nlinarith
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    push_cast; nlinarith
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast; nlinarith

/-- 10_axisroots.tex:10-11: if the interior maximum k of (i,j) is j-1, then ξ = 0 and a_L = p_ik - 1. -/
theorem last_step {e q : ℕ → ℂ} (hq : ∀ l, q l ≠ 0) (he : ∀ l, e l ≠ 0) {i k : ℕ} (hik : i < k) :
    xi e q i k (k+1) = 0 ∧ aL e q i k (k+1) = p e q i k - 1 := by
  constructor
  · unfold xi; rw [Fu_self, mul_zero, zero_div]
  · have h1 := finite_identity (h := e) hq hik
    have h2 := he i
    have h3 := he k
    unfold aL p
    rw [Fu_succ hq, h1, eq_sub_iff_add_eq, div_add_one (mul_ne_zero h3 h2)]
    field_simp
    ring

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)
variable {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ} {x : X} {y : ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}

/-- 𝓗(x,u) increases strictly with |u|, if it is even in u and continuous at u = 0, because ∂_u 𝓗 = π a_{u/t} > 0 for u > 0. -/
theorem U_lt (hA : ∀ u : ℝ, 0 < u → 0 < h.A u x) (hU : ∀ x u, h.U x (-u) = h.U x u) (hc : ContinuousAt (h.U x) 0) {u v : ℝ}
    (huv : |u| < |v|) : h.U x u < h.U x v := by
  have h1 : StrictMonoOn (h.U x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun u hu => ?_) fun u hu => ?_
    · rcases (mem_Ici.1 hu).eq_or_lt with h0 | h0
      · rw [← h0]; exact hc.continuousWithinAt
      · exact (h.U_deriv x h0).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hu
      rw [(h.U_deriv x hu).deriv]
      exact mul_pos Real.pi_pos (hA u hu)
  have e : ∀ u, h.U x |u| = h.U x u := fun u => by
    rcases abs_choice u with h0 | h0 <;> rw [h0]
    exact hU x u
  rw [← e u, ← e v]
  exact h1 (abs_nonneg u) (abs_nonneg v) huv

/-- **The interior maximum** (10_axisroots.tex:9-10): for 0 < y < t the largest value of 𝓗 at the interior heights u_l, 1 ≤ l ≤ n,
is attained at l = n only, and 𝓗 is larger at both ends.  Premises: a_u > 0, and 𝓗 even in u and continuous at u = 0, which holds
for x ≠ 0. -/
theorem interior_max_U (hA : ∀ u : ℝ, 0 < u → 0 < h.A u x) (hU : ∀ x u, h.U x (-u) = h.U x u) (hc : ContinuousAt (h.U x) 0)
    (h0 : 0 < y) (hy : y < h.t) {n : ℕ} (hn : 1 ≤ n) :
    (∀ l : ℕ, 1 ≤ l → l < n → h.U x (y + (2*(l:ℝ) - (n+1)) * h.t) < h.U x (y + (2*(n:ℝ) - (n+1)) * h.t)) ∧
      h.U x (y + (2*(n:ℝ) - (n+1)) * h.t) < h.U x (y + (2*((0:ℕ):ℝ) - (n+1)) * h.t) ∧
      h.U x (y + (2*(n:ℝ) - (n+1)) * h.t) < h.U x (y + (2*((n+1 : ℕ):ℝ) - (n+1)) * h.t) := by
  obtain ⟨a1, a2, a3, a4⟩ := interior_max h0 hy hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a5 : |y + (2*(n:ℝ) - (n+1)) * h.t| = (n-1) * h.t + y := by
    rw [a1, abs_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h.t_pos.le) h0)]
  exact ⟨fun l h1 h2 => h.U_lt hA hU hc (by rw [a5]; exact a2 l h1 h2), h.U_lt hA hU hc (by rw [a5]; exact a3),
    h.U_lt hA hU hc (by rw [a5]; exact a4)⟩

/-! ### The exponents -/

/-- 10_axisroots.tex:11, for every n ≥ 1: if (3.15) holds for the segment (0,n+1) of offset y and V_L → V at the heights of Q_1
and Q_{n+1}, then the normalized logarithm of Z_{0,n+1} tends to E_n(y). -/
theorem Z_exponent (hV : ∀ x u, V x (-u) = V x u) (he : ∀ L l, e L l ≠ 0) (hq : ∀ L l, q L l ≠ 0) {n : ℕ}
    (l0 : Tendsto (fun L => lg (N L) (e L 0)) atTop (𝓝 (h.U x (y - (n+1) * h.t))))
    (q1 : Tendsto (fun L => lg (N L) (q L 1) - κ L) atTop (𝓝 (V x (y - n * h.t))))
    (qj : Tendsto (fun L => lg (N L) (q L (n+1)) - κ L) atTop (𝓝 (V x (y + n * h.t))))
    (lF : Lm N (fun L => Fu (e L) (q L) 0 (n+1)) (h.U x (y - (n+1) * h.t) + I (n+1) x y)) :
    Lm N (fun L => Zl (e L) (q L) 0 (n+1)) (h.E V I n x y) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [lF.1] with L h1
    exact div_ne_zero (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _))
  · have h4 := ((lF.2.add q1).sub l0).sub qj
    have hv : h.E V I n x y = h.U x (y - (n+1) * h.t) + I (n+1) x y + V x (y - n * h.t) - h.U x (y - (n+1) * h.t) -
        V x (y + n * h.t) := by
      rw [show y - n * h.t = -(n * h.t - y) by ring, hV]
      unfold E
      rw [show n * h.t + y = y + n * h.t by ring]
      ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [lF.1] with L h1
    unfold Zl
    rw [lg_div (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _)), lg_mul h1 (hq L _), lg_mul (he L _) (hq L _)]
    ring

/-- 10_axisroots.tex:11-17, for n ≥ 2: C_ik = F_{1,n} has the length n-1 and the offset y, and by (3.15) the normalized
logarithm of a_L tends to -G_n(y). -/
theorem a_exponent (hU : ∀ x u, h.U x (-u) = h.U x u) (he : ∀ L l, e L l ≠ 0) (hq : ∀ L l, q L l ≠ 0) {n : ℕ}
    (l0 : Tendsto (fun L => lg (N L) (e L 0)) atTop (𝓝 (h.U x (y - (n+1) * h.t))))
    (ln : Tendsto (fun L => lg (N L) (e L n)) atTop (𝓝 (h.U x (y + (n-1) * h.t))))
    (lF : Lm N (fun L => Fu (e L) (q L) 0 (n+1)) (h.U x (y - (n+1) * h.t) + I (n+1) x y))
    (lC : Lm N (fun L => Fu (e L) (q L) 1 n) (h.U x (y - (n-1) * h.t) + I (n-1) x y)) :
    Lm N (fun L => aL (e L) (q L) 0 n (n+1)) (-h.G I n x y) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [lF.1, lC.1] with L h1 h3
    unfold aL
    rw [Fu_succ (hq L)]
    exact div_ne_zero (mul_ne_zero h3 h1) (mul_ne_zero (he L _) (he L _))
  · have h4 := ((lC.2.add lF.2).sub ln).sub l0
    have hv : -h.G I n x y = h.U x (y - (n-1) * h.t) + I (n-1) x y + (h.U x (y - (n+1) * h.t) + I (n+1) x y) -
        h.U x (y + (n-1) * h.t) - h.U x (y - (n+1) * h.t) := by
      rw [show y - (n-1) * h.t = -((n-1) * h.t - y) by ring, hU]
      unfold G
      rw [show (n-1) * h.t + y = y + (n-1) * h.t by ring]
      ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [lF.1, lC.1] with L h1 h3
    unfold aL
    rw [Fu_succ (hq L), lg_div (mul_ne_zero h3 h1) (mul_ne_zero (he L _) (he L _)), lg_mul h3 h1, lg_mul (he L _) (he L _)]
    ring

/-- 10_axisroots.tex:18-19: if the left child, whose offset is y - t, satisfies p_ik = 1 + O(e^{-γN}), the form of
Proposition 3.2, then G_n(y) ≥ γ, because a_L = p_ik - 1.  Premises: N → ∞, the bound of p_ik along the samples (`NearOne`) for
the real number γ, and the limit -G_n(y) of the normalized logarithm of a_L (`ha`), which is the conclusion of `a_exponent`.  With
γ > 0 this gives G_n(y) > 0. -/
theorem G_ge {n : ℕ} (hn : 1 ≤ n) (he : ∀ L l, e L l ≠ 0) (hq : ∀ L l, q L l ≠ 0) (hN : Tendsto N atTop atTop) {γ : ℝ}
    (hp : NearOne N γ fun L => p (e L) (q L) 0 n) (ha : Lm N (fun L => aL (e L) (q L) 0 n (n+1)) (-h.G I n x y)) :
    γ ≤ h.G I n x y := by
  obtain ⟨K, hK⟩ := hp
  refine le_of_forall_lt fun γ' h1 => ?_
  have h2 : Tendsto (fun L => K * Real.exp (-((γ - (γ + γ') / 2) * N L))) atTop (𝓝 0) := exp_small hN (by linarith) K
  have h3 : -h.G I n x y ≤ -((γ + γ') / 2) := by
    refine Lm.le_of_exp hN ha ?_
    filter_upwards [hK, h2.eventually (gt_mem_nhds one_pos)] with L a1 a2
    rw [(last_step (hq L) (he L) hn).2]
    refine a1.trans ?_
    have e1 : Real.exp (-(γ * N L)) = Real.exp (-((γ - (γ + γ') / 2) * N L)) * Real.exp (-((γ + γ') / 2 * N L)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le a2.le
  linarith

/-- The limits of `SegLimits` for given samples: N = rL, e L l = h_l and q L l = Q_l at the length L. -/
def SegLim (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (V : X → ℝ → ℝ) (I : ℕ → X → ℝ → ℝ) (n : ℕ) (x : X) (y : ℝ) : Prop :=
  Tendsto N atTop atTop ∧ (∀ L l, e L l ≠ 0) ∧ (∀ L l, q L l ≠ 0) ∧
    (∀ l : ℕ, l ≤ n + 1 → Tendsto (fun L => lg (N L) (e L l)) atTop (𝓝 (h.U x (y + (2*(l:ℝ) - (n+1)) * h.t)))) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ n + 1 →
      Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V x (y + (2*(l:ℝ) - (n+2)) * h.t)))) ∧
    ∀ i j : ℕ, (i = 0 ∧ j = n + 1) ∨ (i = 0 ∧ j = n) ∨ (i = 1 ∧ j = n) → (∀ᶠ L in atTop, Fu (e L) (q L) i j ≠ 0) ∧
      Tendsto (fun L => lg (N L) (Fu (e L) (q L) i j)) atTop
        (𝓝 (h.U x (y + (2*(i:ℝ) - (n+1)) * h.t) + I (j - i) x (y + ((i:ℝ) + j - (n+1)) * h.t)))

theorem SegLim.exists {n : ℕ} (hL : h.SegLim N κ e q V I n x y) : h.SegLimits V I n x y := ⟨N, κ, e, q, hL⟩

/-- The three limits in the proof of Lemma 5.2 (10_axisroots.tex:11, 13, 26) along the given samples, for n ≥ 2 and 0 < y < t: the
normalized logarithms of Z_ij, a_L and Z_ik tend to E_n(y), -G_n(y) and -E_{n-1}(t-y).  Premises: H_n bounded and measurable for
n ≥ 1; (4.14) for I (`Momentum`); K_{-y} = -K_y; 𝓗 and V even in the height; the limits (3.15) and (5.2) along the samples
(`SegLim`). -/
theorem three_exponents {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I) (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x)
    (hU : ∀ x u, h.U x (-u) = h.U x u) (hV : ∀ x u, V x (-u) = V x u) (h0 : 0 < y) (hy : y < h.t) {n : ℕ} (hn : 2 ≤ n)
    (hL : h.SegLim N κ e q V I n x y) :
    Lm N (fun L => Zl (e L) (q L) 0 (n+1)) (h.E V I n x y) ∧
      Lm N (fun L => aL (e L) (q L) 0 n (n+1)) (-h.G I n x y) ∧
      Lm N (fun L => Zl (e L) (q L) 0 n) (-h.E V I (n-1) x (h.t - y)) := by
  obtain ⟨hN, he, hq, le, lq, lF⟩ := hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have l0 := le 0 (by omega)
  have ln := le (m+1) (by omega)
  have q1 := lq 1 le_rfl (by omega)
  have qn := lq (m+1) (by omega) (by omega)
  have qj := lq (m+1+1) (by omega) le_rfl
  have f1 := lF 0 (m+1+1) (Or.inl ⟨rfl, rfl⟩)
  have f2 := lF 0 (m+1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have f3 := lF 1 (m+1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have a1 : y + (2*((0:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y - (((m+1:ℕ):ℝ)+1) * h.t := by push_cast; ring
  have a2 : y + (2*((m+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y + (((m+1:ℕ):ℝ)-1) * h.t := by push_cast; ring
  have a3 : y + (2*((1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+2)) * h.t = y - ((m+1:ℕ):ℝ) * h.t := by push_cast; ring
  have a4 : y + (2*((m+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+2)) * h.t = y + (((m+1:ℕ):ℝ) - 2) * h.t := by push_cast; ring
  have a5 : y + (2*((m+1+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+2)) * h.t = y + ((m+1:ℕ):ℝ) * h.t := by push_cast; ring
  have a6 : y + (((0:ℕ):ℝ) + ((m+1+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y := by push_cast; ring
  have a7 : y + (((0:ℕ):ℝ) + ((m+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y - h.t := by push_cast; ring
  have a8 : y + (((1:ℕ):ℝ) + ((m+1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y := by push_cast; ring
  have a9 : y + (2*((1:ℕ):ℝ) - (((m+1:ℕ):ℝ)+1)) * h.t = y - (((m+1:ℕ):ℝ)-1) * h.t := by push_cast; ring
  have b1 : ((m+1-1 : ℕ):ℝ) = m := by rw [Nat.add_sub_cancel]
  rw [a1] at l0
  rw [a2] at ln
  rw [a3] at q1
  rw [a4] at qn
  rw [a5] at qj
  rw [a1, a6, Nat.sub_zero] at f1
  rw [a1, a7, Nat.sub_zero] at f2
  rw [a9, a8] at f3
  refine ⟨h.Z_exponent hV he hq l0 q1 qj f1, h.a_exponent hU he hq l0 ln f1 f3, ?_⟩
  have hodd : I (m+1) x (y - h.t) = -I (m+1) x (h.t - y) := by
    rw [← Momentum.odd h hH hI hK (by omega) x (show |h.t - y| < h.t by rw [abs_lt]; constructor <;> linarith)]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [f2.1] with L h1
    exact div_ne_zero (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _))
  · have h4 := ((f2.2.add q1).sub l0).sub qn
    have hv : -h.E V I (m+1-1) x (h.t - y) = h.U x (y - (((m+1:ℕ):ℝ)+1) * h.t) + I (m+1) x (y - h.t) +
        V x (y - ((m+1:ℕ):ℝ) * h.t) - h.U x (y - (((m+1:ℕ):ℝ)+1) * h.t) - V x (y + (((m+1:ℕ):ℝ) - 2) * h.t) := by
      have c1 : y - ((m+1:ℕ):ℝ) * h.t = -((m:ℝ) * h.t + (h.t - y)) := by push_cast; ring
      have c2 : y + (((m+1:ℕ):ℝ) - 2) * h.t = (m:ℝ) * h.t - (h.t - y) := by push_cast; ring
      rw [c1, c2, hV, hodd]
      unfold E
      rw [b1, Nat.add_sub_cancel]
      ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [f2.1] with L h1
    unfold Zl
    rw [lg_div (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _)), lg_mul h1 (hq L _), lg_mul (he L _) (hq L _)]
    ring

/-- **G_n > 0 from Proposition 3.2** (10_axisroots.tex:11-19), for n ≥ 2 and 0 < y < t, with the premises of `three_exponents`
along the given samples: if p_ik = 1 + O(e^{-γN}) along the same samples for the left child (i,k), then G_n(y) ≥ γ, hence
G_n(y) > 0 if γ > 0. -/
theorem G_ge_of {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I) (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x)
    (hU : ∀ x u, h.U x (-u) = h.U x u) (hV : ∀ x u, V x (-u) = V x u) (h0 : 0 < y) (hy : y < h.t) {n : ℕ} (hn : 2 ≤ n)
    (hL : h.SegLim N κ e q V I n x y) {γ : ℝ} (hp : NearOne N γ fun L => p (e L) (q L) 0 n) : γ ≤ h.G I n x y :=
  h.G_ge (by omega) hL.2.1 hL.2.2.1 hL.1 hp (h.three_exponents hH hI hK hU hV h0 hy hn hL).2.1

#print axioms interior_max_U
#print axioms last_step
#print axioms three_exponents
#print axioms G_ge_of

end XXZ.AnnalsGibbs.TBA.Axis.Heights
end

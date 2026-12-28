import AnnalsGibbs.ClaudeTBADiff
import AnnalsGibbs.ClaudeTBACheckE
import AnnalsGibbs.ClaudeTBAPsiD
import Mathlib.Data.Set.Card.Arithmetic

/-!
Close pairs of positions of two types: the first paragraph of the proof of Theorem 6.2 (13c_distinct.tex:216-232).  The paper
announces it at 13c_distinct.tex:10-11: two distinct types have only o(L) pairs of positions at distance o(1/L) on a fixed compact
interval.

The positions of a type U on a compact interval are the points x with rL Re p_U(x) ∈ ℤ + 1/2, where p_U = σ log Ψ_U/(2πi rL), and
Re p_U' → T_U > 0 uniformly by (6.1) (13b_precision.tex:60-80).  Here n_L = rL and P_L = rL Re p_U, so that the hypothesis is
P_L'/n_L → f uniformly on [u,v], see `Phases`.

Main results.
- `close_pairs`: let f, g be continuous and positive on [u,v], and let f/g take each value finitely often.  Then the positions of
  two types with the densities f, g have only o(n_L) pairs at distance at most ε_L = o(1/n_L).
- `positions`, `pair_unique`: the spacing and the number of the positions of one type; each position is in at most one pair.
- `close_list`, `close_family`: finitely many types at once.
- `close_pairs_isotropic`, `close_pairs_easyAxis`, `close_pairs_irrational`: f, g are the total densities T_j, T_k of two rows.
  The hypothesis on f/g is Lemma 6.4, which is proved for Δ ≥ 1 and is an assumption at an irrational angle (from `Imp.Impurity`
  in ClaudeTBAPairsI; for the finite chain it is proved in the bridge module `ImpFinal`).
- `close_psi_isotropic`, `close_psi_easyAxis`, `close_psi_irrational`: the positions of Ψ_U itself, in probability, under the
  premises of (6.1) in ClaudeTBAPsiD.  The convergence of the phases follows from the limit of 𝔇Ψ_U by `phases_psi`.

Proof of `close_pairs`.  Let P_L', R_L' ≤ Cn_L, and let (x,x'), (y,y') be two pairs with 0 < y - x < B/(Cn_L).  From x to y the
phase P_L advances by an integer m, 1 ≤ m ≤ B, and from x' to y' the phase R_L advances by an integer k, |k| ≤ B + 1.  The mean
value theorem for mR_L - kP_L gives a point ξ between x and y with mg(ξ) - kf(ξ) = o(1), see `Bd.gap`.  The points at which g/f
is one of the numbers k/m are finitely many, and away from them the numbers |mg - kf| are bounded below.  Therefore the pairs away
from these points have first positions at distances at least B/(Cn_L), and there are at most 1 + C(v-u)n_L/B of them.  Small
neighbourhoods of the points contain few positions, because the positions of one type have distances at least 1/(Cn_L).  At the
end B → ∞.  In the paper the pairs are numbered and the gaps with m > B are counted; the estimates are the same.

The limits are taken along an arbitrary filter F.  For F = atTop on ℕ the statements concern sequences.  For the filter
`Raw.likely` of the events with probability tending to one they are statements in probability, see `phases_likely`, `likely_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Pairs

/-- The positions of a phase P on [u,v]: the points x with P(x) ∈ ℤ + 1/2. -/
def Pos (P : ℝ → ℝ) (u v : ℝ) : Set ℝ := {x ∈ Icc u v | ∃ m : ℤ, P x = m + 1/2}

/-- The pairs of a point of A and a point of A' at distance at most ε. -/
def Close (A A' : Set ℝ) (ε : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ A ∧ p.2 ∈ A' ∧ |p.1 - p.2| ≤ ε}

/-- P is differentiable on [u,v] and P'/n differs from f by at most η there. -/
def Near (n η : ℝ) (f P : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ x ∈ Icc u v, ∃ d, HasDerivWithinAt P d (Icc u v) x ∧ |d / n - f x| ≤ η

/-! ### Separated sets -/

/-- A subset of [a,b] with distances at least σ has at most 1 + (b-a)/σ points. -/
theorem card_sep {A : Set ℝ} {a b σ : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (hA : A ⊆ Icc a b)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x < y → σ ≤ y - x) : A.Finite ∧ (A.ncard : ℝ) ≤ 1 + (b - a) / σ := by
  have h1 : ∀ x ∈ A, ⌊(x - a) / σ⌋₊ ∈ (Finset.range (⌊(b - a) / σ⌋₊ + 1) : Set ℕ) := by
    intro x hx
    rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (sub_le_sub_right (hA hx).2 a) hσ.le)
  have key : ∀ x ∈ A, ∀ y ∈ A, ⌊(x - a) / σ⌋₊ = ⌊(y - a) / σ⌋₊ → ¬ x < y := by
    intro x hx y hy h hxy
    have h4 : (x - a) / σ + 1 ≤ (y - a) / σ := by
      rw [div_add_one hσ.ne']
      exact div_le_div_of_nonneg_right (by linarith [hs x hx y hy hxy]) hσ.le
    have h5 := Nat.floor_le (div_nonneg (sub_nonneg.2 (hA hx).1) hσ.le)
    have h6 := Nat.lt_floor_add_one ((y - a) / σ)
    rw [← h] at h6
    linarith
  have h2 : InjOn (fun x => ⌊(x - a) / σ⌋₊) A := fun x hx y hy h =>
    le_antisymm (not_lt.1 fun h' => key y hy x hx h.symm h') (not_lt.1 (key x hx y hy h))
  refine ⟨Finite.of_injOn h1 h2 (Finset.finite_toSet _), ?_⟩
  have h3 := ncard_le_ncard_of_injOn _ h1 h2 (Finset.finite_toSet _)
  rw [ncard_coe_finset, Finset.card_range] at h3
  have h4 := Nat.floor_le (div_nonneg (sub_nonneg.2 hab) hσ.le)
  have h5 : (A.ncard : ℝ) ≤ ⌊(b - a) / σ⌋₊ + 1 := by exact_mod_cast h3
  linarith

/-! ### One phase -/

/-- The mean value theorem on a subinterval of [u,v]. -/
theorem mvt {φ φ' : ℝ → ℝ} {u v x y : ℝ} (h : ∀ s ∈ Icc u v, HasDerivWithinAt φ (φ' s) (Icc u v) s)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x < y) : ∃ s ∈ Ioo x y, φ y - φ x = φ' s * (y - x) := by
  have hs : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
  obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope φ φ' hxy
    (fun s hs' => (h s (hs hs')).continuousWithinAt.mono hs)
    (fun s hs' => (h s (hs (Ioo_subset_Icc_self hs'))).hasDerivAt
      (Icc_mem_nhds (hx.1.trans_lt hs'.1) (hs'.2.trans_le hy.2)))
  exact ⟨s, hs1, by rw [hs2, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']⟩

/-- A phase P on [u,v] with cn ≤ P' ≤ Cn. -/
structure Bd (n c C : ℝ) (P P' : ℝ → ℝ) (u v : ℝ) : Prop where
  der : ∀ x ∈ Icc u v, HasDerivWithinAt P (P' x) (Icc u v) x
  lo : ∀ x ∈ Icc u v, c * n ≤ P' x
  hi : ∀ x ∈ Icc u v, P' x ≤ C * n

section One
variable {n c C u v x y : ℝ} {P P' : ℝ → ℝ}

theorem Bd.incr (h : Bd n c C P P' u v) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
    c * n * (y - x) ≤ P y - P x ∧ P y - P x ≤ C * n * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨s, hs, e⟩ := mvt h.der hx hy hxy
  have hs' : s ∈ Icc u v := ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
  have h0 := (sub_pos.2 hxy).le
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (h.lo s hs') h0, mul_le_mul_of_nonneg_right (h.hi s hs') h0⟩

theorem Bd.lip (h : Bd n c C P P' u v) (hc : 0 < c) (hn : 0 < n) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    |P x - P y| ≤ C * n * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 := h.incr hx hy hxy
  have h2 : 0 ≤ c * n * (y - x) := mul_nonneg (mul_pos hc hn).le (sub_nonneg.2 hxy)
  rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (h2.trans h1.1), abs_of_nonneg (sub_nonneg.2 hxy)]
  exact h1.2

/-- Between two positions the phase advances by an integer m ≥ 1. -/
theorem Bd.adv (h : Bd n c C P P' u v) (hc : 0 < c) (hn : 0 < n) (hx : x ∈ Pos P u v) (hy : y ∈ Pos P u v)
    (hxy : x < y) : ∃ m : ℤ, 1 ≤ m ∧ P y - P x = m ∧ (m : ℝ) ≤ C * n * (y - x) := by
  obtain ⟨hx0, a, ha⟩ := hx
  obtain ⟨hy0, b, hb⟩ := hy
  have h1 := h.incr hx0 hy0 hxy.le
  have h2 : 0 < c * n * (y - x) := mul_pos (mul_pos hc hn) (sub_pos.2 hxy)
  have e : P y - P x = ((b - a : ℤ) : ℝ) := by rw [ha, hb]; push_cast; ring
  rw [e] at h1
  have h3 : (0:ℝ) < ((b - a : ℤ) : ℝ) := h2.trans_le h1.1
  exact ⟨b - a, by have := Int.cast_pos.1 h3; omega, e, h1.2⟩

theorem Bd.spacing (h : Bd n c C P P' u v) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n) (hx : x ∈ Pos P u v)
    (hy : y ∈ Pos P u v) (hxy : x < y) : (C * n)⁻¹ ≤ y - x := by
  obtain ⟨m, h1, -, h2⟩ := h.adv hc hn hx hy hxy
  have h3 : (1:ℝ) ≤ m := by exact_mod_cast h1
  rw [inv_le_iff_one_le_mul₀' (mul_pos hC hn)]
  exact h3.trans h2

/-- The number of positions in an interval [a,b]. -/
theorem Bd.count (h : Bd n c C P P' u v) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n) {A : Set ℝ} (hA : A ⊆ Pos P u v)
    {a b : ℝ} (hab : a ≤ b) (hA' : A ⊆ Icc a b) : A.Finite ∧ (A.ncard : ℝ) ≤ 1 + (b - a) * (C * n) := by
  have h1 := card_sep (inv_pos.2 (mul_pos hC hn)) hab hA' fun x hx y hy hxy =>
    h.spacing hc hC hn (hA hx) (hA hy) hxy
  rwa [div_inv_eq_mul] at h1

end One

/-! ### Two phases -/

section Two
variable {n c C u v ε η : ℝ} {P P' R R' f g : ℝ → ℝ} {p q : ℝ × ℝ}

theorem close_swap {A A' : Set ℝ} (h : p ∈ Close A A' ε) : p.swap ∈ Close A' A ε :=
  ⟨h.2.1, h.1, by rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm]; exact h.2.2⟩

theorem Bd.order (h : Bd n c C R R' u v) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n) (hε : 2 * C * (n * ε) < 1) {A : Set ℝ}
    (hp : p ∈ Close A (Pos R u v) ε) (hq : q ∈ Close A (Pos R u v) ε) (hpq : p.2 < q.2) : p.1 < q.1 := by
  have h1 := h.spacing hc hC hn hp.2.1 hq.2.1 hpq
  have h2 := abs_le.1 hp.2.2
  have h3 := abs_le.1 hq.2.2
  have h4 : 2 * ε < (C * n)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (mul_pos hC hn)]
    calc 2 * ε * (C * n) = 2 * C * (n * ε) := by ring
      _ < 1 := hε
  linarith

/-- For 2Cnε < 1 each position belongs to at most one pair, and the pairs have the same order in both rows. -/
theorem Bd.pair (h : Bd n c C P P' u v) (h' : Bd n c C R R' u v) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n)
    (hε : 2 * C * (n * ε) < 1) (hp : p ∈ Close (Pos P u v) (Pos R u v) ε) (hq : q ∈ Close (Pos P u v) (Pos R u v) ε) :
    (p.1 = q.1 ↔ p.2 = q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  have h1 : ∀ {p q}, p ∈ Close (Pos P u v) (Pos R u v) ε → q ∈ Close (Pos P u v) (Pos R u v) ε →
      (p.1 < q.1 ↔ p.2 < q.2) := fun hp hq =>
    ⟨fun h0 => h.order hc hC hn hε (close_swap hp) (close_swap hq) h0, h'.order hc hC hn hε hp hq⟩
  have h2 := h1 hp hq
  have h3 := h1 hq hp
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, h2⟩
  · exact le_antisymm (not_lt.1 fun h0 => (h3.2 h0).ne e.symm) (not_lt.1 fun h0 => (h2.2 h0).ne e)
  · exact le_antisymm (not_lt.1 fun h0 => (h3.1 h0).ne e.symm) (not_lt.1 fun h0 => (h2.1 h0).ne e)

/-- Two pairs p, q with Cn(q.1 - p.1) ≤ B: at a point between p.1 and q.1 the ratio g/f is close to a rational number k/m with
1 ≤ m ≤ B and |k| ≤ B + 1. -/
theorem Bd.gap (h : Bd n c C P P' u v) (h' : Bd n c C R R' u v) (hc : 0 < c) (hn : 0 < n) (hε : 2 * C * (n * ε) < 1)
    (hf : ∀ s ∈ Icc u v, |P' s / n - f s| ≤ η) (hg : ∀ s ∈ Icc u v, |R' s / n - g s| ≤ η)
    (hp : p ∈ Close (Pos P u v) (Pos R u v) ε) (hq : q ∈ Close (Pos P u v) (Pos R u v) ε) (hpq : p.1 < q.1) {B : ℝ}
    (hB : C * n * (q.1 - p.1) ≤ B) :
    ∃ s ∈ Ioo p.1 q.1, ∃ m k : ℤ, 1 ≤ m ∧ (m : ℝ) ≤ B ∧ |(k : ℝ)| ≤ B + 1 ∧
      |m * g s - k * f s| ≤ 2 * C^2 * (n * ε) + (2 * B + 1) * η := by
  obtain ⟨m, hm1, hm2, hm3⟩ := h.adv hc hn hp.1 hq.1 hpq
  obtain ⟨a, ha⟩ := hp.2.1.2
  obtain ⟨b, hb⟩ := hq.2.1.2
  have hx := hp.1.1
  have hy := hq.1.1
  have hd : 0 < q.1 - p.1 := sub_pos.2 hpq
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hCn : 0 ≤ C * n := (mul_pos hc hn).le.trans ((h.lo _ hx).trans (h.hi _ hx))
  have l1 := abs_le.1 ((h'.lip hc hn hx hp.2.1.1).trans (mul_le_mul_of_nonneg_left hp.2.2 hCn))
  have l2 := abs_le.1 ((h'.lip hc hn hy hq.2.1.1).trans (mul_le_mul_of_nonneg_left hq.2.2 hCn))
  have l3 := h'.incr hx hy hpq.le
  have l4 : 0 ≤ c * n * (q.1 - p.1) := mul_nonneg (mul_pos hc hn).le hd.le
  have e1 : R q.2 - R p.2 = ((b - a : ℤ) : ℝ) := by rw [ha, hb]; push_cast; ring
  set k : ℤ := b - a with hk
  have e0 : C * n * ε = C * (n * ε) := by ring
  -- the advance of R from p.1 to q.1 differs from k by at most 2Cnε
  have hD : |R q.1 - R p.1 - k| ≤ 2 * (C * n * ε) := by
    rw [← e1, abs_le]; constructor <;> linarith [l1.1, l1.2, l2.1, l2.2]
  have hk1 : |(k : ℝ)| ≤ B + 1 := by
    have h1 := abs_le.1 hD
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, l3.1, l3.2]
  obtain ⟨s, hs, e2⟩ := mvt (φ := fun x => m * R x - k * P x) (φ' := fun x => m * R' x - k * P' x)
    (fun s hs => ((h'.der s hs).const_mul (m:ℝ)).sub ((h.der s hs).const_mul (k:ℝ))) hx hy hpq
  have hs' : s ∈ Icc u v := ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
  refine ⟨s, hs, m, k, hm1, hm3.trans hB, hk1, ?_⟩
  have e3 : (m * R' s - k * P' s) * (q.1 - p.1) = m * (R q.1 - R p.1 - k) := by
    rw [← e2, ← hm2]; ring
  have h5 : |m * R' s - k * P' s| ≤ C * n * (2 * (C * n * ε)) := by
    refine le_of_mul_le_mul_right ?_ hd
    calc |m * R' s - k * P' s| * (q.1 - p.1) = |(m * R' s - k * P' s) * (q.1 - p.1)| := by
          rw [abs_mul, abs_of_pos hd]
      _ = m * |R q.1 - R p.1 - k| := by rw [e3, abs_mul, abs_of_pos (by linarith)]
      _ ≤ (C * n * (q.1 - p.1)) * (2 * (C * n * ε)) :=
          mul_le_mul hm3 hD (abs_nonneg _) (mul_nonneg hCn hd.le)
      _ = C * n * (2 * (C * n * ε)) * (q.1 - p.1) := by ring
  have h6 : |m * (R' s / n) - k * (P' s / n)| ≤ 2 * C^2 * (n * ε) := by
    have e4 : m * (R' s / n) - k * (P' s / n) = (m * R' s - k * P' s) / n := by ring
    rw [e4, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact h5.trans (le_of_eq (by ring))
  have h7 : |m * (R' s / n - g s)| ≤ B * η := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (hm3.trans hB) (hg s hs') (abs_nonneg _) (by linarith [hm3.trans hB])
  have h8 : |k * (P' s / n - f s)| ≤ (B + 1) * η := by
    rw [abs_mul]
    exact mul_le_mul hk1 (hf s hs') (abs_nonneg _) ((abs_nonneg _).trans hk1)
  have e5 : m * g s - k * f s = (m * (R' s / n) - k * (P' s / n)) - m * (R' s / n - g s) + k * (P' s / n - f s) := by
    ring
  rw [e5, abs_le]
  have a1 := abs_le.1 h6
  have a2 := abs_le.1 h7
  have a3 := abs_le.1 h8
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The points of [u,v] at which g/f is a number k/m with 1 ≤ m ≤ B and |k| ≤ B + 1. -/
def Lev (f g : ℝ → ℝ) (u v : ℝ) (B : ℕ) : Set ℝ :=
  {x ∈ Icc u v | ∃ m k : ℤ, 1 ≤ m ∧ m ≤ B ∧ |k| ≤ B + 1 ∧ m * g x = k * f x}

theorem lev_finite (hg : ∀ x ∈ Icc u v, 0 < g x) (hfg : ∀ c : ℝ, {x ∈ Icc u v | f x = c * g x}.Finite) (B : ℕ) :
    (Lev f g u v B).Finite := by
  refine ((finite_Icc (1:ℤ) B).biUnion fun m _ => (finite_Icc (-(B+1:ℤ)) (B+1)).biUnion fun k _ =>
    hfg ((m:ℝ)/k)).subset ?_
  rintro x ⟨hx, m, k, h1, h2, h3, e⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h1
  have hk : (k:ℝ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e
    exact (mul_pos (by linarith) (hg x hx)).ne' e
  refine mem_biUnion (show m ∈ Icc (1:ℤ) B from ⟨h1, h2⟩)
    (mem_biUnion (show k ∈ Icc (-(B+1:ℤ)) (B+1) from abs_le.1 h3) ⟨hx, ?_⟩)
  rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ hk]

/-- At distance at least r from the points of `Lev` the numbers |mg - kf| have a common positive lower bound. -/
theorem lev_gap (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (B : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Icc u v, (∀ s ∈ Lev f g u v B, r ≤ |x - s|) →
      ∀ m k : ℤ, 1 ≤ m → m ≤ B → |k| ≤ B + 1 → κ ≤ |m * g x - k * f x| := by
  let K : Set ℝ := {x ∈ Icc u v | ∀ s ∈ Lev f g u v B, r ≤ |x - s|}
  have hK : IsCompact K := by
    have e : K = Icc u v ∩ ⋂ s ∈ Lev f g u v B, {x | r ≤ |x - s|} := by ext x; simp [K]
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_biInter fun s _ =>
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have h1 : ∀ t ∈ Icc (1:ℤ) B ×ˢ Icc (-(B+1:ℤ)) (B+1), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ x ∈ K, κ ≤ |t.1 * g x - t.2 * f x| := by
    intro t ht
    obtain ⟨a, ha, h⟩ := hK.exists_forall_le' (f := fun x => |t.1 * g x - t.2 * f x|) (a := 0)
      (((hg.mono (sep_subset _ _)).const_smul (t.1:ℝ)).sub ((hf.mono (sep_subset _ _)).const_smul (t.2:ℝ))).abs
      (fun x hx => abs_pos.2 fun h0 => by
        have h2 := hx.2 x ⟨hx.1, t.1, t.2, ht.1.1, ht.1.2, abs_le.2 ht.2, sub_eq_zero.1 h0⟩
        rw [sub_self, abs_zero] at h2
        linarith)
    filter_upwards [Ioo_mem_nhdsGT ha] with κ hκ x hx
    exact hκ.2.le.trans (h x hx)
  obtain ⟨κ, h2, h3⟩ := (((eventually_all_finite ((finite_Icc _ _).prod (finite_Icc _ _))).2 h1).and
    self_mem_nhdsWithin).exists
  exact ⟨κ, h3, fun x hx hxS m k hm1 hm2 hk => h2 (m, k) ⟨⟨hm1, hm2⟩, abs_le.1 hk⟩ x ⟨hx, hxS⟩⟩

/-- The number of pairs in terms of the constants.  S is the set `Lev`, and 2r is the size of the neighbourhoods of its points. -/
theorem Bd.card_close (h : Bd n c C P P' u v) (h' : Bd n c C R R' u v) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n)
    (huv : u ≤ v) (hε : 2 * C * (n * ε) < 1) (hf : ∀ s ∈ Icc u v, |P' s / n - f s| ≤ η)
    (hg : ∀ s ∈ Icc u v, |R' s / n - g s| ≤ η) {B : ℕ} (hB : 1 ≤ B) {S : Set ℝ} (hS : S.Finite) {r κ : ℝ} (hr : 0 < r)
    (hκ : ∀ x ∈ Icc u v, (∀ s ∈ S, r ≤ |x - s|) → ∀ m k : ℤ, 1 ≤ m → m ≤ B → |k| ≤ B + 1 → κ ≤ |m * g x - k * f x|)
    (h1 : 2 * C^2 * (n * ε) + (2 * B + 1) * η < κ) (h2 : B / (C * n) ≤ r) :
    (Close (Pos P u v) (Pos R u v) ε).Finite ∧ ((Close (Pos P u v) (Pos R u v) ε).ncard : ℝ) ≤
      1 + (v - u) * (C * n) / B + S.ncard * (1 + 4 * r * (C * n)) := by
  have hCn := mul_pos hC hn
  have hB0 : (0:ℝ) < B := by exact_mod_cast hB
  set A : Set ℝ := Prod.fst '' Close (Pos P u v) (Pos R u v) ε with hA
  have hAP : A ⊆ Pos P u v := by rintro _ ⟨p, hp, rfl⟩; exact hp.1
  have hinj : InjOn Prod.fst (Close (Pos P u v) (Pos R u v) ε) := fun p hp q hq e =>
    Prod.ext e ((h.pair h' hc hC hn hε hp hq).1.1 e)
  have hAf : A.Finite := (h.count hc hC hn hAP huv fun x hx => (hAP hx).1).1
  refine ⟨Finite.of_finite_image hAf hinj, ?_⟩
  rw [← hinj.ncard_image, ← hA]
  -- the pairs away from S have distances at least B/(Cn)
  let G : Set ℝ := {x ∈ A | ∀ s ∈ S, 2 * r ≤ |x - s|}
  have hG : (G.ncard : ℝ) ≤ 1 + (v - u) * (C * n) / B := by
    have h3 := card_sep (A := G) (a := u) (b := v) (div_pos hB0 hCn) huv (fun x hx => (hAP hx.1).1) ?_
    · have h4 := h3.2
      rwa [div_div_eq_mul_div] at h4
    rintro _ ⟨⟨p, hp, rfl⟩, hpS⟩ _ ⟨⟨q, hq, rfl⟩, -⟩ hpq
    by_contra h4
    rw [not_le] at h4
    have h5 : q.1 - p.1 < r := h4.trans_le h2
    rw [lt_div_iff₀ hCn] at h4
    obtain ⟨s, hs, m, k, hm1, hm2, hk, h6⟩ := h.gap h' hc hn hε hf hg hp hq hpq (B := B) (by linarith)
    have h7 := hκ s ⟨hp.1.1.1.trans hs.1.le, hs.2.le.trans hq.1.1.2⟩ (fun a ha => ?_) m k hm1 (by exact_mod_cast hm2)
      (by exact_mod_cast hk)
    · linarith
    · have h8 := abs_sub_le p.1 s a
      rw [abs_sub_comm p.1 s, abs_of_pos (sub_pos.2 hs.1)] at h8
      linarith [hpS a ha, hs.2]
  -- the pairs near S
  have hcov : A ⊆ G ∪ ⋃ s ∈ hS.toFinset, (A ∩ Icc (s - 2 * r) (s + 2 * r)) := by
    intro x hx
    by_cases hxS : ∀ s ∈ S, 2 * r ≤ |x - s|
    · exact Or.inl ⟨hx, hxS⟩
    · push Not at hxS
      obtain ⟨s, hs, h3⟩ := hxS
      have h4 := abs_lt.1 h3
      exact Or.inr (mem_biUnion (hS.mem_toFinset.2 hs) ⟨hx, by linarith [h4.1], by linarith [h4.2]⟩)
  have hU : ((⋃ s ∈ hS.toFinset, (A ∩ Icc (s - 2 * r) (s + 2 * r))).ncard : ℝ) ≤ S.ncard * (1 + 4 * r * (C * n)) := by
    have h3 : ((⋃ s ∈ hS.toFinset, (A ∩ Icc (s - 2 * r) (s + 2 * r))).ncard : ℝ) ≤
        ∑ s ∈ hS.toFinset, ((A ∩ Icc (s - 2 * r) (s + 2 * r)).ncard : ℝ) := by
      exact_mod_cast Finset.set_ncard_biUnion_le _ _
    have h4 : ∑ s ∈ hS.toFinset, ((A ∩ Icc (s - 2 * r) (s + 2 * r)).ncard : ℝ) ≤
        ∑ s ∈ hS.toFinset, (1 + 4 * r * (C * n)) := Finset.sum_le_sum fun s _ =>
      (h.count hc hC hn (inter_subset_left.trans hAP) (a := s - 2 * r) (b := s + 2 * r) (by linarith)
        inter_subset_right).2.trans (le_of_eq (by ring))
    rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card S hS] at h4
    exact h3.trans h4
  have hfin : (G ∪ ⋃ s ∈ hS.toFinset, (A ∩ Icc (s - 2 * r) (s + 2 * r))).Finite :=
    hAf.subset (union_subset (sep_subset _ _) (iUnion₂_subset fun _ _ => inter_subset_left))
  have h3 : (A.ncard : ℝ) ≤ G.ncard + (⋃ s ∈ hS.toFinset, (A ∩ Icc (s - 2 * r) (s + 2 * r))).ncard := by
    exact_mod_cast (ncard_le_ncard hcov hfin).trans (ncard_union_le _ _)
  linarith

theorem exists_bounds (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc u v, 2 * c ≤ f x ∧ f x + c ≤ C := by
  obtain ⟨a, ha, h1⟩ := isCompact_Icc.exists_forall_le' hf hf0
  obtain ⟨b, h2⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  refine ⟨a/2, max b 0 + a/2, half_pos ha, by positivity, fun x hx => ⟨by linarith [h1 x hx], ?_⟩⟩
  linarith [h2 (mem_image_of_mem f hx), le_max_left b 0]

theorem exists_bounds₂ (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hg0 : ∀ x ∈ Icc u v, 0 < g x) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ x ∈ Icc u v, 2 * c ≤ f x ∧ f x + c ≤ C) ∧
      ∀ x ∈ Icc u v, 2 * c ≤ g x ∧ g x + c ≤ C := by
  obtain ⟨c₁, C₁, hc1, hC1, b1⟩ := exists_bounds hf hf0
  obtain ⟨c₂, C₂, hc2, hC2, b2⟩ := exists_bounds hg hg0
  exact ⟨min c₁ c₂, max C₁ C₂, lt_min hc1 hc2, lt_max_of_lt_left hC1,
    fun x hx => ⟨by linarith [(b1 x hx).1, min_le_left c₁ c₂],
      by linarith [(b1 x hx).2, min_le_left c₁ c₂, le_max_left C₁ C₂]⟩,
    fun x hx => ⟨by linarith [(b2 x hx).1, min_le_right c₁ c₂],
      by linarith [(b2 x hx).2, min_le_right c₁ c₂, le_max_right C₁ C₂]⟩⟩

theorem Near.bd (h : Near n η f P u v) (hn : 0 < n) (hη : η ≤ c) (hb : ∀ x ∈ Icc u v, 2 * c ≤ f x ∧ f x + c ≤ C) :
    ∃ P', Bd n c C P P' u v ∧ ∀ x ∈ Icc u v, |P' x / n - f x| ≤ η := by
  choose! P' h1 h2 using h
  have h3 : ∀ x ∈ Icc u v, c ≤ P' x / n ∧ P' x / n ≤ C := fun x hx => by
    have := abs_le.1 (h2 x hx)
    constructor <;> linarith [(hb x hx).1, (hb x hx).2]
  exact ⟨P', ⟨h1, fun x hx => (le_div_iff₀ hn).1 (h3 x hx).1, fun x hx => (div_le_iff₀ hn).1 (h3 x hx).2⟩, h2⟩

/-- The estimate with constants that do not depend on the phases: for every δ > 0 there are η > 0 and N such that, for n ≥ N and
nε ≤ η, two phases with |P'/n - f| ≤ η and |R'/n - g| ≤ η on [u,v] have at most δn pairs of positions at distance at most ε. -/
theorem uniform (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hg0 : ∀ x ∈ Icc u v, 0 < g x) (hfg : ∀ c : ℝ, {x ∈ Icc u v | f x = c * g x}.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η N : ℝ, 0 < η ∧ 0 < N ∧ ∀ (n ε : ℝ) (P R : ℝ → ℝ), N ≤ n → n * ε ≤ η → Near n η f P u v → Near n η g R u v →
      (Close (Pos P u v) (Pos R u v) ε).Finite ∧ ((Close (Pos P u v) (Pos R u v) ε).ncard : ℝ) ≤ δ * n := by
  rcases lt_or_ge v u with huv | huv
  · refine ⟨1, 1, one_pos, one_pos, fun n ε P R hn _ _ _ => ?_⟩
    have e : Close (Pos P u v) (Pos R u v) ε = ∅ := eq_empty_of_forall_notMem fun p hp => by
      linarith [hp.1.1.1, hp.1.1.2]
    rw [e, ncard_empty, Nat.cast_zero]
    exact ⟨finite_empty, by positivity⟩
  obtain ⟨c, C, hc, hC, b1, b2⟩ := exists_bounds₂ hf hg hf0 hg0
  obtain ⟨B, hB⟩ := exists_nat_ge (max 1 ((v - u) * C * 4 / δ))
  have hB1 : (1:ℝ) ≤ B := (le_max_left _ _).trans hB
  have hB0 : (0:ℝ) < B := by linarith
  have hB2 : (v - u) * C / B ≤ δ / 4 := by
    have h1 := (le_max_right 1 ((v - u) * C * 4 / δ)).trans hB
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hB0]; linarith
  have hS := lev_finite hg0 hfg B
  set M : ℝ := ((Lev f g u v B).ncard : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set r : ℝ := δ / (16 * C * (M + 1)) with hrd
  have hr : 0 < r := by positivity
  have hr2 : M * (4 * r * C) ≤ δ / 4 := by
    have e : (M + 1) * (4 * r * C) = δ / 4 := by rw [hrd]; field_simp; norm_num
    have h1 : 0 ≤ 4 * r * C := by positivity
    linarith
  obtain ⟨κ, hκ0, hκ⟩ := lev_gap hf hg B hr
  have hE : 0 < C^2 + B + 1 := by positivity
  refine ⟨min (min c (1 / (4 * C))) (κ / (4 * (C^2 + B + 1))), max 1 (max (4 * (1 + M) / δ) (B / (C * r))),
    lt_min (lt_min hc (by positivity)) (by positivity), lt_max_of_lt_left one_pos, fun n ε P R hn hε hP hR => ?_⟩
  set η := min (min c (1 / (4 * C))) (κ / (4 * (C^2 + B + 1))) with hη
  have hη0 : 0 < η := lt_min (lt_min hc (by positivity)) (by positivity)
  have e1 : η ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : 4 * C * η ≤ 1 := by
    have h1 : η ≤ 1 / (4 * C) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have e3 : 4 * (C^2 + B + 1) * η ≤ κ := by
    have h1 : η ≤ κ / (4 * (C^2 + B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by linarith
  have n2 : 1 + M ≤ δ / 4 * n := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    rw [div_le_iff₀ hδ] at h1; linarith
  have n3 : B / (C * n) ≤ r := by
    have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨P', hP1, hP2⟩ := hP.bd hn0 e1 b1
  obtain ⟨R', hR1, hR2⟩ := hR.bd hn0 e1 b2
  have h1 : 2 * C * (n * ε) < 1 := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * C)
    linarith
  have h2 : 2 * C^2 * (n * ε) + (2 * B + 1) * η < κ := by
    have h3 := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * C^2)
    have h4 : 0 < (2 * C^2 + 2 * B + 3) * η := by positivity
    linarith
  obtain ⟨h3, h4⟩ := hP1.card_close hR1 hc hC hn0 huv h1 hP2 hR2 (by exact_mod_cast hB1) hS hr hκ h2 n3
  refine ⟨h3, h4.trans ?_⟩
  have h5 := mul_le_mul_of_nonneg_right hB2 hn0.le
  have h6 := mul_le_mul_of_nonneg_right hr2 hn0.le
  have e4 : 1 + (v - u) * (C * n) / B + M * (1 + 4 * r * (C * n)) =
      (1 + M) + (v - u) * C / B * n + M * (4 * r * C) * n := by ring
  rw [e4]
  have h7 : 0 < δ * n := by positivity
  linarith

end Two

/-! ### Families of phases -/

section Limit
variable {ι : Type*} {F : Filter ι} {n ε : ι → ℝ} {P R : ι → ℝ → ℝ} {f g : ℝ → ℝ} {u v : ℝ}

/-- The phases P_L are differentiable on [u,v] for large L, and P_L'/n_L → f uniformly on [u,v]. -/
def Phases (F : Filter ι) (n : ι → ℝ) (P : ι → ℝ → ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ P' : ι → ℝ → ℝ, (∀ᶠ L in F, ∀ x ∈ Icc u v, HasDerivWithinAt (P L) (P' L x) (Icc u v) x) ∧
    TendstoUniformlyOn (fun L x => P' L x / n L) f F (Icc u v)

/-- The form of (6.1): P_L = n_L p_L, where p_L' → f uniformly on [u,v]. -/
theorem phases_mul {p p' : ι → ℝ → ℝ} (hn : Tendsto n F atTop)
    (h : ∀ᶠ L in F, ∀ x ∈ Icc u v, HasDerivWithinAt (p L) (p' L x) (Icc u v) x) (h' : TendstoUniformlyOn p' f F (Icc u v)) :
    Phases F n (fun L x => n L * p L x) f u v :=
  ⟨fun L x => n L * p' L x, h.mono fun L h1 x hx => (h1 x hx).const_mul _, h'.congr (by
    filter_upwards [hn.eventually_gt_atTop 0] with L hL x _
    exact (mul_div_cancel_left₀ _ hL.ne').symm)⟩

theorem Phases.near (h : Phases F n P f u v) {η : ℝ} (hη : 0 < η) : ∀ᶠ L in F, Near (n L) η f (P L) u v := by
  obtain ⟨P', h1, h2⟩ := h
  filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 h2 η hη] with L h3 h4 x hx
  refine ⟨P' L x, h3 x hx, ?_⟩
  have h5 := h4 x hx
  rw [Real.dist_eq, abs_sub_comm] at h5
  exact h5.le

/-- For large L the positions of one type have distances at least c/n_L, and their number is at most Cn_L (the spacing in
Subsection 6.1, 13b_precision.tex:77-79). -/
theorem positions (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) (hn : Tendsto n F atTop)
    (hP : Phases F n P f u v) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L in F,
      (∀ x ∈ Pos (P L) u v, ∀ y ∈ Pos (P L) u v, x ≠ y → c / n L ≤ |x - y|) ∧
      (Pos (P L) u v).Finite ∧ ((Pos (P L) u v).ncard : ℝ) ≤ C * n L := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_bounds hf hf0
  refine ⟨C⁻¹, 1 + |v - u| * C, inv_pos.2 hC, by positivity, ?_⟩
  filter_upwards [hP.near hc, hn.eventually_ge_atTop 1] with L h1 h2
  have h0 : 0 < n L := by linarith
  obtain ⟨P', h3, -⟩ := h1.bd h0 le_rfl hb
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · have e : C⁻¹ / n L = (C * n L)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
    rw [e]
    rcases lt_or_gt_of_ne hxy with h4 | h4
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h4)]; exact h3.spacing hc hC h0 hx hy h4
    · rw [abs_of_pos (sub_pos.2 h4)]; exact h3.spacing hc hC h0 hy hx h4
  · rcases lt_or_ge v u with huv | huv
    · have e : Pos (P L) u v = ∅ := eq_empty_of_forall_notMem fun x hx => by linarith [hx.1.1, hx.1.2]
      rw [e, ncard_empty, Nat.cast_zero]
      exact ⟨finite_empty, by positivity⟩
    · obtain ⟨h4, h5⟩ := h3.count hc hC h0 subset_rfl huv (fun x hx => hx.1)
      refine ⟨h4, h5.trans ?_⟩
      rw [abs_of_nonneg (sub_nonneg.2 huv)]
      linarith

/-- For large L each position belongs to at most one pair, and the pairs have the same order in both rows
(13c_distinct.tex:219-220). -/
theorem pair_unique (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hg0 : ∀ x ∈ Icc u v, 0 < g x) (hn : Tendsto n F atTop) (hP : Phases F n P f u v) (hR : Phases F n R g u v)
    (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    ∀ᶠ L in F, ∀ p ∈ Close (Pos (P L) u v) (Pos (R L) u v) (ε L), ∀ q ∈ Close (Pos (P L) u v) (Pos (R L) u v) (ε L),
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  obtain ⟨c, C, hc, hC, b1, b2⟩ := exists_bounds₂ hf hg hf0 hg0
  have h3 : ∀ᶠ L in F, 2 * C * (n L * ε L) < 1 := by
    have h4 := hε.const_mul (2 * C)
    rw [mul_zero] at h4
    exact h4.eventually_lt_const one_pos
  filter_upwards [hP.near hc, hR.near hc, hn.eventually_gt_atTop 0, h3] with L h1 h2 h0 h3 p hp q hq
  obtain ⟨P', h4, -⟩ := h1.bd h0 le_rfl b1
  obtain ⟨R', h5, -⟩ := h2.bd h0 le_rfl b2
  exact h4.pair h5 hc hC h0 h3 hp hq

/-- **Close pairs of two types.**  Let f, g be continuous and positive on [u,v], and let f/g take each value finitely often.  If
P_L'/n_L → f and R_L'/n_L → g uniformly on [u,v], n_L → ∞ and n_Lε_L → 0, then for large L there are finitely many pairs of
positions of P_L and R_L at distance at most ε_L, and their number is o(n_L) (proof of Theorem 6.2, 13c_distinct.tex:216-232). -/
theorem close_pairs (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hg0 : ∀ x ∈ Icc u v, 0 < g x) (hfg : ∀ c : ℝ, {x ∈ Icc u v | f x = c * g x}.Finite) (hn : Tendsto n F atTop)
    (hP : Phases F n P f u v) (hR : Phases F n R g u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) := by
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite ∧
      ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) ≤ δ * n L := fun δ hδ => by
    obtain ⟨η, N, hη, -, h⟩ := uniform hf hg hf0 hg0 hfg hδ
    filter_upwards [hP.near hη, hR.near hη, hn.eventually_ge_atTop N, hε.eventually_le_const hη] with L h1 h2 h3 h4
    exact h (n L) (ε L) (P L) (R L) h3 h4 h1 h2
  refine ⟨(key 1 one_pos).mono fun L h => h.1, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  filter_upwards [key (δ/2) (half_pos hδ), hn.eventually_gt_atTop 0] with L h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h2]
  linarith [h1.2, mul_pos hδ h2]

/-- All but o(n_L) positions of P_L have no position of the phases R_{k,L}, k in a finite list, within ε_L.  This is the part of
13c_distinct.tex:248-252 on strings of other types; for strings of the same type use the spacing in `positions`. -/
theorem close_list {κ : Type*} (s : Finset κ) {g : κ → ℝ → ℝ} {R : κ → ι → ℝ → ℝ} (hf : ContinuousOn f (Icc u v))
    (hg : ∀ k ∈ s, ContinuousOn (g k) (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) (hg0 : ∀ k ∈ s, ∀ x ∈ Icc u v, 0 < g k x)
    (hfg : ∀ k ∈ s, ∀ c : ℝ, {x ∈ Icc u v | f x = c * g k x}.Finite) (hn : Tendsto n F atTop)
    (hP : Phases F n P f u v) (hR : ∀ k ∈ s, Phases F n (R k) (g k) u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, {x ∈ Pos (P L) u v | ∃ k ∈ s, ∃ y ∈ Pos (R k L) u v, |x - y| ≤ ε L}.Finite) ∧
      Tendsto (fun L => ({x ∈ Pos (P L) u v | ∃ k ∈ s, ∃ y ∈ Pos (R k L) u v, |x - y| ≤ ε L}.ncard : ℝ) / n L)
        F (𝓝 0) := by
  have h1 := fun k hk => close_pairs hf (hg k hk) hf0 (hg0 k hk) (hfg k hk) hn hP (hR k hk) hε
  have h2 : ∀ᶠ L in F, ∀ k ∈ s, (Close (Pos (P L) u v) (Pos (R k L) u v) (ε L)).Finite :=
    (Filter.eventually_all_finset s).2 fun k hk => (h1 k hk).1
  have e : ∀ L, {x ∈ Pos (P L) u v | ∃ k ∈ s, ∃ y ∈ Pos (R k L) u v, |x - y| ≤ ε L} =
      ⋃ k ∈ s, Prod.fst '' Close (Pos (P L) u v) (Pos (R k L) u v) (ε L) := fun L => by
    ext x
    simp only [mem_iUnion, mem_image, Close, Prod.exists, exists_prop]
    constructor
    · rintro ⟨hx, k, hk, y, hy, h⟩; exact ⟨k, hk, x, y, ⟨hx, hy, h⟩, rfl⟩
    · rintro ⟨k, hk, x', y, ⟨hx, hy, h⟩, rfl⟩; exact ⟨hx, k, hk, y, hy, h⟩
  simp only [e]
  refine ⟨h2.mono fun L h => s.finite_toSet.biUnion fun k hk => (h k hk).image _, ?_⟩
  have h3 := tendsto_finsetSum s fun k hk => (h1 k hk).2
  rw [Finset.sum_const_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hn.eventually_gt_atTop 0] with L h0
    positivity
  · filter_upwards [hn.eventually_gt_atTop 0, h2] with L h0 h4
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    have h5 : (⋃ k ∈ s, Prod.fst '' Close (Pos (P L) u v) (Pos (R k L) u v) (ε L)).ncard ≤
        ∑ k ∈ s, (Close (Pos (P L) u v) (Pos (R k L) u v) (ε L)).ncard :=
      (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun k hk => ncard_image_le (h4 k hk))
    exact_mod_cast h5

/-- Finitely many types at once: the total number of pairs of positions of two different types of the list within ε_L is
o(n_L). -/
theorem close_family {κ : Type*} [DecidableEq κ] (s : Finset κ) {f : κ → ℝ → ℝ} {P : κ → ι → ℝ → ℝ}
    (hf : ∀ j ∈ s, ContinuousOn (f j) (Icc u v)) (hf0 : ∀ j ∈ s, ∀ x ∈ Icc u v, 0 < f j x)
    (hfin : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ c : ℝ, {x ∈ Icc u v | f j x = c * f k x}.Finite) (hn : Tendsto n F atTop)
    (hP : ∀ j ∈ s, Phases F n (P j) (f j) u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, ∀ t ∈ s.offDiag, (Close (Pos (P t.1 L) u v) (Pos (P t.2 L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => (∑ t ∈ s.offDiag, ((Close (Pos (P t.1 L) u v) (Pos (P t.2 L) u v) (ε L)).ncard : ℝ)) / n L)
        F (𝓝 0) := by
  have h1 : ∀ t ∈ s.offDiag, _ := fun t ht =>
    have h := Finset.mem_offDiag.1 ht
    close_pairs (hf _ h.1) (hf _ h.2.1) (hf0 _ h.1) (hf0 _ h.2.1) (hfin _ h.1 _ h.2.1 h.2.2) hn (hP _ h.1) (hP _ h.2.1) hε
  refine ⟨(Filter.eventually_all_finset _).2 fun t ht => (h1 t ht).1, ?_⟩
  have h3 := tendsto_finsetSum s.offDiag fun t ht => (h1 t ht).2
  rw [Finset.sum_const_zero] at h3
  simpa only [Finset.sum_div] using h3

end Limit

/-! ### The total densities -/

section Densities
variable {ι : Type*} {F : Filter ι} {n ε : ι → ℝ} {u v b z : ℝ} {j k : ℕ}

theorem dens_isotropic {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) (hj : 1 ≤ j) :
    Continuous (T j) ∧ ∀ x, 0 < T j x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e : T (m+1) = lineModel.T z b (m+1) := funext fun x => (lineModel.solution_eq hl hT hj x).2
  rw [e]
  exact ⟨lineModel.T_cont z b _, lineModel.T_pos z b m⟩

/-- **Δ = 1.**  Two distinct rows j ≠ k of the solution of (4.2)-(4.4) and phases with P_L'/n_L → T_j, R_L'/n_L → T_k uniformly on
[u,v]: the number of pairs of positions within ε_L = o(1/n_L) is o(n_L).  The hypothesis on T_j/T_k is Lemma 6.4. -/
theorem close_pairs_isotropic {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    {P R : ι → ℝ → ℝ} (hn : Tendsto n F atTop) (hP : Phases F n P (T j) u v) (hR : Phases F n R (T k) u v)
    (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) :=
  close_pairs (dens_isotropic hl hT hj).1.continuousOn (dens_isotropic hl hT hk).1.continuousOn
    (fun x _ => (dens_isotropic hl hT hj).2 x) (fun x _ => (dens_isotropic hl hT hk).2 x)
    (fun c => Smooth.ratio_finite_isotropic hl hT hj hk hjk c u v) hn hP hR hε

theorem dens_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (hj : 1 ≤ j) :
    (Continuous fun x : ℝ => T j (x : Circ)) ∧ ∀ x : ℝ, 0 < T j (x : Circ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e : T (m+1) = (circleModel Δ hΔ).T z b (m+1) := funext fun x => ((circleModel Δ hΔ).solution_eq hl hT hj x).2
  rw [e]
  exact ⟨((circleModel Δ hΔ).T_cont z b _).comp (AddCircle.continuous_mk' _), fun x => (circleModel Δ hΔ).T_pos z b m _⟩

/-- **Δ > 1.**  The same on a compact interval [u,v] of rapidities, with T_j, T_k at the points x of the circle ℝ/2πℤ. -/
theorem close_pairs_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    {P R : ι → ℝ → ℝ} (hn : Tendsto n F atTop) (hP : Phases F n P (fun x => T j (x : Circ)) u v)
    (hR : Phases F n R (fun x => T k (x : Circ)) u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) :=
  close_pairs (dens_easyAxis hΔ hl hT hj).1.continuousOn (dens_easyAxis hΔ hl hT hk).1.continuousOn
    (fun x _ => (dens_easyAxis hΔ hl hT hj).2 x) (fun x _ => (dens_easyAxis hΔ hl hT hk).2 x)
    (fun c => Smooth.finite_of_isolated (Smooth.isolated_easyAxis hΔ hl hT hj hk hjk c) u v) hn hP hR hε

theorem dens_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) (hj : 1 ≤ j) :
    Continuous (Plane.TE α b z j) ∧ ∀ x, 0 < Plane.TE α b z j x :=
  ⟨(Plane.tot α b z j).fn.continuous, fun x => (((Plane.irrational_solution h0 h hi).2.2.1 b z j hj).1 x).1⟩

/-- **0 < α < 1/2 irrational.**  The same for two rows of the infinite table, under the hypothesis that T_j/T_k takes each value
finitely often on [u,v], which is the consequence of Lemma 6.4 used in the paper. -/
theorem close_pairs_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : ∀ c : ℝ, {x ∈ Icc u v | Plane.TE α b z j x = c * Plane.TE α b z k x}.Finite)
    {P R : ι → ℝ → ℝ} (hn : Tendsto n F atTop) (hP : Phases F n P (Plane.TE α b z j) u v)
    (hR : Phases F n R (Plane.TE α b z k) u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) :=
  close_pairs (dens_irrational h0 h hi b z hj).1.continuousOn (dens_irrational h0 h hi b z hk).1.continuousOn
    (fun x _ => (dens_irrational h0 h hi b z hj).2 x) (fun x _ => (dens_irrational h0 h hi b z hk).2 x) hjk hn hP hR hε

end Densities

/-! ### Limits in probability -/

section Likely
open Raw (likely)
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {N : ℕ → ℝ} {u v : ℝ} {f : ℝ → ℝ}

theorem tendsto_fst_likely {G : Filter ℝ} (h : Tendsto N atTop G) : Tendsto (fun a : Σ L, Ω L => N a.1) (likely ℙ) G := by
  intro S hS
  change Tendsto (fun L => ℙ L {ω | ¬ N L ∈ S}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h hS] with L hL
  have e : {ω : Ω L | ¬ N L ∈ S} = ∅ := eq_empty_of_forall_notMem fun ω h' => h' hL
  rw [e, measure_empty]

/-- Convergence in probability, uniform on [u,v], in terms of the filter `likely`. -/
theorem unif_likely {X : ∀ L, Ω L → ℝ → ℝ}
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun L => ℙ L {ω | ∃ x ∈ Icc u v, η ≤ |X L ω x - f x|}) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun (a : Σ L, Ω L) x => X a.1 a.2 x) f (likely ℙ) (Icc u v) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  change Tendsto (fun L => ℙ L {ω | ¬ ∀ x ∈ Icc u v, dist (f x) (X L ω x) < η}) atTop (𝓝 0)
  refine (h η hη).congr fun L => congrArg _ ?_
  ext ω
  simp only [mem_ofPred_eq, not_forall, not_lt, Real.dist_eq, abs_sub_comm (f _), exists_prop]

/-- Random phases P_L that are differentiable on [u,v] with probability tending to one, with P_L'/N_L → f in probability,
uniformly on [u,v]. -/
theorem phases_likely {P P' : ∀ L, Ω L → ℝ → ℝ}
    (h : Tendsto (fun L => ℙ L {ω | ¬ ∀ x ∈ Icc u v, HasDerivWithinAt (P L ω) (P' L ω x) (Icc u v) x}) atTop (𝓝 0))
    (h' : ∀ η : ℝ, 0 < η → Tendsto (fun L => ℙ L {ω | ∃ x ∈ Icc u v, η ≤ |P' L ω x / N L - f x|}) atTop (𝓝 0)) :
    Phases (likely ℙ) (fun a => N a.1) (fun a => P a.1 a.2) f u v :=
  ⟨fun a => P' a.1 a.2, h, unif_likely ℙ h'⟩

/-- A bound o(N_L) along the filter `likely`: for every δ > 0 the probability that the random set A_L is infinite or has more than
δN_L elements tends to zero. -/
theorem likely_le {α : Type*} {A : ∀ L, Ω L → Set α} (hN : Tendsto N atTop atTop)
    (h1 : ∀ᶠ a : Σ L, Ω L in likely ℙ, (A a.1 a.2).Finite)
    (h2 : Tendsto (fun a : Σ L, Ω L => ((A a.1 a.2).ncard : ℝ) / N a.1) (likely ℙ) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ℙ L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * N L)}) atTop (𝓝 0) := by
  have h3 : ∀ᶠ a : Σ L, Ω L in likely ℙ, (A a.1 a.2).Finite ∧ ((A a.1 a.2).ncard : ℝ) ≤ δ * N a.1 := by
    filter_upwards [h1, h2.eventually_lt_const hδ, (tendsto_fst_likely ℙ hN).eventually_gt_atTop 0] with a h4 h5 h6
    exact ⟨h4, ((div_lt_iff₀ h6).1 h5).le⟩
  exact h3

end Likely

/-! ### The phase of Ψ_U -/

section Psi
open Har (DD)

/-- ∂_y log|Ψ(w+iy)| = -Im Ψ'(w)/Ψ(w) at y = 0. -/
theorem log_norm_deriv {Ψ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ Ψ w) (h0 : Ψ w ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ‖Ψ (w + y * Complex.I)‖) (-(deriv Ψ w / Ψ w).im) 0 := by
  have h2 : HasDerivAt (fun y : ℝ => w + (y:ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const Complex.I).const_add w
  have e0 : w + ((0:ℝ):ℂ) * Complex.I = w := by simp
  have h3 : HasDerivAt Ψ (deriv Ψ w) (w + ((0:ℝ):ℂ) * Complex.I) := by rw [e0]; exact h.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Ψ (w + y * Complex.I)) (deriv Ψ w * Complex.I) 0 :=
    HasDerivAt.comp (h₂ := Ψ) (h := fun y : ℝ => w + (y:ℂ) * Complex.I) (0:ℝ) h3 h2
  have h4 := (h1.div_const (Ψ w)).clog_real (by rw [e0, div_self h0]; exact Complex.one_mem_slitPlane)
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h4
  have h6 : ∀ᶠ y : ℝ in 𝓝 0, Ψ (w + y * Complex.I) ≠ 0 := h1.continuousAt.eventually_ne (by rw [e0]; exact h0)
  refine ((h5.add_const (Real.log ‖Ψ w‖)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [e0, div_self h0, div_one, Complex.reCLM_apply, mul_div_right_comm]
    simp
  · filter_upwards [h6] with y hy
    simp only [Function.comp, Complex.reCLM_apply, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 h0)]
    ring

/-- Ψ is holomorphic and has no zeros on an open set that contains the segment [u,v] - is. -/
def Regular (Ψ : ℂ → ℂ) (u v s : ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ Ψ U ∧ (∀ w ∈ U, Ψ w ≠ 0) ∧ ∀ x ∈ Icc u v, (x:ℂ) - s * Complex.I ∈ U

/-- The positions that belong to Ψ = Ψ_U on [u,v]: the points x with Ψ/|Ψ| = -1 at x - is.  The real line of the paper is the line
Im w = -s, because the edges of Ψ_U are numbered from zero in `Har.PsiO`. -/
def PosPsi (Ψ : ℂ → ℂ) (u v s : ℝ) : Set ℝ := {x ∈ Icc u v | Ψ (x - s * Complex.I) = -‖Ψ (x - s * Complex.I)‖}

/-- A holomorphic function without zeros near the segment has a phase P there, Ψ = |Ψ| exp(2πiP), and
P' = -(2π)⁻¹ ∂_y log|Ψ|. -/
theorem Regular.exists_phase {Ψ : ℂ → ℂ} {u v s : ℝ} (h : Regular Ψ u v s) : ∃ P : ℝ → ℝ, ∀ x ∈ Icc u v,
      HasDerivWithinAt P (-(2 * π)⁻¹ * deriv (fun y : ℝ => Real.log ‖Ψ ((x:ℂ) - s * Complex.I + y * Complex.I)‖) 0)
        (Icc u v) x ∧
      Ψ (x - s * Complex.I) = ‖Ψ (x - s * Complex.I)‖ * Complex.exp (2 * π * P x * Complex.I) := by
  obtain ⟨U, hU, hΨ, h0, huv⟩ := h
  rcases lt_or_ge v u with h | h
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 h)⟩
  set ψ : ℝ → ℂ := fun x => Ψ (x - s * Complex.I) with hψ
  set q : ℝ → ℂ := fun x => deriv Ψ (x - s * Complex.I) / Ψ (x - s * Complex.I) with hq
  have hγ : Continuous fun x : ℝ => (x:ℂ) - s * Complex.I := by fun_prop
  have hd : ∀ x ∈ Icc u v, DifferentiableAt ℂ Ψ (x - s * Complex.I) := fun x hx =>
    hΨ.differentiableAt (hU.mem_nhds (huv x hx))
  have h1 : ∀ x ∈ Icc u v, HasDerivAt ψ (deriv Ψ (x - s * Complex.I)) x := fun x hx => by
    have h2 : HasDerivAt (fun x : ℝ => (x:ℂ) - s * Complex.I) 1 x := (hasDerivAt_id x).ofReal_comp.sub_const _
    have h3 := HasDerivAt.comp (h₂ := Ψ) (h := fun x : ℝ => (x:ℂ) - s * Complex.I) x (hd x hx).hasDerivAt h2
    rwa [mul_one] at h3
  have hqc : ContinuousOn q (Icc u v) := ((hΨ.deriv hU).continuousOn.comp hγ.continuousOn huv).div
    (hΨ.continuousOn.comp hγ.continuousOn huv) fun x hx => h0 _ (huv x hx)
  -- ψ = ψ(u) e^G, where G is the integral of ψ'/ψ
  have hG : ∀ x ∈ Icc u v, HasDerivWithinAt (fun x => ∫ t in u..x, q t) (q x) (Icc u v) x := fun x hx => by
    have : Fact (x ∈ Icc u v) := ⟨hx⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Icc u v) ?_ ?_ (hqc x hx)
    · exact (hqc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    · exact ⟨Icc u v, self_mem_nhdsWithin, hqc.aestronglyMeasurable measurableSet_Icc⟩
  set G : ℝ → ℂ := fun x => ∫ t in u..x, q t with hGd
  have h2 : ∀ x ∈ Icc u v, ψ x * Complex.exp (-G x) = ψ u := by
    have h3 : ∀ x ∈ Icc u v, HasDerivWithinAt (fun x => ψ x * Complex.exp (-G x)) 0 (Icc u v) x := fun x hx => by
      refine ((h1 x hx).hasDerivWithinAt.mul (hG x hx).neg.cexp).congr_deriv ?_
      have h4 : Ψ (x - s * Complex.I) ≠ 0 := h0 _ (huv x hx)
      simp only [hq, hψ]
      field_simp
      ring
    intro x hx
    have h4 := constant_of_has_deriv_right_zero (fun x hx => (h3 x hx).continuousWithinAt)
      (fun x hx => (h3 x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)) x hx
    rw [h4]
    simp [hGd]
  refine ⟨fun x => (2 * π)⁻¹ * (Complex.arg (ψ u) + (G x).im), fun x hx => ⟨?_, ?_⟩⟩
  · have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x (hG x hx)
    refine ((h3.const_add (Complex.arg (ψ u))).const_mul (2 * π)⁻¹).congr_deriv ?_
    rw [(log_norm_deriv (hd x hx) (h0 _ (huv x hx))).deriv, neg_mul_neg]
    rfl
  · have h3 : ψ x = ψ u * Complex.exp (G x) := by
      rw [← h2 x hx, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have h4 : (2 * π * ((2 * π)⁻¹ * (Complex.arg (ψ u) + (G x).im) : ℝ) * Complex.I : ℂ) =
        Complex.arg (ψ u) * Complex.I + (G x).im * Complex.I := by
      have := Real.pi_ne_zero
      push_cast
      field_simp
    change ψ x = ‖ψ x‖ * Complex.exp _
    rw [h4, h3, norm_mul, Complex.norm_exp, Complex.exp_add]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ψ u), ← Complex.re_add_im (G x), Complex.exp_add]
    push_cast
    ring

/-- For a phase P with Ψ = |Ψ| exp(2πiP) the condition P(x) ∈ ℤ + 1/2 is Ψ/|Ψ| = -1, so that it does not depend on the choice
of the logarithm. -/
theorem pos_eq {Ψ : ℂ → ℂ} {P : ℝ → ℝ} {u v s : ℝ} (h0 : ∀ x ∈ Icc u v, Ψ (x - s * Complex.I) ≠ 0)
    (h : ∀ x ∈ Icc u v, Ψ (x - s * Complex.I) = ‖Ψ (x - s * Complex.I)‖ * Complex.exp (2 * π * P x * Complex.I)) :
    Pos P u v = PosPsi Ψ u v s := by
  ext x
  refine and_congr_right fun hx => ?_
  set y := Ψ (x - s * Complex.I) with hy
  have h1 : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h0 x hx)
  have h2 : y = -‖y‖ ↔ Complex.exp (2 * π * P x * Complex.I) = Complex.exp (π * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    refine ⟨fun e => mul_left_cancel₀ h1 ?_, fun e => (h x hx).trans ?_⟩
    · rw [← h x hx, mul_neg_one]; exact e
    · rw [e, mul_neg_one]
  rw [h2, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ⟨fun e => ?_, fun e => ?_⟩
  · rw [e]; push_cast; ring
  · have e2 : (P x : ℂ) = ((m + 1/2 : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_
      push_cast
      linear_combination e
    exact_mod_cast e2

theorem pos_neg (P : ℝ → ℝ) (u v : ℝ) : Pos (fun x => -P x) u v = Pos P u v := by
  ext x
  refine and_congr_right fun _ => ⟨fun ⟨m, e⟩ => ⟨-m-1, ?_⟩, fun ⟨m, e⟩ => ⟨-m-1, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-- **From (6.1) to the phases.**  Let σ = ±1, let Ψ_L be holomorphic without zeros near the segment [u,v] - is for large L, and
let 𝔇Ψ_L = (πn_L)⁻¹ ∂_y log|Ψ_L| converge to -2σf uniformly on it.  Then the phases P_L = n_L Re p_L with
p_L = σ log Ψ_L/(2πi n_L), that is Ψ_L = |Ψ_L| exp(2πiσP_L), satisfy P_L'/n_L → f uniformly on [u,v]. -/
theorem phases_psi {ι : Type*} {F : Filter ι} {n : ι → ℝ} {Ψ : ι → ℂ → ℂ} {f : ℝ → ℝ} {u v s σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ᶠ L in F, Regular (Ψ L) u v s)
    (h' : TendstoUniformlyOn (fun L (x : ℝ) => DD (n L) (Ψ L) ((x:ℂ) - s * Complex.I)) (fun x => -2 * σ * f x) F (Icc u v)) :
    ∃ P : ι → ℝ → ℝ, Phases F n P f u v ∧ ∀ᶠ L in F, Pos (P L) u v = PosPsi (Ψ L) u v s ∧ ∀ x ∈ Icc u v,
      Ψ L (x - s * Complex.I) = ‖Ψ L (x - s * Complex.I)‖ * Complex.exp (2 * π * (σ * P L x) * Complex.I) := by
  have key : ∀ L, ∃ P : ℝ → ℝ, Regular (Ψ L) u v s → ∀ x ∈ Icc u v, HasDerivWithinAt P (-(2 * π)⁻¹ *
      deriv (fun y : ℝ => Real.log ‖Ψ L ((x:ℂ) - s * Complex.I + y * Complex.I)‖) 0) (Icc u v) x ∧
      Ψ L (x - s * Complex.I) = ‖Ψ L (x - s * Complex.I)‖ * Complex.exp (2 * π * P x * Complex.I) := fun L => by
    by_cases hL : Regular (Ψ L) u v s
    · obtain ⟨P, hP⟩ := hL.exists_phase; exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun hL' => absurd hL' hL⟩
  choose P hP using key
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun L x => σ * P L x, ⟨fun L x => σ * (-(2 * π)⁻¹ *
    deriv (fun y : ℝ => Real.log ‖Ψ L ((x:ℂ) - s * Complex.I + y * Complex.I)‖) 0),
    h.mono fun L hL x hx => ((hP L hL x hx).1).const_mul σ, Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_⟩,
    h.mono fun L hL => ⟨?_, fun x hx => ?_⟩⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 h' η hη] with L h1 x hx
    have h2 := h1 x hx
    unfold DD at h2
    set D := deriv (fun y : ℝ => Real.log ‖Ψ L ((x:ℂ) - s * Complex.I + y * Complex.I)‖) 0
    have e : f x - σ * (-(2 * π)⁻¹ * D) / n L = -(σ/2) * (-2 * σ * f x - (π * n L)⁻¹ * D) := by
      rw [mul_inv, mul_inv, div_eq_mul_inv]
      linear_combination (-f x) * hσ2
    rw [Real.dist_eq] at h2 ⊢
    rw [e, abs_mul, abs_neg, abs_div, hσ1, abs_two]
    linarith [abs_nonneg (-2 * σ * f x - (π * n L)⁻¹ * D)]
  · have h1 := hP L hL
    obtain ⟨U, -, -, h0, huv⟩ := hL
    rw [← pos_eq (P := P L) (fun x hx => h0 _ (huv x hx)) fun x hx => (h1 x hx).2]
    rcases hσ with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_one_mul]; exact pos_neg _ _ _
  · have e : (2 * π * ((σ:ℂ) * ((σ * P L x : ℝ) : ℂ)) * Complex.I) = 2 * π * P L x * Complex.I := by
      have h1 : (σ:ℂ) * σ = 1 := by exact_mod_cast hσ2
      push_cast
      linear_combination (2 * π * P L x * Complex.I) * h1
    rw [e]; exact (hP L hL x hx).2

open Raw (likely)
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {N ε : ℕ → ℝ} {u v : ℝ} {f g : ℝ → ℝ}

/-- **Close pairs in probability.**  Let Ψ_L, Φ_L be random functions that with probability tending to one are holomorphic without
zeros near the segments [u,v] - is and [u,v] - is', and let 𝔇Ψ_L → -2σf, 𝔇Φ_L → -2σ'g in probability, uniformly on [u,v], where
σ, σ' = ±1.  Then for every δ > 0 the probability of more than δN_L pairs of positions at distance at most ε_L tends to zero. -/
theorem close_pairs_psi (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hg0 : ∀ x ∈ Icc u v, 0 < g x) (hfg : ∀ c : ℝ, {x ∈ Icc u v | f x = c * g x}.Finite) (hN : Tendsto N atTop atTop)
    {Ψ Φ : ∀ L, Ω L → ℂ → ℂ} {s s' σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h1 : Tendsto (fun L => ℙ L {ω | ¬ Regular (Ψ L ω) u v s}) atTop (𝓝 0))
    (h2 : Tendsto (fun L => ℙ L {ω | ¬ Regular (Φ L ω) u v s'}) atTop (𝓝 0))
    (h3 : ∀ η : ℝ, 0 < η → Tendsto (fun L => ℙ L {ω | ∃ x ∈ Icc u v,
      η ≤ |DD (N L) (Ψ L ω) ((x:ℂ) - s * Complex.I) - -2 * σ * f x|}) atTop (𝓝 0))
    (h4 : ∀ η : ℝ, 0 < η → Tendsto (fun L => ℙ L {ω | ∃ x ∈ Icc u v,
      η ≤ |DD (N L) (Φ L ω) ((x:ℂ) - s' * Complex.I) - -2 * σ' * g x|}) atTop (𝓝 0))
    (hε : Tendsto (fun L => N L * ε L) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ℙ L {ω | ¬ ((Close (PosPsi (Ψ L ω) u v s) (PosPsi (Φ L ω) u v s') (ε L)).Finite ∧
      ((Close (PosPsi (Ψ L ω) u v s) (PosPsi (Φ L ω) u v s') (ε L)).ncard : ℝ) ≤ δ * N L)}) atTop (𝓝 0) := by
  obtain ⟨P, hP, e1⟩ := phases_psi (F := likely ℙ) (n := fun a : Σ L, Ω L => N a.1) (Ψ := fun a => Ψ a.1 a.2) hσ h1
    (unif_likely ℙ (X := fun L ω x => DD (N L) (Ψ L ω) ((x:ℂ) - s * Complex.I)) h3)
  obtain ⟨R, hR, e2⟩ := phases_psi (F := likely ℙ) (n := fun a : Σ L, Ω L => N a.1) (Ψ := fun a => Φ a.1 a.2) hσ' h2
    (unif_likely ℙ (X := fun L ω x => DD (N L) (Φ L ω) ((x:ℂ) - s' * Complex.I)) h4)
  obtain ⟨h5, h6⟩ := close_pairs (ε := fun a : Σ L, Ω L => ε a.1) hf hg hf0 hg0 hfg (tendsto_fst_likely ℙ hN) hP hR
    (tendsto_fst_likely ℙ hε)
  refine likely_le ℙ (A := fun L ω => Close (PosPsi (Ψ L ω) u v s) (PosPsi (Φ L ω) u v s') (ε L)) hN ?_ ?_ hδ
  · filter_upwards [h5, e1, e2] with a h7 h8 h9
    rw [← h8.1, ← h9.1]; exact h7
  · refine h6.congr' ?_
    filter_upwards [e1, e2] with a h8 h9
    rw [h8.1, h9.1]

end Psi

/-! ### The positions of Ψ_U -/

section PsiU
open Har Seg Lim Axis InnerProductSpace

/-- Under `ZeroFree` the product Ψ_U is holomorphic and has no zeros on the rectangle about [x₁,x₂] - ia. -/
theorem psiO_regular (e : Ends) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    {x₁ x₂ a τ t : ℝ} (hτ : 0 < τ) (hreg : ∀ w ∈ Rect x₁ x₂ a τ, EdgeReg s c η w) {L : ℕ} {Q : ℂ → ℂ} {u v : ℕ}
    {F : ℕ → ℕ → ℂ → ℂ} (hZ : ZeroFree (e.h s c η L) Q t (arcsO u v) (Rect x₁ x₂ a τ) F) :
    Regular (PsiO (e.h s c η L) F u v) x₁ x₂ a := by
  have hh : ∀ l, DifferentiableOn ℂ (e.h s c η L l) (Rect x₁ x₂ a τ) ∧ ∀ w ∈ Rect x₁ x₂ a τ, e.h s c η L l w ≠ 0 := fun l => by
    obtain ⟨g1, g2⟩ := c₀_good e hs hc hη hreg l
    have e1 : e.h s c η L l = fun w => e.c₀ s c η l w * s (w/2 + l*η) ^ (e.r * L) := funext (e.h_eq s c η L l)
    have h2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*η) := hs.comp (by fun_prop)
    rw [e1]
    exact ⟨g2.fun_mul (h2.differentiableOn.fun_pow _), fun w hw => mul_ne_zero (g1 w hw) (pow_ne_zero _ ((hreg w hw).s_ne l))⟩
  have hF : ∀ i j, (i,j) ∈ arcsO u v → DifferentiableOn ℂ (F i j) (Rect x₁ x₂ a τ) ∧ ∀ w ∈ Rect x₁ x₂ a τ, F i j w ≠ 0 :=
    fun i j h => ⟨(hZ _ h).1, fun w hw => ((hZ _ h).2 w hw).1⟩
  obtain ⟨a1, b1⟩ := hF v (u+v) (by simp [arcsO])
  obtain ⟨a2, b2⟩ := hF 0 (u+2*v) (by simp [arcsO])
  obtain ⟨a3, b3⟩ := hF (u+v+1) (u+2*v+1) (by simp [arcsO])
  obtain ⟨a4, b4⟩ := hF 0 v (by simp [arcsO])
  obtain ⟨a5, b5⟩ := hh (u+v)
  obtain ⟨a6, b6⟩ := hh (u+2*v)
  have h0 : ∀ w ∈ Rect x₁ x₂ a τ, e.h s c η L (u+v) w * e.h s c η L (u+2*v) w * F 0 v w ≠ 0 := fun w hw =>
    mul_ne_zero (mul_ne_zero (b5 w hw) (b6 w hw)) (b4 w hw)
  refine ⟨Rect x₁ x₂ a τ, Rect_open _ _ _ _, ((a1.fun_mul a2).fun_mul a3).fun_div ((a5.fun_mul a6).fun_mul a4) h0, fun w hw =>
    div_ne_zero (mul_ne_zero (mul_ne_zero (b1 w hw) (b2 w hw)) (b3 w hw)) (h0 w hw), fun x hx => ⟨?_, ?_⟩⟩
  · have e1 : ((x:ℂ) - a * Complex.I).re = x := by simp
    rw [e1]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have e1 : ((x:ℂ) - a * Complex.I).im + a = 0 := by simp
    rw [e1, abs_zero]; exact hτ

/-- If A_L has probability tending to one and implies B_L, then B_L has probability tending to one. -/
theorem prob_mono {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {A B : ∀ L, Ω L → Prop}
    (h : Tendsto (fun L => P L {ω | ¬ A L ω}) atTop (𝓝 0)) (hAB : ∀ L ω, A L ω → B L ω) :
    Tendsto (fun L => P L {ω | ¬ B L ω}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun L =>
    measure_mono fun ω h1 h2 => h1 (hAB L ω h2)

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {F G : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ δ : ℝ} {ε : ℕ → ℝ}

/-- **Two types at Δ = 1.**  Under the premises of (6.1) for the rows j+1 ≠ k+1, see `Har.DPsi_isotropic`, and for ε_L = o(1/L):
for every δ > 0 the probability that Ψ_{j+1} and Ψ_{k+1} have more than δrL pairs of positions in [x₁,x₂] at distance at most ε_L
tends to zero (13c_distinct.tex:10-11, 216-232). -/
theorem close_psi_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) {j k : ℕ} (hjk : j ≠ k) (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 (arcsO (j+1) 1)
      (Rect x₁ x₂ ((j+3:ℕ)*1) τ) (F L ω)}) atTop (𝓝 0))
    (hZ' : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 (arcsO (k+1) 1)
      (Rect x₁ x₂ ((k+3:ℕ)*1) τ) (G L ω)}) atTop (𝓝 0))
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Close
      (PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*1))
      (PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (G L ω) (k+1) 1) x₁ x₂ ((k+3:ℕ)*1)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl
  have hT' := hT
  rw [← hs] at hl' hT'
  have hj := dens_isotropic hl' hT' (show 1 ≤ j+1 by omega)
  have hk := dens_isotropic hl' hT' (show 1 ≤ k+1 by omega)
  have reg : ∀ {a : ℝ}, ∀ w ∈ Rect x₁ x₂ a τ, EdgeReg id (fun _ => 1) Complex.I w := fun w hw => reg_line (hx _ hw.1)
  obtain ⟨a1, a2⟩ := DPsi_isotropic hl hT h1 hI h0 hd e P r hν h315 j hτ hx hZ
  obtain ⟨b1, b2⟩ := DPsi_isotropic hl hT h1 hI h0 hd e P r hν h315 k hτ hx hZ'
  exact close_pairs_psi P (N := fun L => ((e.r * L : ℕ) : ℝ)) hj.1.continuousOn hk.1.continuousOn (fun x _ => hj.2 x)
    (fun x _ => hk.2 x) (fun c => Smooth.ratio_finite_isotropic hl' hT' (by omega) (by omega) (by omega : j+1 ≠ k+1) c x₁ x₂)
    (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Or.inl rfl) (Or.inl rfl)
    (prob_mono hZ fun L ω => psiO_regular (s := id) (c := fun _ => 1) (η := Complex.I) e differentiable_id
      (differentiable_const _) Complex.I_re hτ reg)
    (prob_mono hZ' fun L ω => psiO_regular (s := id) (c := fun _ => 1) (η := Complex.I) e differentiable_id
      (differentiable_const _) Complex.I_re hτ reg)
    (fun η hη => by simpa only [a1, mul_one] using a2 η hη) (fun η hη => by simpa only [b1, mul_one] using b2 η hη) hε hδ

/-- **Two types at Δ > 1.**  The statement of `close_psi_isotropic` under the premises of `Har.DPsi_easyAxis`, for an interval
(x₁-τ,x₂+τ) in (0,2π) that does not contain π. -/
theorem close_psi_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0)
    (e : Ends) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    {j k : ℕ} (hjk : j ≠ k) (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω))
      (Real.arcosh Δ) (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) τ) (F L ω)}) atTop (𝓝 0))
    (hZ' : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω))
      (Real.arcosh Δ) (arcsO (k+1) 1) (Rect x₁ x₂ ((k+3:ℕ)*Real.arcosh Δ) τ) (G L ω)}) atTop (𝓝 0))
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Close
      (PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ))
      (PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (G L ω) (k+1) 1) x₁ x₂ ((k+3:ℕ)*Real.arcosh Δ))
      (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have hj := dens_easyAxis hΔ hl hT (show 1 ≤ j+1 by omega)
  have hk := dens_easyAxis hΔ hl hT (show 1 ≤ k+1 by omega)
  have reg : ∀ {a : ℝ}, ∀ w ∈ Rect x₁ x₂ a τ, EdgeReg Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) w := fun w hw =>
    reg_circ (Har.sin_ne (hx _ hw.1).1 (hx _ hw.1).2.1 (hx _ hw.1).2.2)
  obtain ⟨a1, a2⟩ := DPsi_easyAxis hΔ hl hT h1 hI h0 hd e P r hν h315 j hτ hx hZ
  obtain ⟨b1, b2⟩ := DPsi_easyAxis hΔ hl hT h1 hI h0 hd e P r hν h315 k hτ hx hZ'
  exact close_pairs_psi P (N := fun L => ((e.r * L : ℕ) : ℝ)) hj.1.continuousOn hk.1.continuousOn (fun x _ => hj.2 x)
    (fun x _ => hk.2 x)
    (fun c => Smooth.finite_of_isolated (Smooth.isolated_easyAxis hΔ hl hT (by omega) (by omega) (by omega : j+1 ≠ k+1) c) x₁ x₂)
    (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Or.inl rfl) (Or.inl rfl)
    (prob_mono hZ fun L ω => psiO_regular e Complex.differentiable_sin Complex.differentiable_cos (sin_eta _) hτ reg)
    (prob_mono hZ' fun L ω => psiO_regular e Complex.differentiable_sin Complex.differentiable_cos (sin_eta _) hτ reg)
    (fun η hη => by simpa only [a1, mul_one] using a2 η hη) (fun η hη => by simpa only [b1, mul_one] using b2 η hη) hε hδ

open Ang Plane in
/-- **Two types at an irrational angle 0 < α < 1/2.**  The statement of `close_psi_isotropic` for two rows j, k of the infinite
table under the premises of `Har.DPsi_ordinary`, if T_j/T_k takes each value finitely often on [x₁,x₂]. -/
theorem close_psi_irrational {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : ∀ c : ℝ, {x ∈ Icc x₁ x₂ | TE α b z j x = c * TE α b z k x}.Finite)
    (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α j).u (row α j).v) (Rect x₁ x₂ (hgtO α j) τ) (F L ω)}) atTop (𝓝 0))
    (hZ' : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α k).u (row α k).v) (Rect x₁ x₂ (hgtO α k) τ) (G L ω)}) atTop (𝓝 0))
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Close
      (PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂ (hgtO α j))
      (PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (G L ω) (row α k).u (row α k).v) x₁ x₂ (hgtO α k))
      (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have hL := inf_of_irrational hα hα' hi
  have hj' := dens_irrational hα hα' hi b z hj
  have hk' := dens_irrational hα hα' hi b z hk
  have reg : ∀ {a : ℝ}, ∀ w ∈ Rect x₁ x₂ a τ, EdgeReg Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) w := fun w hw =>
    reg_plane (hx _ hw.1)
  obtain ⟨a1, a2⟩ := DPsi_ordinary P hL b z (fun j h _ => hI j h) (fun j h _ => hI0 j h) (fun j h _ => hId j h) e r hr hν h315
    hj le_top hτ hx hZ
  obtain ⟨b1, b2⟩ := DPsi_ordinary P hL b z (fun j h _ => hI j h) (fun j h _ => hI0 j h) (fun j h _ => hId j h) e r hr hν h315
    hk le_top hτ hx hZ'
  exact close_pairs_psi P (N := fun L => ((e.r * L : ℕ) : ℝ)) hj'.1.continuousOn hk'.1.continuousOn (fun x _ => hj'.2 x)
    (fun x _ => hk'.2 x) hjk (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Ang.sg_cases α j) (Ang.sg_cases α k)
    (prob_mono hZ fun L ω => psiO_regular e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta _) hτ reg)
    (prob_mono hZ' fun L ω => psiO_regular e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta _) hτ reg)
    (fun η hη => by simpa only [a1, neg_mul] using a2 η hη) (fun η hη => by simpa only [b1, neg_mul] using b2 η hη) hε hδ

end PsiU

#print axioms positions
#print axioms pair_unique
#print axioms uniform
#print axioms close_pairs
#print axioms close_list
#print axioms close_family
#print axioms close_pairs_isotropic
#print axioms close_pairs_easyAxis
#print axioms close_pairs_irrational
#print axioms phases_psi
#print axioms close_pairs_psi
#print axioms close_psi_isotropic
#print axioms close_psi_easyAxis
#print axioms close_psi_irrational
end XXZ.AnnalsGibbs.TBA.Pairs
end

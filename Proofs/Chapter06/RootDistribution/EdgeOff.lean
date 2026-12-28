import Original56.EdgeRows
import Original56.TieArc

/-!
13b_precision.tex:103-120 at every point off the ties, Δ = cos πα with 0 < α ≤ 1/2, b real and z ≤ 0.  D(p,k,x) is a continuous
version of the differences 𝓛_{π+π(p+2kα)} - c(p,x) for a measure with the rows (5.3) (`Tie.DV`); nd p = dist(πp, 2πℤ)/π is the
distance of the edge π+πp from π modulo 2π, in units of π.

* `offtie_DV`, `closest_edge`, `closest_DV`: the strict inequalities of 13b_precision.tex:103-119 for D at every point.
* `ends_outer`: 13b_precision.tex:113-120.  The edges i, …, j lie in a strict segment (a,b) without ties; the first insertion in
  (a,b) that meets i, …, j is an end of the strict segment (i,j).
* `ends_gen`: both ends of a strict segment dominate its interior, for generic p at an irrational angle.  `EdgeOffB` has the same
  for all p ≠ p₀ near a base point p₀ at every angle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie
open Axis (Cyl VC)
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-! ### The distances of the edges from π -/

theorem hT_nd {x : ℝ} (hx : x ≠ 0) (α q : ℝ) (l l' : ℕ) :
    hT α x (π*q) l < hT α x (π*q) l' ↔ nd (q + 2 * l' * α) < nd (q + 2 * l * α) := by
  unfold hT nd
  rw [Th_lt hx, div_lt_div_iff_of_pos_right Real.pi_pos, show π*q + 2*l*(π*α) = π*(q + 2*l*α) by ring,
    show π*q + 2*l'*(π*α) = π*(q + 2*l'*α) by ring]

theorem hT_eq_nd {x : ℝ} (hx : x ≠ 0) {q : ℝ} {l l' : ℕ} (h : hT α x (π*q) l = hT α x (π*q) l') :
    nd (q + 2 * l * α) = nd (q + 2 * l' * α) :=
  le_antisymm (not_lt.1 fun h1 => ((hT_nd hx α q l l').2 h1).ne h) (not_lt.1 fun h1 => ((hT_nd hx α q l' l).2 h1).ne h.symm)

theorem strictSeg_nd {x : ℝ} (hx : x ≠ 0) {q : ℝ} {i j : ℕ} : StrictSeg (hT α x (π*q)) i j ↔ i < j ∧ ∀ l : ℕ, i < l → l < j →
    nd (q + 2 * i * α) < nd (q + 2 * l * α) ∧ nd (q + 2 * j * α) < nd (q + 2 * l * α) := by
  simp only [StrictSeg, hT_nd hx]

theorem hT_base (x s : ℝ) (M l : ℕ) : hT α x (s - 2*M*(π*α)) (l+M) = hT α x s l := by
  unfold hT; congr 1; push_cast; ring

/-- A segment that is strict at the base point q is strict near q, at every x ≠ 0. -/
theorem strict_near {q : ℝ} {n : ℕ} (hn : 0 < n)
    (hs : ∀ k : ℕ, 0 < k → k < n → nd q < nd (q + 2 * k * α) ∧ nd (q + 2 * n * α) < nd (q + 2 * k * α)) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ x : ℝ, x ≠ 0 → StrictSeg (hT α x (π*(q + η))) 0 n := by
  have lip : ∀ q q' : ℝ, nd q < nd q' → ∀ᶠ η in 𝓝 (0:ℝ), nd (q + η) < nd (q' + η) := fun q q' h => by
    have c : ContinuousAt (fun η : ℝ => |η|) 0 := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds (show |(0:ℝ)| < (nd q' - nd q) / 2 by rw [abs_zero]; linarith))] with η hη
    have h1 := nd_shift (q + η) (-η)
    rw [abs_neg, add_neg_cancel_right] at h1
    have h2 := nd_shift q' η
    linarith
  have s1 : ∀ᶠ η in 𝓝 (0:ℝ), ∀ k ∈ Iio n, 0 < k →
      nd (q + η) < nd (q + η + 2 * k * α) ∧ nd (q + η + 2 * n * α) < nd (q + η + 2 * k * α) := by
    refine (eventually_all_finite (Set.finite_Iio n)).2 fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact Eventually.of_forall fun η h => absurd h (lt_irrefl _)
    · filter_upwards [lip _ _ (hs k h0 hk).1, lip _ _ (hs k h0 hk).2] with η h1 h2 _
      rw [add_right_comm q η, add_right_comm q η]
      exact ⟨h1, h2⟩
  filter_upwards [s1] with η h x hx
  refine (strictSeg_nd hx).2 ⟨hn, fun l l1 l2 => ?_⟩
  rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  exact h l l2 l1

/-- For small η ≠ 0 the edges i, j ≤ N tie only if (i-j)α is an integer. -/
theorem ties_avoid (q : ℝ) (N : ℕ) : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ i j : ℕ, i ≤ N → j ≤ N → (∀ m : ℤ, ((i:ℝ) - j) * α ≠ m) →
    nd (q + η + 2 * i * α) ≠ nd (q + η + 2 * j * α) := by
  have h1 : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ s ∈ Finset.range (2*N+1), ∀ m : ℤ, q + s * α + η ≠ m :=
    (Filter.eventually_all_finset _).2 fun s _ => ev_not_int _
  filter_upwards [h1] with η h1 i j hi hj h he
  obtain ⟨m, hm | hm⟩ := nd_eq_cases he
  · exact h m (by linarith)
  · refine h1 (i + j) (Finset.mem_range.2 (by omega)) m ?_
    push_cast; linarith

/-- The block 0, …, n of an orbit inside a strict segment I < 0, n < J, counted from its left end. -/
theorem orbit_outer {p : ℝ} {n : ℕ} {I J : ℤ} (h1 : I < 0) (h2 : (n:ℤ) < J) (h3 : ∀ l : ℤ, I < l → l < J →
      dpi (π + (π*p + 2 * I * (π*α))) < dpi (π + (π*p + 2 * l * (π*α))) ∧
        dpi (π + (π*p + 2 * J * (π*α))) < dpi (π + (π*p + 2 * l * (π*α)))) :
    ∃ M N : ℕ, 0 < M ∧ n + M < N ∧ ∀ k : ℕ, 0 < k → k < N → nd (p - 2*M*α) < nd (p - 2*M*α + 2 * k * α) ∧
      nd (p - 2*M*α + 2 * N * α) < nd (p - 2*M*α + 2 * k * α) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, I = -(M:ℤ) := ⟨(-I).toNat, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, J = (N:ℤ) - M := ⟨(J+M).toNat, by omega⟩
  refine ⟨M, N, by omega, by omega, fun k k1 k2 => ?_⟩
  have h := h3 ((k:ℤ) - M) (by omega) (by omega)
  unfold nd
  rw [div_lt_div_iff_of_pos_right Real.pi_pos, div_lt_div_iff_of_pos_right Real.pi_pos,
    show π*(p - 2*M*α) = π*p + 2 * ((-(M:ℤ) : ℤ) : ℝ) * (π*α) by push_cast; ring,
    show π*(p - 2*M*α + 2*k*α) = π*p + 2 * (((k:ℤ) - M : ℤ) : ℝ) * (π*α) by push_cast; ring,
    show π*(p - 2*M*α + 2*N*α) = π*p + 2 * (((N:ℤ) - M : ℤ) : ℝ) * (π*α) by push_cast; ring]
  exact h

/-! ### From almost every point to every point -/

/-- A strict comparison of 𝓛 with a margin at almost all points near (x, πp+c) gives the strict comparison of D at (p,x). -/
theorem DV_lt {μ : Measure Cyl} {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D) {p x : ℝ}
    (hp : p ∈ U) (hx : x ≠ 0) {l k : ℕ} (hl : l ≤ n) (hk : k ≤ n) {c a a' ε γ : ℝ} (h0 : 0 < ε) (h1 : 0 < γ)
    (e1 : ∀ p' x' : ℝ, LP α μ (π*p' + c + a) x' = LP α μ (π * (p' + 2 * l * α)) x')
    (e2 : ∀ p' x' : ℝ, LP α μ (π*p' + c + a') x' = LP α μ (π * (p' + 2 * k * α)) x')
    (h : ∀ᵐ q : ℝ × ℝ, dist q (x, π*p + c) < ε → LP α μ (q.2 + a) q.1 ≤ LP α μ (q.2 + a') q.1 - γ) : D p l x < D p k x := by
  have hπ := Real.pi_pos
  by_contra hlt
  have hc := (hD.cont p hp l hl x (hD.good _ _ (good_of_ne hx _)) (good_of_ne hx _)).sub
    (hD.cont p hp k hk x (hD.good _ _ (good_of_ne hx _)) (good_of_ne hx _))
  have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (p, x), -γ < D z.1 l z.2 - D z.1 k z.2 :=
    hc.eventually (lt_mem_nhds (show -γ < D p l x - D p k x by linarith [not_lt.1 hlt]))
  have h3 : ∀ᶠ p' in 𝓝 p, p' ∈ U ∧ ∀ᶠ x' in 𝓝 x, -γ < D p' l x' - D p' k x' :=
    (hD.op.eventually_mem hp).and (Filter.Eventually.curry_nhds h2)
  have c1 : Tendsto (fun s : ℝ => (s - c) / π) (𝓝 (π*p + c)) (𝓝 p) := by
    have : ContinuousAt (fun s : ℝ => (s - c) / π) (π*p + c) := by fun_prop
    rwa [ContinuousAt, add_sub_cancel_right, mul_div_cancel_left₀ _ hπ.ne'] at this
  obtain ⟨s, hs, hs1, hs2⟩ := (Measure.dense_of_ae (ae_heights h)).inter_nhds_nonempty
    ((c1.eventually h3).and (Metric.ball_mem_nhds (π*p + c) h0))
  obtain ⟨d, hd⟩ := hD.ae _ hs1.1
  obtain ⟨x', ⟨h4, h5, h6⟩, h7, h8⟩ := (Measure.dense_of_ae (hs.and ((hd l hl).and (hd k hk)))).inter_nhds_nonempty
    (hs1.2.and (Metric.ball_mem_nhds x h0))
  have h9 := h4 (by rw [Prod.dist_eq]; exact max_lt h8 hs2)
  have e : π * ((s - c) / π) + c = s := by field_simp; ring
  have e3 := e1 ((s - c) / π) x'
  have e4 := e2 ((s - c) / π) x'
  rw [e] at e3 e4
  change LP α μ (s + a) x' ≤ LP α μ (s + a') x' - γ at h9
  rw [e3, e4] at h9
  linarith

/-- D_J α is an integer for the last row J. -/
theorem period_int (hJ : Complete α J) : ∃ K : ℤ, (((row α J).u + (row α J).v : ℕ) : ℝ) * α = K := by
  obtain ⟨⟨n₁, e1⟩, n₂, e2⟩ := steps_uv (hJ.toAdm.inv J le_rfl)
  have hd : (row α J).A - (row α J).c = 0 := hJ.d_last
  refine ⟨n₁ + n₂, ?_⟩
  push_cast
  linear_combination e1 + e2 - (row α J).σ * hd

/-- The lengths D_r = u_r + v_r increase strictly. -/
theorem D_inj (h : α ≤ 1/2) {r s : ℕ} (e : (row α r).u + (row α r).v = (row α s).u + (row α s).v) : r = s := by
  have hm : StrictMono fun r => (row α r).u + (row α r).v := strictMono_nat_of_lt_succ fun r => by
    have h1 := len_succ h r
    have h2 := v_pos α r
    change (row α r).u + (row α r).v < (row α (r+1)).u + (row α (r+1)).v
    omega
  exact hm.injective e

section Rows
variable (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, Tie.DV α μ (U n) G n D)
include hL z0 hμ hR hD

/-- **13b_precision.tex:104-113 at every point** for a continuous version D(p,k,x) of the differences 𝓛_{π+π(p+2kα)} - c(p,x)
(`Tie.DV`; the instances are `Tie.dV_irr` and `Tie.dV_pot`).  The edges of the strict segment (i,j) are counted from M steps
before the base point p, and the edges M, …, M+n are compared. -/
theorem offtie_DV {p x : ℝ} {n M i k j : ℕ} (hp : p ∈ U n) (hx : x ≠ 0) (hs : StrictSeg (hT α x (π*p - 2*M*(π*α))) i j)
    (hk : MaxAt (hT α x (π*p - 2*M*(π*α))) i k j) (h1 : M ≤ k) (h2 : k ≤ M + n) :
    ∀ l, i < l → l < j → l ≠ k → M ≤ l → l ≤ M + n → D p (l-M) x < D p (k-M) x := by
  intro l l1 l2 l3 l4 l5
  obtain ⟨ε, γ, h3, h4, h5⟩ := margin_rows hL b z0 hμ hR hx hs hk
  have e : ∀ m : ℕ, M ≤ m → ∀ p' x' : ℝ,
      LP α μ (π*p' + -(2*M*(π*α)) + 2*m*(π*α)) x' = LP α μ (π * (p' + 2 * (m-M:ℕ) * α)) x' := fun m hm p' x' => by
    rw [Nat.cast_sub hm]; congr 1; ring
  refine DV_lt (hD n) hp hx (by omega) (by omega) h3 h4 (e l l4) (e k h1) ?_
  filter_upwards [h5] with q h6 h7
  exact h6 (by rwa [sub_eq_add_neg]) l l1 l2 l3

/-- **13b_precision.tex:117-119 at every point**: an edge k₀ at distance < πc_J from π dominates all edges that are not congruent
to k₀ modulo the period D_J of a rational rotation. -/
theorem closest_edge (hJ : Complete α J) {p x : ℝ} {n k₀ : ℕ} (hp : p ∈ U n) (hx : x ≠ 0) (hk : k₀ ≤ n) {m : ℤ}
    (h0 : |p + 2*k₀*α - 2*m| < (row α J).c) :
    ∀ l ≤ n, ¬ (((row α J).u + (row α J).v : ℕ) : ℤ) ∣ (l:ℤ) - k₀ → D p l x < D p k₀ x := by
  intro l hl hdvd
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := period_int hJ
  set S : ℕ := (row α J).u + (row α J).v with hS
  have hS0 : 0 < S := by have := v_pos α J; omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ((l:ℤ) - k₀) % S = r := ⟨(((l:ℤ) - k₀) % S).toNat, by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]⟩
  have r1 : 0 < r := Nat.pos_of_ne_zero fun h => hdvd (Int.dvd_of_emod_eq_zero (by rw [hr, h]; rfl))
  have r2 : r < S := by have := Int.emod_lt_of_pos ((l:ℤ) - k₀) (show (0:ℤ) < S by omega); omega
  have hl' : (l:ℝ) - k₀ = r + S * ((((l:ℤ) - k₀) / S : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv ((l:ℤ) - k₀) S
    rw [hr] at this
    exact_mod_cast this.symm
  set t : ℤ := ((l:ℤ) - k₀) / S
  obtain ⟨ε, γ, h3, h4, h5⟩ := period_rows hL b z0 hμ hR hJ (s₀ := π*p + π*(2*k₀*α - 2*m)) hx (by
    rw [show π*p + π*(2*k₀*α - 2*m) = π*(p + 2*k₀*α - 2*m) by ring, abs_mul, abs_of_pos hπ]
    exact mul_lt_mul_of_pos_left h0 hπ)
  refine DV_lt (hD n) hp hx hl hk (c := π*(2*k₀*α - 2*m)) (a := 2*r*(π*α)) (a' := 2*((0:ℕ):ℝ)*(π*α))
    h3 h4 (fun p' x' => ?_) (fun p' x' => ?_) ?_
  · rw [show π * (p' + 2*l*α) = π*p' + π*(2*k₀*α - 2*m) + 2*r*(π*α) + ((t*K + m : ℤ) : ℝ) * (2*π) by
      push_cast; linear_combination 2*π*α*hl' + 2*π*t*hK, LP_per]
  · rw [show π * (p' + 2*k₀*α) = π*p' + π*(2*k₀*α - 2*m) + 2*((0:ℕ):ℝ)*(π*α) + (m:ℝ) * (2*π) by push_cast; ring, LP_per]
  · filter_upwards [h5] with q h6 h7
    exact h6 h7 r r1 r2

/-- **13b_precision.tex:117-119 at every point**: the closest edge of a rational rotation dominates its period. -/
theorem closest_DV (hJ : Complete α J) {p x : ℝ} {n : ℕ} (hp : p ∈ U n) (hx : x ≠ 0) (h0 : |π*p| < π * (row α J).c) :
    ∀ l, 0 < l → l < (row α J).u + (row α J).v → l ≤ n → D p l x < D p 0 x := by
  intro l l1 l2 l3
  rw [abs_mul, abs_of_pos Real.pi_pos] at h0
  refine closest_edge hL b z0 hμ hR hD hJ hp hx (Nat.zero_le n) (m := 0) (by simpa using lt_of_mul_lt_mul_left h0 Real.pi_pos.le)
    l l3 fun h => ?_
  have := Int.le_of_dvd (by push_cast; omega) h
  push_cast at this
  omega

/-- **13b_precision.tex:113-120**: the strict segment (a,b), counted from M steps before p, contains (i,j) and has no ties in its
interior.  An end of (i,j) inside (a,b) dominates the interior of (i,j). -/
theorem ends_outer {p x : ℝ} {n M a c i j : ℕ} (hp : p ∈ U n) (hx : x ≠ 0) (hj : j ≤ n)
    (ho : StrictSeg (hT α x (π*(p - 2*M*α))) a c) (ha : a ≤ i + M) (hc : j + M ≤ c)
    (hne : ∀ l l' : ℕ, a < l → l < c → a < l' → l' < c → l ≠ l' →
      nd (p - 2*M*α + 2 * l * α) ≠ nd (p - 2*M*α + 2 * l' * α))
    (hs : StrictSeg (hT α x (π*p)) i j) {l : ℕ} (l1 : i < l) (l2 : l < j) :
    (a < i + M → D p l x < D p i x) ∧ (j + M < c → D p l x < D p j x) := by
  have e : π*(p - 2*M*α) = π*p - 2*M*(π*α) := by ring
  have hs' : StrictSeg (hT α x (π*(p - 2*M*α))) (i+M) (j+M) := by
    refine ⟨by omega, fun k k1 k2 => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + M := ⟨k - M, by omega⟩
    rw [e, hT_base, hT_base, hT_base]
    exact hs.2 k (by omega) (by omega)
  constructor
  · intro h
    obtain ⟨i', j', a1, a2, a3, a4, a5, a6⟩ := first_left ho h hc hs' fun k k1 k2 k3 he =>
      hne k (i+M) k1 k2 h (by omega) k3 (hT_eq_nd hx he)
    rw [e] at a5 a6
    have := offtie_DV hL b z0 hμ hR hD hp hx a5 a6 (by omega) (by omega) (l+M) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rwa [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
  · intro h
    obtain ⟨i', j', a1, a2, a3, a4, a5, a6⟩ := first_right ho ha h hs' fun k k1 k2 k3 he =>
      hne k (j+M) k1 k2 (by omega) h k3 (hT_eq_nd hx he)
    rw [e] at a5 a6
    have := offtie_DV hL b z0 hμ hR hD hp hx a5 a6 (by omega) (by omega) (l+M) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rwa [Nat.add_sub_cancel, Nat.add_sub_cancel] at this

/-- **13b_precision.tex:119-120, irrational angles**: without ties both ends of a strict segment dominate its interior. -/
theorem ends_gen (hi : Λ = ⊤) {p x : ℝ} {n i j : ℕ} (hg : Gen α (π*p)) (hp : p ∈ U n) (hx : x ≠ 0) (hj : j ≤ n)
    (hs : StrictSeg (hT α x (π*p)) i j) : ∀ l, i < l → l < j → D p l x < min (D p i x) (D p j x) := by
  subst hi
  obtain ⟨I, J, h1, h2, h3⟩ := outer hL (fun l => hg.ne l) (show (0:ℤ) ≤ (n:ℤ) by omega)
  obtain ⟨M, N, h4, h5, h6⟩ := orbit_outer h1 h2 h3
  intro l l1 l2
  have ho : StrictSeg (hT α x (π*(p - 2*M*α))) 0 N := (strictSeg_nd hx).2 ⟨by omega, fun k k1 k2 => by
    simpa using h6 k k1 k2⟩
  have h7 := ends_outer hL b z0 hμ hR hD hp hx hj ho (Nat.zero_le _) (by omega) (fun k k' _ _ _ _ hk he => by
    have h8 := hg.inj hL (a₁ := (k:ℤ) - M) (a₂ := (k':ℤ) - M) (by
      unfold nd at he
      rw [div_left_inj₀ Real.pi_pos.ne', show π*(p - 2*M*α + 2*k*α) = π*p + 2 * (((k:ℤ) - M : ℤ) : ℝ) * (π*α) by push_cast; ring,
        show π*(p - 2*M*α + 2*k'*α) = π*p + 2 * (((k':ℤ) - M : ℤ) : ℝ) * (π*α) by push_cast; ring] at he
      exact he)
    omega) hs l1 l2
  exact lt_min (h7.1 (by omega)) (h7.2 (by omega))
end Rows

#print axioms offtie_DV
#print axioms closest_edge
#print axioms closest_DV
#print axioms ends_gen
end XXZ.AnnalsGibbs.TBA.Original

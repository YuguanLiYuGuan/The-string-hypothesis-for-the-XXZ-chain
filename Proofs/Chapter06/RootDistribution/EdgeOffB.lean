import Original56.EdgeOff

/-!
13b_precision.tex:117-120 and 161-166 near the ties, Δ = cos πα with 0 < α ≤ 1/2, b real and z ≤ 0.  D(p,k,x) is a continuous
version of the differences 𝓛_{π+π(p+2kα)} - c(p,x) for a measure with the rows (5.3) (`Tie.DV`).

* `ends_near`: for all p ≠ p₀ near a base point p₀ both ends of a strict segment dominate its interior.  Irrational angles
  (`ends_near_irr`): the edges lie in a strict segment that is the same for all p near p₀.  Rational angles (`ends_near_rat`): the
  outer segment is a period that starts at its closest edge, and `closest_edge` compares with that edge.
* `arc_off`, `between_off`, `offArc_DV`: the comparisons for y ≠ 0 near the tie of row r.
* `tieW_germ`, `tie_pos_row`: B(x,y) > 0 for small y ≠ 0, and by Hopf's lemma (`tie_pos`) B(x,0) > 0 (13b_precision.tex:161-166).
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

section Rows
variable (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, Tie.DV α μ (U n) G n D)
include hL z0 hμ hR hD

/-- 13b_precision.tex:119-120 near a base point p₀ at an irrational angle: the edges 0, …, n of p₀ avoid π. -/
theorem ends_near_irr (hi : Λ = ⊤) {p₀ : ℝ} {n : ℕ} (hp : p₀ ∈ U n) (h0 : ∀ l ≤ n, nd (p₀ + 2 * l * α) ≠ 0) :
    ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ x : ℝ, x ≠ 0 → ∀ i j : ℕ, j ≤ n → StrictSeg (hT α x (π*(p₀ + η))) i j →
      ∀ l, i < l → l < j → D (p₀ + η) l x < min (D (p₀ + η) i x) (D (p₀ + η) j x) := by
  subst hi
  obtain ⟨I, J, h1, h2, h3⟩ := outer_avoid (s := π*p₀) hL (show (0:ℤ) ≤ (n:ℤ) by omega) fun l l1 l2 => by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le l1
    refine lt_of_le_of_ne (dpi_nonneg _) fun h => h0 k (by omega) ?_
    unfold nd
    rw [show π*(p₀ + 2*k*α) = π*p₀ + 2*((k:ℤ):ℝ)*(π*α) by push_cast; ring, ← h, zero_div]
  obtain ⟨M, N, h4, h5, h6⟩ := orbit_outer h1 h2 h3
  have c1 : Tendsto (fun η : ℝ => p₀ + η) (𝓝 0) (𝓝 p₀) := by
    have : ContinuousAt (fun η : ℝ => p₀ + η) 0 := by fun_prop
    rwa [ContinuousAt, add_zero] at this
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (strict_near (by omega) h6), ties_avoid (p₀ - 2*M*α) N,
    eventually_nhdsWithin_of_eventually_nhds (c1.eventually ((hD n).op.mem_nhds hp))] with η e1 e2 e3 x hx i j hj hs l l1 l2
  have e : p₀ - 2*M*α + η = p₀ + η - 2*M*α := by ring
  rw [e] at e1 e2
  have h7 := ends_outer hL b z0 hμ hR hD e3 hx hj (e1 x hx) (Nat.zero_le _) (by omega) (fun k k' _ k2 _ k2' hk =>
    e2 k k' k2.le k2'.le fun m hm => by
      refine sin_ne hL (show (k:ℤ) - k' ≠ 0 by omega) ?_
      rw [show (((k:ℤ) - k' : ℤ) : ℝ) * (π*α) = m * π by push_cast; linear_combination π*hm]
      exact Real.sin_int_mul_pi m) hs l1 l2
  exact lt_min (h7.1 (by omega)) (h7.2 (by omega))

/-- 13b_precision.tex:117-120 near a base point p₀ at a rational angle.  For p ≠ p₀ near p₀ exactly one edge of each period is
closest to π, at distance < πc_J. -/
theorem ends_near_rat (hJ : Λ = J) {p₀ : ℝ} {n : ℕ} (hp : p₀ ∈ U n) :
    ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ x : ℝ, x ≠ 0 → ∀ i j : ℕ, j ≤ n → StrictSeg (hT α x (π*(p₀ + η))) i j →
      ∀ l, i < l → l < j → D (p₀ + η) l x < min (D (p₀ + η) i x) (D (p₀ + η) j x) := by
  have hC : Complete α J := by subst hJ; exact hL.complete
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := period_int hC
  have hInv := hC.toAdm.inv J le_rfl
  have hS2 : 1 < (row α J).u + (row α J).v := by have := v_pos α J; have := u_pos α J hC.one_le; omega
  have hlast : ∀ r : ℕ, (row α r).u + (row α r).v = (row α J).u + (row α J).v → r = J := fun r h => D_inj hL.le_half h
  have hint : ∀ k : ℤ, k ≠ 0 → |k| < (((row α J).u + (row α J).v : ℕ) : ℤ) → ∀ m : ℤ, (k:ℝ) * α ≠ m := fun k h1 h2 =>
    multiple_ne hInv h1 (by push_cast at h2; exact h2)
  generalize hS : (row α J).u + (row α J).v = S at *
  have c1 : Tendsto (fun η : ℝ => p₀ + η) (𝓝 0) (𝓝 p₀) := by
    have : ContinuousAt (fun η : ℝ => p₀ + η) 0 := by fun_prop
    rwa [ContinuousAt, add_zero] at this
  filter_upwards [ties_avoid (p₀ - 2*S*α) (n + 3*S),
    eventually_nhdsWithin_of_eventually_nhds (c1.eventually ((hD n).op.mem_nhds hp))] with η e2 e3 x hx i j hj hs l l1 l2
  rw [show p₀ - 2*S*α + η = p₀ + η - 2*S*α by ring] at e2
  generalize p₀ + η = p at *
  -- the distances are periodic in the index, and distinct within a period
  set f : ℕ → ℝ := fun k => nd (p - 2*S*α + 2 * k * α) with hf
  have sh : ∀ k : ℕ, f (k + S) = nd (p + 2 * k * α) := fun k => by
    rw [hf]; beta_reduce; congr 1; push_cast; ring
  have per : Function.Periodic f S := fun k => by
    rw [sh, hf]; beta_reduce
    rw [show p + 2*k*α = p - 2*S*α + 2*k*α + 2*K by linear_combination 2*hK, nd_add]
  have ne : ∀ k k' : ℕ, k ≤ n + 3*S → k' ≤ n + 3*S → k ≠ k' → |(k:ℤ) - k'| < S → f k ≠ f k' := fun k k' h1 h2 h3 h4 =>
    e2 k k' h1 h2 (by simpa using hint ((k:ℤ) - k') (by omega) h4)
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.range S) f ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.mem_range] at hm₀
  have le : ∀ k, f m₀ ≤ f k := fun k => by
    rw [← per.map_mod_nat k]; exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have lt : ∀ k, k % S ≠ m₀ → f m₀ < f k := fun k hk => by
    have h1 := Nat.mod_lt k (show 0 < S by omega)
    refine lt_of_le_of_ne (le k) ?_
    rw [← per.map_mod_nat k]
    exact ne _ _ (by omega) (by omega) (Ne.symm hk) (by rw [abs_lt]; omega)
  have eq : ∀ t, f (m₀ + S*t) = f m₀ := fun t => by
    rw [← per.map_mod_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm₀]
  -- the period (m, m+S) around the edge i
  obtain ⟨t, t1, t2⟩ : ∃ t, m₀ + S*t ≤ i + S ∧ i + S < m₀ + S*t + S := by
    refine ⟨(i + S - m₀) / S, ?_⟩
    have h1 := Nat.div_add_mod (i + S - m₀) S
    have h2 := Nat.mod_lt (i + S - m₀) (show 0 < S by omega)
    omega
  have em : f (m₀ + S*t) = f m₀ := eq t
  have em' : f (m₀ + S*t + S) = f m₀ := (per _).trans em
  have hin : ∀ k, m₀ + S*t < k → k < m₀ + S*t + S → f m₀ < f k := fun k k1 k2 => lt k fun h => by
    have h1 := Nat.div_add_mod k S
    rw [h] at h1
    have h3 : t < k / S := Nat.lt_of_mul_lt_mul_left (a := S) (by omega)
    have h4 : k / S < t + 1 := Nat.lt_of_mul_lt_mul_left (a := S) (by rw [Nat.mul_succ]; omega)
    omega
  generalize m₀ + S*t = m at *
  have hs1 := (strictSeg_nd hx).1 hs
  have hjm : j + S ≤ m + S := by
    by_contra h
    have h1 := (hs1.2 m (by omega) (by omega)).1
    rw [← sh, ← sh, em'] at h1
    exact absurd (le (i+S)) (not_le.2 h1)
  have ho : StrictSeg (hT α x (π*(p - 2*S*α))) m (m+S) := (strictSeg_nd hx).2 ⟨by omega, fun k k1 k2 => by
    have h1 := hin k k1 k2
    exact ⟨by rw [← em] at h1; exact h1, by rw [← em'] at h1; exact h1⟩⟩
  obtain ⟨r, r1, r2, r3, y, y1, n', y2⟩ := (strict_hT hL hx _ (by omega)).1 ho
  obtain rfl := hlast r (by omega)
  rw [hC.d_last, mul_zero, add_zero] at y2
  have hcl : |p - 2*S*α + 2*m*α - 2*n'| < (row α r).c := by
    refine lt_of_mul_lt_mul_left (a := π) ?_ hπ.le
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ, show π*(p - 2*S*α + 2*m*α - 2*n') = y by linear_combination y2]
    exact y1
  have h7 := ends_outer hL b z0 hμ hR hD e3 hx hj ho t1 hjm (fun k k' k1 k2 k1' k2' hk =>
    ne k k' (by omega) (by omega) hk (by rw [abs_lt]; omega)) hs l1 l2
  refine lt_min ?_ ?_
  · rcases t1.eq_or_lt with h | h
    · refine closest_edge hL b z0 hμ hR hD hC e3 hx (by omega) (m := n') ?_ l (by omega) fun hd => ?_
      · rwa [show p + 2*i*α - 2*n' = p - 2*S*α + 2*m*α - 2*n' by rw [h]; push_cast; ring]
      · rw [hS] at hd
        have := Int.le_of_dvd (by omega) hd
        omega
    · exact h7.1 h
  · rcases hjm.eq_or_lt with h | h
    · obtain rfl : j = m := by omega
      refine closest_edge hL b z0 hμ hR hD hC e3 hx hj (m := n' + K) ?_ l (by omega) fun hd => ?_
      · rwa [show p + 2*j*α - 2*((n' + K : ℤ) : ℝ) = p - 2*S*α + 2*j*α - 2*n' by push_cast; linear_combination 2*hK]
      · rw [hS, ← dvd_neg, neg_sub] at hd
        have := Int.le_of_dvd (by omega) hd
        omega
    · exact h7.2 h

/-- **13b_precision.tex:119-120 near every base point**, irrational and rational angles: for all p ≠ p₀ near p₀ both ends of every
strict segment among the edges 0, …, n dominate its interior.  At an irrational angle none of these edges is at π. -/
theorem ends_near {p₀ : ℝ} {n : ℕ} (hp : p₀ ∈ U n) (h0 : Λ = ⊤ → ∀ l ≤ n, Tie.nd (p₀ + 2 * l * α) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, p ≠ p₀ → |p - p₀| < δ → ∀ x : ℝ, x ≠ 0 → ∀ i j : ℕ, j ≤ n → StrictSeg (hT α x (π*p)) i j →
      ∀ l, i < l → l < j → D p l x < min (D p i x) (D p j x) := by
  have key : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ x : ℝ, x ≠ 0 → ∀ i j : ℕ, j ≤ n → StrictSeg (hT α x (π*(p₀ + η))) i j →
      ∀ l, i < l → l < j → D (p₀ + η) l x < min (D (p₀ + η) i x) (D (p₀ + η) j x) := by
    rcases eq_or_ne Λ ⊤ with h | h
    · exact ends_near_irr hL b z0 hμ hR hD h hp (h0 h)
    · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 h
      exact ends_near_rat hL b z0 hμ hR hD hJ.symm hp
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 key)
  refine ⟨δ, hδ, fun p h1 h2 => ?_⟩
  have h3 := h (y := p - p₀) (by rwa [Real.dist_eq, sub_zero]) (sub_ne_zero.2 h1)
  rwa [add_sub_cancel] at h3

/-! ### The arcs at the tie of row r -/

/-- An arc whose ends are strictly closer to π than its interior edges: the comparison at every small y ≠ 0. -/
theorem arc_near {p : ℝ} {n : ℕ} (hp : p ∈ U n)
    (hs : ∀ k : ℕ, 0 < k → k < n → nd p < nd (p + 2 * k * α) ∧ nd (p + 2 * n * α) < nd (p + 2 * k * α))
    (h0 : Λ = ⊤ → ∀ l ≤ n, nd (p + 2 * l * α) ≠ 0) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → ∀ k : ℕ, 0 < k → k < n → edgeW D p k w < min (edgeW D p 0 w) (edgeW D p n w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun w _ k _ hk => absurd hk (Nat.not_lt_zero k)
  obtain ⟨δ, hδ, h1⟩ := ends_near hL b z0 hμ hR hD hp h0
  have c1 : ContinuousAt (fun w : ℂ => w.im / π) (x₀ : ℂ) := by fun_prop
  have c3 : ContinuousAt (fun w : ℂ => w.re) (x₀ : ℂ) := by fun_prop
  have t1 : Tendsto (fun w : ℂ => w.im / π) (𝓝 (x₀ : ℂ)) (𝓝 0) := by simpa [ContinuousAt] using c1
  filter_upwards [t1.eventually (strict_near hn hs), t1.eventually (Metric.ball_mem_nhds 0 hδ),
    c3.eventually_ne (by simpa using hx)] with w e1 e2 e3 e4 k hk hk'
  exact h1 (p + w.im/π) (fun h => div_ne_zero e4 Real.pi_ne_zero (by linarith))
    (by rw [add_sub_cancel_left]; simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using e2) w.re e3 0 n le_rfl
    (e1 _ e3) k hk hk'

/-- What Part 1c needs at row r: the arc from -g' to g', for y ≠ 0 near the tie. -/
theorem arc_off {x₀ : ℝ} (hx : x₀ ≠ 0) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hU : Tie.offG α r ∈ U ((row α r).u + 2 * (row α r).v))
    {k : ℕ} (hk : 0 < k) (hk' : k < (row α r).u + 2 * (row α r).v) : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
      edgeW D (Tie.offG α r) k w <
        min (edgeW D (Tie.offG α r) 0 w) (edgeW D (Tie.offG α r) ((row α r).u + 2 * (row α r).v) w) := by
  obtain ⟨n₀, n₁, n₂, n₃, e0, e1, e2, e3⟩ := steps_tie hL h
  have h1 := fun i hi hi' => (next_d_lt hL h).trans_le (nd_arc hL h (k := i) hi hi')
  have a0 : nd (offG α r) = (row α (r+1)).d := by rw [e0]; exact nd_dG hL h n₀
  have a1 : nd (offG α r + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α) = (row α (r+1)).d := by
    rw [e3, show -dG α r + 2 * (n₃:ℝ) = -(dG α r + 2 * (-n₃ : ℤ)) by push_cast; ring, nd_neg]; exact nd_dG hL h _
  refine (arc_near hL b z0 hμ hR hD hU (fun i hi hi' => ⟨by rw [a0]; exact h1 i hi hi', by rw [a1]; exact h1 i hi hi'⟩)
    (fun hΛ l hl => ?_) hx).mono fun w hw h0 => hw h0 k hk hk'
  have hd : 0 < (row α (r+1)).d := hL.d_pos (r+1) (by omega) (by rw [hΛ]; exact ENat.natCast_lt_top _)
  rcases Nat.eq_zero_or_pos l with rfl | h2
  · rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, a0]; exact hd.ne'
  · rcases hl.eq_or_lt with rfl | h3
    · rw [a1]; exact hd.ne'
    · exact (hd.trans (h1 l h2 h3)).ne'

/-- What Part 1d needs at row r: the arc from t' to g'. -/
theorem between_off {x₀ : ℝ} (hx : x₀ ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ)
    (hU : -((row α r).σ * (row α r).A) ∈ U (row α r).v) {k : ℕ} (hk : 0 < k) (hk' : k < (row α r).v) :
    ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
      edgeW D (-((row α r).σ * (row α r).A)) k w < edgeW D (-((row α r).σ * (row α r).A)) 0 w := by
  obtain ⟨n₀, n₁, n₂, n₃, e0, e1, e2, e3⟩ := steps_tie hL h
  have hc := (row_data hL h1 (lt_of_succ h).le).1
  have hA := next_d_lt hL h
  have h2 := fun i hi hi' => nd_between hL h1 h (k := i) hi hi'
  have a0 : nd (-((row α r).σ * (row α r).A)) = (row α r).A := nd_offA hL h
  have a1 : nd (-((row α r).σ * (row α r).A) + 2 * ((row α r).v : ℕ) * α) = (row α (r+1)).d := by
    have e : -((row α r).σ * (row α r).A) + 2 * ((row α r).v : ℕ) * α = -(dG α r + 2 * (n₂ - n₃ : ℤ)) := by
      push_cast at e2 e3 ⊢; linear_combination e3 - e2
    rw [e, nd_neg, nd_dG hL h]
  refine (arc_near hL b z0 hμ hR hD hU (fun i hi hi' => ⟨by rw [a0]; linarith [h2 i hi hi'], by rw [a1]; linarith [h2 i hi hi']⟩)
    (fun hΛ l hl => ?_) hx).mono fun w hw h0 => (lt_min_iff.1 (hw h0 k hk hk')).1
  have hd : 0 < (row α (r+1)).d := hL.d_pos (r+1) (by omega) (by rw [hΛ]; exact ENat.natCast_lt_top _)
  rcases Nat.eq_zero_or_pos l with rfl | h3
  · rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, a0]; exact (hd.trans hA).ne'
  · rcases hl.eq_or_lt with rfl | h4
    · rw [a1]; exact hd.ne'
    · have := h2 l h3 h4
      exact ne_of_gt (by linarith)

/-- The premise `OffArc` of `arc_dom` for every measure with the rows (5.3) at (b,z). -/
theorem offArc_DV (hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → Tie.offG α r ∈ U ((row α r).u + 2 * (row α r).v))
    (hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ U (row α r).v) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    OffArc α Λ D x₀ :=
  ⟨fun r h k hk hk' => arc_off hL b z0 hμ hR hD hx h (hU r h) hk hk',
    fun r h1 h k hk hk' => between_off hL b z0 hμ hR hD hx h1 h (hU' r h1 h) hk hk'⟩

/-- The hypothesis `hoff` of `tie_pos`: B(x,y) > 0 for small y ≠ 0. -/
theorem tieW_germ {x₀ : ℝ} (hx : x₀ ≠ 0) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ)
    (hU : Tie.offG α r ∈ U ((row α r).u + 2 * (row α r).v)) : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieW α D r w := by
  have hv : 1 ≤ (row α r).v := ((hL.adm (Nat.le_add_left 1 r) h).inv r (Nat.le_succ r)).v_pos
  have h1 := arc_off hL b z0 hμ hR hD hx h hU (k := (row α r).v) (by omega) (by omega)
  have h2 := arc_off hL b z0 hμ hR hD hx h hU (k := (row α r).u + (row α r).v) (by omega) (by omega)
  filter_upwards [h1, h2] with w a1 a2 h0
  have b1 := a1 h0
  have b2 := a2 h0
  rw [lt_min_iff] at b1 b2
  unfold tieW
  exact sub_pos.2 (max_lt (lt_min b2.2 b2.1) (lt_min b1.2 b1.1))

/-- 13b_precision.tex:161-166 without a hypothesis on B. -/
theorem tie_pos_row {x₀ : ℝ} (hx : x₀ ≠ 0) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ)
    (hU : Tie.offG α r ∈ U ((row α r).u + 2 * (row α r).v)) : 0 < tieW α D r x₀ :=
  tie_pos hL b z hμ hR (hD ((row α r).u + 2 * (row α r).v)) h le_rfl hU hx (tieW_germ hL b z0 hμ hR hD hx h hU)
end Rows

#print axioms ends_near
#print axioms offArc_DV
#print axioms tieW_germ
#print axioms tie_pos_row
end XXZ.AnnalsGibbs.TBA.Original

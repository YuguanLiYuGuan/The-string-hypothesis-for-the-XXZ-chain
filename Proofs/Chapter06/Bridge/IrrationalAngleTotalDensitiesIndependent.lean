import Bridge.ImpRatio
import Bridge.ImpAngle
import AnnalsGibbs.ClaudeTBAPairsI
import AnnalsGibbs.ClaudeTBASplitC7

/-!
Lemma 6.4 (lem:different, 13c_distinct.tex:129-214) at an irrational easy-plane angle, without a premise.

The functions Z_d(y, b, z) of (6.7) at Δ = cos πα are `Zd α z d b y`.  They are continuous in (α, y) (`Zd_angle`, `conv`), so the
first identity of (6.11), which holds at rational angles in the rows before the last (`ratio_rational`), holds at an irrational α
in every row (`ratio_irrational`, 13c_distinct.tex:124-127).  Together with Lemma 6.3, (6.9) and (6.10) this is `Imp.Impurity`
(`impurity`).  Hence the total densities of two distinct types are linearly independent on every interval (`lemma_6_4`), their
ratio takes each value finitely often on a compact interval (`ratio_finite`), and two types have o(n_L) pairs of positions within
o(1/n_L) (`close_pairs`, `close_psi`, `close_psi_of_est`, 13c_distinct.tex:216-232).
-/

noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open XXZ.AnnalsGibbs.TBA.Imp XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ}

theorem dom_of (h0 : 0 < α) (h1 : α < 1) {d : ℕ} {y : ℂ} (hy : gI α d y ≠ 0) : (π * α, y) ∈ Dom d := by
  refine ⟨(good_iff α d y).2 hy, (good_iff α 2 0).2 ?_⟩
  have h2 : Raw.phiH (2 * eta α) ≠ 0 := by
    rw [Raw.phiH, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), ← eta_eq]
    exact sine_ne h0 h1
  unfold gI
  rw [show -(0:ℂ) + ((2:ℕ):ℂ) * eta α = 2 * eta α by push_cast; ring,
    show -(0:ℂ) - ((2:ℕ):ℂ) * eta α = -(2 * eta α) by push_cast; ring, phiH_neg]
  exact mul_ne_zero h2 (neg_ne_zero.2 h2)

/-- **Z_d(y, b, z) at Δ = cos πα is continuous in (α, y)**, for 0 < α < 1, g_d(y) ≠ 0 and all real b, z. -/
theorem Zd_angle (h0 : 0 < α) (h1 : α < 1) (z b : ℝ) {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : gI α d y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => Zd p.1 z d b p.2) (α, y) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h2 := Z_angle z b m 0 (dom_of h0 h1 hy)
  simp only [iteratedDeriv_zero] at h2
  exact h2.comp (f := fun p : ℝ × ℂ => (π * p.1, p.2)) (x := (α, y)) (by fun_prop : Continuous _).continuousAt

/-- **Z_d converges locally uniformly in y as the anisotropy converges** (13c_distinct.tex:124-127), the field `conv` of
`Imp.ImpurityR`. -/
theorem conv {a : ℕ → ℝ} (h0 : 0 < α) (h1 : α < 1) (ha : Tendsto a atTop (𝓝 α)) (z b : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    TendstoLocallyUniformlyOn (fun n => Zd (a n) z d b) (Zd α z d b) atTop {y | gI α d y ≠ 0} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε y₀ hy₀
  have h2 := Metric.continuousAt_iff'.1 (Zd_angle h0 h1 z b hd hy₀) (ε/2) (half_pos hε)
  rw [nhds_prod_eq] at h2
  obtain ⟨p, hp, q, hq, h⟩ := Filter.eventually_prod_iff.1 h2
  refine ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, ?_⟩
  filter_upwards [ha.eventually hp] with n hn y hy
  calc dist (Zd α z d b y) (Zd (a n) z d b y)
      ≤ dist (Zd α z d b y) (Zd α z d b y₀) + dist (Zd (a n) z d b y) (Zd α z d b y₀) := dist_triangle_right ..
    _ < ε/2 + ε/2 := add_lt_add (h hp.self_of_nhds hy) (h hn hy)
    _ = ε := add_halves ε

theorem comp_aux {ι : Type*} {l : Filter ι} {a : ι → ℝ} {y : ι → ℂ} {y₀ : ℂ} (F : ℝ → ℂ → ℂ)
    (h : ContinuousAt (fun p : ℝ × ℂ => F p.1 p.2) (α, y₀)) (ha : Tendsto a l (𝓝 α)) (hl : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => F (a n) (y n)) l (𝓝 (F α y₀)) :=
  Tendsto.comp (g := fun p : ℝ × ℂ => F p.1 p.2) h (ha.prodMk_nhds hl)

/-- (6.7) is continuous along every sequence of angles a_n → α and rapidities y_n → y. -/
theorem moving {ι : Type*} {l : Filter ι} {a : ι → ℝ} (h0 : 0 < α) (h1 : α < 1) (ha : Tendsto a l (𝓝 α)) (z : ℝ) :
    Moving l α (fun n => Zd (a n) z) (Zd α z) := fun d b _ _ hd hy hl =>
  comp_aux (fun a y => Zd a z d b y) (Zd_angle h0 h1 z b hd hy) ha hl

/-- **The first identity of (6.11) at an irrational angle**, in every row, for all real b, z and x. -/
theorem ratio_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (b x : ℝ) :
    RowId α z (Zd α z) j b x := by
  obtain ⟨a, ha, hl⟩ := exists_rat_seq (lt_of_le_of_ne h fun e => hi ⟨1/2, by rw [e]; norm_num⟩)
  exact (moving h0 (h.trans_lt (by norm_num)) hl z).ratio h0 h hi (fun n => h0.trans (ha n).1) (fun n => (ha n).2.1.le) hl hj b x
    (Eventually.of_forall fun n hJ => ratio_rational (h0.trans (ha n).1) (ha n).2.1.le (ha n).2.2 z hj hJ b x)

/-- **The premise `Imp.Impurity` of Lemma 6.4 holds for the chain** with Δ = cos πα, 0 < α ≤ 1/2 irrational, for all real z. -/
theorem impurity (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (z : ℝ) : Impurity α z (Zd α z) where
  holo b _ _ hy := (regular h0 (h.trans_lt (by norm_num)) z b hy).1
  diff b _ _ hy := (regular h0 (h.trans_lt (by norm_num)) z b hy).2.1
  holo_deriv b _ _ hy := (regular h0 (h.trans_lt (by norm_num)) z b hy).2.2
  zero := (ident h0 (h.trans_lt (by norm_num)) z).zero
  plucker := (ident h0 (h.trans_lt (by norm_num)) z).plucker
  one := (ident h0 (h.trans_lt (by norm_num)) z).one
  ratio _ b x hj := ratio_irrational h0 h hi z hj b x

/-! ### Lemma 6.4 -/

section Different
variable (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z : ℝ} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
include h0 h hi hj hk hjk

/-- **Lemma 6.4 (lem:different) at an irrational easy-plane angle**: on every open interval the total densities T_j, T_k of two
distinct types are linearly independent, for all real b and z. -/
theorem lemma_6_4 {u v : ℝ} (huv : u < v) {p q : ℝ} (hpq : ∀ x ∈ Ioo u v, p * TE α b z j x + q * TE α b z k x = 0) :
    p = 0 ∧ q = 0 :=
  lemma_6_4_easyPlane h0 h hi (impurity h0 h hi z) hj hk hjk huv hpq

/-- The ratio T_j/T_k of the total densities of two distinct types takes each value finitely often on a compact interval. -/
theorem ratio_finite (c u v : ℝ) : {x ∈ Icc u v | TE α b z j x = c * TE α b z k x}.Finite :=
  ratio_finite_easyPlane h0 h hi (impurity h0 h hi z) hj hk hjk c u v

/-- **Close pairs of positions of two types at an irrational angle** (13c_distinct.tex:216-232): for phases with P_L'/n_L → T_j
and R_L'/n_L → T_k uniformly on [u,v], the number of pairs of positions within ε_L = o(1/n_L) is o(n_L). -/
theorem close_pairs {ι : Type*} {F : Filter ι} {n ε : ι → ℝ} {u v : ℝ} {P R : ι → ℝ → ℝ} (hn : Tendsto n F atTop)
    (hP : Pairs.Phases F n P (TE α b z j) u v) (hR : Pairs.Phases F n R (TE α b z k) u v)
    (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Pairs.Close (Pairs.Pos (P L) u v) (Pairs.Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Pairs.Close (Pairs.Pos (P L) u v) (Pairs.Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) :=
  Pairs.close_pairs_easyPlane h0 h hi (impurity h0 h hi z) hj hk hjk hn hP hR hε

end Different

section Positions
open Raw Lim Asg Har Axis Ang TBA.Inv
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {x₁ x₂ δ : ℝ} {ε : ℕ → ℝ}

/-- **Close pairs of the positions defined by Ψ_U, from (3.15)** (`Pairs.close_psi_irrational`): for two distinct types at an
irrational angle, fused eigenvalues without zeros near the lines of the two rows and ε_L = o(1/L), with probability tending to one
there are at most δL pairs of positions in [x₁, x₂] within ε_L. -/
theorem close_psi (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {F G : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {τ : ℝ} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α j).u (row α j).v) (Rect x₁ x₂ (hgtO α j) τ) (F L ω)}) atTop (𝓝 0))
    (hZ' : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α k).u (row α k).v) (Rect x₁ x₂ (hgtO α k) τ) (G L ω)}) atTop (𝓝 0))
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂
        (hgtO α j))
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (G L ω) (row α k).u (row α k).v) x₁ x₂
        (hgtO α k)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) :=
  Pairs.close_psi_irrational P h0 h hi b z hI hI0 hId e r hr hν h315 hj hk
    (fun c => ratio_finite h0 h hi hj hk hjk c x₁ x₂) hτ hx hZ hZ' hε hδ

/-- **Close pairs of the positions defined by Ψ_U, from the estimates of Section 3.2** (`Inv.close_psi_irrational_of_est`): for
two distinct types at an irrational angle and ε_L = o(1/L), with probability tending to one there are at most δL pairs of
positions in [x₁, x₂] within ε_L. -/
theorem close_psi_of_est (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) (e : Ends)
    (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂
        (hgtO α j))
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α k).u (row α k).v) x₁ x₂
        (hgtO α k)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) :=
  close_psi_irrational_of_est P h0 h hi b z e he r hr hν hF h34 hj hk
    (fun c => ratio_finite h0 h hi hj hk hjk c x₁ x₂) h12 hx hε hδ

end Positions

#print axioms Zd_angle
#print axioms conv
#print axioms ratio_irrational
#print axioms impurity
#print axioms lemma_6_4
#print axioms ratio_finite
#print axioms close_pairs
#print axioms close_psi
#print axioms close_psi_of_est
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end

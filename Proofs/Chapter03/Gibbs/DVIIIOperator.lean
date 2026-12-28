import AnnalsGibbs.DVIIIPositive

/-! The physical operator norm estimate for a sine-weight pass, using NormEdgeUniform. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open PassNorm Step61.Site.Fusion.Spin.Pass Paper117B.Periodic
variable {m : ℕ} {R C : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}

open scoped ComplexOrder MatrixOrder
variable {a t x : ℝ} {X : Type} [TopologicalSpace X] {α y u : X → ℝ}

theorem site_identity (h : |t| < a) (hx : Real.sin (x/2) ≠ 0)
    {C : PairMatrix m m} (hu : IsUnit C) (he : C * metricPair m a t * Cᴴ = 1) :
    Identity a (pt m a x t) (PassNorm.J C (den m a) (radR m a t))
      (part (lifted C a (pt m a x t) (pt m a x (-t)))) := by
  have ha := (abs_nonneg _).trans_lt h
  exact one_identity (metric_of_fixes (pair_fixes h x hx) hu he) (rad_unit m h)
    (sinh_off ha.ne') (pt_shifts m a (-t) hx) (by rw [delta]; rfl) (bal m ha) (mirror_pt m a x t)

theorem conjugate_cont (ha : Continuous α) (hy : Continuous y) (h : ∀ z, |y z| < α z)
    {C : X → PairMatrix m m} (hc : Continuous C) (hu : ∀ z, IsUnit (C z)) (Z : EndSpace m) :
    Continuous fun z => PassNorm.J (C z) (den m (α z)) (radR m (α z) (y z)) Z Z := by
  have hr := radR_cont m ha hy
  have hi := inv_cont hr (fun z => rad_unit m (h z))
  have hx : Continuous fun z => auxB m (auxAdj (den m (α z)) Z) := by
    apply continuous_matrix
    intro i j
    by_cases e : i.1=j.1
    · simp only [auxB,Matrix.of_apply,e,ite_true,auxAdj,adj]
      have he (k : Fin (m+1)) : Continuous fun z => (den m (α z) k.val : ℂ) :=
        Complex.continuous_ofReal.comp (den_cont ha (fun z => (abs_nonneg _).trans_lt (h z)) m k.val)
      exact ((he j.2).div (he i.2)
        (fun z => Complex.ofReal_ne_zero.mpr (den_pos (M:=m) (k:=i.2.val) ((abs_nonneg _).trans_lt (h z)) (by omega)).ne')).mul
          continuous_const
    simp only [auxB,Matrix.of_apply,e,ite_false]
    exact continuous_const
  exact (hc.mul (((hx.mul hr).mul continuous_const).mul hi)).mul (inv_cont hc hu)

theorem local_bound {M : ℕ} (ha : Continuous α) (_hx : Continuous u) (hy : Continuous y)
    (h : ∀ z, |y z| < α z) (hne : ∀ z, Real.sin (u z/2) ≠ 0) (s : X) :
    ∃ H : ℝ, ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M (α z) (pt (M+1) (α z) (u z) (y z)) p i j c d‖ ≤ H := by
  let m := M+1
  obtain ⟨C,hc,hn⟩ := continuous_basis (pair_cont (m:=M+1) ha hy h) (fun z => pair_pos (h z))
  let F (z : X) := PassNorm.J (C z) (den m (α z)) (radR m (α z) (y z))
  let Q (z : X) := value m (α z) (y z)
  have hp := value_pos m (h s) (hne s)
  obtain ⟨K,hK,hk⟩ := field_near Q s (value_cont m ha hy h) (fun _ => form_smul _ _) hp
  let k := K / ((m:ℝ)+1)
  have hkop : 0 ≤ k := by unfold k;positivity
  let G (q : Fin (M+2) × Fin (M+2)) : EndSpace m := Matrix.single q.1 q.2 1
  let r (q : Fin (M+2) × Fin (M+2)) (z : X) :=
    Real.sqrt (k * (Fintype.card (DoubleIndex m m) * ‖F z (G q) (G q)‖))
  have hr (q) : Continuous (r q) :=
    (continuous_const.mul (continuous_const.mul
      (conjugate_cont ha hy h hc (fun z => (hn z).1) (G q)).norm)).sqrt
  obtain ⟨B,hB⟩ := (Set.finite_range (fun q => r q s)).bddAbove
  have hi (q) : ∀ᶠ z in 𝓝 s, r q z < B+1 :=
    (hr q).continuousAt.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos (hB (Set.mem_range_self q)) one_pos))
  refine ⟨B+1,?_⟩
  filter_upwards [hk,eventually_all.mpr hi] with z hz hz' n p i j c d
  have ht := site_identity (m:=m) (h z) (hne z) (hn z).1 (hn z).2
  have hb (Z : EndSpace m) (a l : Fin (m+1)) :
      ‖Z a l‖^2 ≤ k * (F z Z Z).trace.re := by
    apply (hz Z a l).trans_eq
    unfold F k Q value form radR
    rw [J_trace (hn z).1]
    ring
  exact (ht.coordinate (J_linear (hn z).1) (G (i,j)) hkop hb p c d).trans (hz' (i,j)).le

#print axioms site_identity
#print axioms conjugate_cont
#print axioms local_bound
end XXZ.AnnalsGibbs.Product.Sine
end